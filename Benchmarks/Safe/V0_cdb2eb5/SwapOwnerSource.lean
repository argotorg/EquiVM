import Benchmarks.Safe.V0_cdb2eb5.OwnerGuardTraces

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace Benchmarks.Safe.V0_cdb2eb5

def swapOwnerArgs (prev old new : UInt256) : Store :=
  (((∅ : Store).insert "prevOwner" (.address (AccountAddress.ofNat prev.toNat))).insert
    "oldOwner" (.address (AccountAddress.ofNat old.toNat))).insert
    "newOwner" (.address (AccountAddress.ofNat new.toNat))

def swapOwnerFrame (prev old new : UInt256) : Frame :=
  { contract := contract, locals := swapOwnerArgs prev old new }

def swapOwnerFrame₁ (prev old new : UInt256) : Frame :=
  resumeAfterInternalCall (swapOwnerFrame prev old new) "_canAdd" none

def swapOwnerFrame₂ (prev old new : UInt256) : Frame :=
  resumeAfterInternalCall (swapOwnerFrame₁ prev old new) "_canRemove" none

def swapOwnerLinks (s : SlotMap) (prev old new : UInt256) : SlotMap :=
  writeOwnerLink (writeOwnerLink (writeOwnerLink s new (ownerLink s old)) prev new) old ⟨0⟩

theorem safeSwapOwnerCanAdd (evm : EVM.State) {s : SlotMap} (hs : evm.storage = s)
    (prev old new : UInt256)
    (hc : new.toNat < EVM.addressModulus) (hv : validOwner evm.accountMap evm.executionEnv new)
    (he : ownerLink s new = ⟨0⟩) :
    ExecStmt config (swapOwnerFrame prev old new) evm
      (.internalCall "requireCanAddOwner" [.var "newOwner"] "_canAdd")
      (.ok (swapOwnerFrame₁ prev old new) evm) := by
  apply internalCallFunctionReturn (callee := requireCanAddOwnerFunction)
    (argVals := [.address (AccountAddress.ofNat new.toNat)])
    (locals := canAddOwnerArgs new) (calleeStele := canAddOwnerFrame new)
  · simp [swapOwnerFrame, swapOwnerArgs, evalExprs?, evalExpr?, EvalResult.ofOption,
      EvalResult.bind, bind, pure]
  · rfl
  · rfl
  · exact safeCanAddOwnerSource evm hs new hc hv he

theorem safeSwapOwnerCanRemove (evm : EVM.State) {s : SlotMap} (hs : evm.storage = s)
    (prev old new : UInt256)
    (hp : prev.toNat < EVM.addressModulus) (ho : old.toNat < EVM.addressModulus)
    (hv : validOwner evm.accountMap evm.executionEnv old) (hl : ownerLink s prev = old) :
    ExecStmt config (swapOwnerFrame₁ prev old new) evm
      (.internalCall "requireCanRemoveOwner" [.var "prevOwner", .var "oldOwner"] "_canRemove")
      (.ok (swapOwnerFrame₂ prev old new) evm) := by
  apply internalCallFunctionReturn (callee := requireCanRemoveOwnerFunction)
    (argVals := [.address (AccountAddress.ofNat prev.toNat),
      .address (AccountAddress.ofNat old.toNat)])
    (locals := canRemoveOwnerArgs prev old) (calleeStele := canRemoveOwnerFrame prev old)
  · simp [swapOwnerFrame₁, swapOwnerFrame, swapOwnerArgs, resumeAfterInternalCall,
      evalExprs?, evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, pure,
      Std.HashMap.getElem_insert]
  · rfl
  · rfl
  · exact safeCanRemoveOwnerSource evm hs prev old hp ho hv hl

theorem safeSwapOwnerEvalOld (evm : EVM.State) (prev old new : UInt256) :
    evalExpr? config (swapOwnerFrame₂ prev old new) evm (.var "oldOwner") =
      .ok (.address (AccountAddress.ofNat old.toNat)) := by
  simp [swapOwnerFrame₂, swapOwnerFrame₁, swapOwnerFrame, swapOwnerArgs,
    resumeAfterInternalCall, evalExpr?, EvalResult.ofOption, Std.HashMap.getElem_insert]

theorem safeSwapOwnerEvalNew (evm : EVM.State) (prev old new : UInt256) :
    evalExpr? config (swapOwnerFrame₂ prev old new) evm (.var "newOwner") =
      .ok (.address (AccountAddress.ofNat new.toNat)) := by
  simp [swapOwnerFrame₂, swapOwnerFrame₁, swapOwnerFrame, swapOwnerArgs,
    resumeAfterInternalCall, evalExpr?, EvalResult.ofOption, Std.HashMap.getElem_insert]

theorem safeSwapOwnerEvalPrev (evm : EVM.State) (prev old new : UInt256) :
    evalExpr? config (swapOwnerFrame₂ prev old new) evm (.var "prevOwner") =
      .ok (.address (AccountAddress.ofNat prev.toNat)) := by
  simp [swapOwnerFrame₂, swapOwnerFrame₁, swapOwnerFrame, swapOwnerArgs,
    resumeAfterInternalCall, evalExpr?, EvalResult.ofOption, Std.HashMap.getElem_insert]

theorem safeSwapOwnerLocals (prev old new : UInt256) :
    (swapOwnerFrame₂ prev old new).locals["owners"]? = none := by
  simp [swapOwnerFrame₂, swapOwnerFrame₁, swapOwnerFrame, swapOwnerArgs,
    resumeAfterInternalCall, Std.HashMap.getElem_insert]

theorem safeSwapOwnerSelfGuard (evm : EVM.State) (prev old new : UInt256) :
    evalExpr? config (swapOwnerFrame prev old new) evm (neE (.var "newOwner") this) =
      .ok (.bool (decide (AccountAddress.ofNat new.toNat ≠ evm.executionEnv.codeOwner))) := by
  rw [neE, evalExpr_binary_nonshort (by decide) (by decide)]
  have he : evalExpr? config (swapOwnerFrame prev old new) evm (.var "newOwner") =
      .ok (.address (AccountAddress.ofNat new.toNat)) := by
    simp [swapOwnerFrame, swapOwnerArgs, evalExpr?, EvalResult.ofOption]
  rw [he]
  simp [this, evalExpr?, envValue, evalBinaryOpNeAddress, EvalResult.bind, bind, pure]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, Value.address.injEq, decide_eq_true_eq]

theorem safeSwapOwnerSourceSelf (evm : EVM.State) (prev old new : UInt256)
    (hvalue : evm.executionEnv.weiValue = ⟨0⟩)
    (hauth : evm.executionEnv.source = evm.executionEnv.codeOwner)
    (hself : AccountAddress.ofNat new.toNat = evm.executionEnv.codeOwner) :
    ExecTransitionBody config contract evm (swapOwnerArgs prev old new) swapownerTransition.body
      .reverted := by
  exact .execBlockRevert (.consNormal (.requireTrue (evalCallvalueEq_true hvalue))
    (.consNormal (.requireTrue (by simpa [hauth] using safeEvalAuthorized evm _))
      (.consRevert (.requireFalse (by
        simpa [hself] using (safeSwapOwnerSelfGuard evm prev old new))))))

theorem safeSwapOwnerSource {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (prev old new : UInt256)
    (hp : prev.toNat < EVM.addressModulus) (ho : old.toNat < EVM.addressModulus)
    (hn : new.toNat < EVM.addressModulus)
    (hvalue : evm₀.executionEnv.weiValue = ⟨0⟩)
    (hauth : evm₀.executionEnv.source = evm₀.executionEnv.codeOwner)
    (hself : AccountAddress.ofNat new.toNat ≠ evm₀.executionEnv.codeOwner)
    (hvn : validOwner evm₀.accountMap evm₀.executionEnv new) (he : ownerLink s new = ⟨0⟩)
    (hvo : validOwner evm₀.accountMap evm₀.executionEnv old) (hl : ownerLink s prev = old)
    (hperm : evm₀.executionEnv.perm = true) :
    ExecTransitionBody config contract (evm₀.setStorage s)
      (swapOwnerArgs prev old new) swapownerTransition.body
      (.returned (swapOwnerFrame₂ prev old new)
        (evm₀.setStorage (swapOwnerLinks s prev old new)) none) := by
  have hbase := safeSwapOwnerLocals prev old new
  have hload := safeEvalOwnerLink _ (storage_setStorage hex s) _ _ old hbase ho
    (safeSwapOwnerEvalOld _ prev old new)
  have hfirst := safeAssignOwnerLink hex s _ _ new (ownerLink s old) hbase hn
    (solcAddrMask_result_canonical _) (safeSwapOwnerEvalNew _ prev old new)
  have hsecond := safeAssignOwnerLink hex (writeOwnerLink s new (ownerLink s old)) _ _ prev new
    hbase hp hn (safeSwapOwnerEvalPrev _ prev old new)
  have hthird := safeAssignOwnerLink hex
    (writeOwnerLink (writeOwnerLink s new (ownerLink s old)) prev new) _ _ old ⟨0⟩ hbase ho
      (by decide) (safeSwapOwnerEvalOld _ prev old new)
  have hz (evm' : EVM.State) : evalExpr? config (swapOwnerFrame₂ prev old new) evm' zeroAddr =
      .ok (.address (AccountAddress.ofNat (⟨0⟩ : UInt256).toNat)) := by
    simp [zeroAddr, addrSt, evalExpr?, castValue?, EvalResult.bind, EvalResult.ofOption,
      bind, pure]
  have hperm' : (evm₀.setStorage s).executionEnv.perm = true := by
    simpa only [setStorage_executionEnv] using hperm
  exact .execBlockOK (.consNormal (.requireTrue (evalCallvalueEq_true
      (by simpa only [setStorage_executionEnv] using hvalue)))
    (.consNormal (.requireTrue (by simpa [hauth] using safeEvalAuthorized (evm₀.setStorage s) _))
      (.consNormal (.requireTrue (by
        simpa [setStorage_executionEnv, hself] using
          safeSwapOwnerSelfGuard (evm₀.setStorage s) prev old new))
      (.consNormal (safeSwapOwnerCanAdd _ (storage_setStorage hex s) prev old new hn
          ((validOwner_setStorage hex s new).2 hvn) he)
        (.consNormal (safeSwapOwnerCanRemove _ (storage_setStorage hex s) prev old new hp ho
            ((validOwner_setStorage hex s old).2 hvo) hl)
          (.consNormal (.assign (hperm := Or.inr hperm') hload hfirst)
            (.consNormal (.assign (hperm := Or.inr (by simpa only [setStorage_executionEnv] using hperm)) (safeSwapOwnerEvalNew _ prev old new) hsecond)
              (.consNormal (.assign (hperm := Or.inr (by simpa only [setStorage_executionEnv] using hperm)) (hz _) hthird)
                (.consNormal (.emit (hperm := by simpa only [setStorage_executionEnv] using hperm) (evalExprs?_singleton (safeSwapOwnerEvalOld _ prev old new)))
                  (.consNormal (.emit (hperm := by simpa only [setStorage_executionEnv] using hperm) (evalExprs?_singleton (safeSwapOwnerEvalNew _ prev old new)))
                    .nil))))))))))

theorem safeSwapOwnerSourceStatic {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (prev old new : UInt256)
    (hp : prev.toNat < EVM.addressModulus) (ho : old.toNat < EVM.addressModulus)
    (hn : new.toNat < EVM.addressModulus)
    (hvalue : evm₀.executionEnv.weiValue = ⟨0⟩)
    (hauth : evm₀.executionEnv.source = evm₀.executionEnv.codeOwner)
    (hself : AccountAddress.ofNat new.toNat ≠ evm₀.executionEnv.codeOwner)
    (hvn : validOwner evm₀.accountMap evm₀.executionEnv new) (he : ownerLink s new = ⟨0⟩)
    (hvo : validOwner evm₀.accountMap evm₀.executionEnv old) (hl : ownerLink s prev = old)
    (hperm : evm₀.executionEnv.perm = false) :
    ExecTransitionBody config contract (evm₀.setStorage s)
      (swapOwnerArgs prev old new) swapownerTransition.body .staticViolation := by
  have hbase := safeSwapOwnerLocals prev old new
  have hload := safeEvalOwnerLink _ (storage_setStorage hex s) _ _ old hbase ho
    (safeSwapOwnerEvalOld _ prev old new)
  have hfirst := safeAssignOwnerLink hex s _ _ new (ownerLink s old) hbase hn
    (solcAddrMask_result_canonical _) (safeSwapOwnerEvalNew _ prev old new)
  exact .execBlockStatic (.consNormal (.requireTrue (evalCallvalueEq_true
      (by simpa only [setStorage_executionEnv] using hvalue)))
    (.consNormal (.requireTrue (by simpa [hauth] using safeEvalAuthorized (evm₀.setStorage s) _))
      (.consNormal (.requireTrue (by
        simpa [setStorage_executionEnv, hself] using
          safeSwapOwnerSelfGuard (evm₀.setStorage s) prev old new))
      (.consNormal (safeSwapOwnerCanAdd _ (storage_setStorage hex s) prev old new hn
          ((validOwner_setStorage hex s new).2 hvn) he)
        (.consNormal (safeSwapOwnerCanRemove _ (storage_setStorage hex s) prev old new hp ho
            ((validOwner_setStorage hex s old).2 hvo) hl)
          (.consStatic (.assignStatic hload hfirst
            (by simpa only [setStorage_executionEnv] using hperm))))))))

theorem safeSwapOwnerSourceAddRevert (evm : EVM.State) (prev old new : UInt256)
    (hvalue : evm.executionEnv.weiValue = ⟨0⟩)
    (hauth : evm.executionEnv.source = evm.executionEnv.codeOwner)
    (hself : AccountAddress.ofNat new.toNat ≠ evm.executionEnv.codeOwner)
    (hbody : ExecFuncBody config (canAddOwnerFrame new) evm
      requireCanAddOwnerFunction.body .reverted) :
    ExecTransitionBody config contract evm (swapOwnerArgs prev old new) swapownerTransition.body
      .reverted := by
  have hcall : ExecStmt config (swapOwnerFrame prev old new) evm
      (.internalCall "requireCanAddOwner" [.var "newOwner"] "_canAdd") .reverted := by
    apply internalCallFunctionRevert (callee := requireCanAddOwnerFunction)
      (argVals := [.address (AccountAddress.ofNat new.toNat)])
      (locals := canAddOwnerArgs new)
    · simp [swapOwnerFrame, swapOwnerArgs, evalExprs?, evalExpr?, EvalResult.ofOption,
        EvalResult.bind, bind, pure]
    · rfl
    · rfl
    · exact hbody
  exact .execBlockRevert (.consNormal (.requireTrue (evalCallvalueEq_true hvalue))
    (.consNormal (.requireTrue (by simpa [hauth] using safeEvalAuthorized evm _))
      (.consNormal (.requireTrue (by
        simpa [hself] using (safeSwapOwnerSelfGuard evm prev old new)))
      (.consRevert hcall))))

theorem safeSwapOwnerSourceRemoveRevert (evm : EVM.State) {s : SlotMap}
    (hs : evm.storage = s) (prev old new : UInt256)
    (hn : new.toNat < EVM.addressModulus)
    (hvalue : evm.executionEnv.weiValue = ⟨0⟩)
    (hauth : evm.executionEnv.source = evm.executionEnv.codeOwner)
    (hself : AccountAddress.ofNat new.toNat ≠ evm.executionEnv.codeOwner)
    (hvn : validOwner evm.accountMap evm.executionEnv new) (he : ownerLink s new = ⟨0⟩)
    (hbody : ExecFuncBody config (canRemoveOwnerFrame prev old) evm
      requireCanRemoveOwnerFunction.body .reverted) :
    ExecTransitionBody config contract evm (swapOwnerArgs prev old new) swapownerTransition.body
      .reverted := by
  have hcall : ExecStmt config (swapOwnerFrame₁ prev old new) evm
      (.internalCall "requireCanRemoveOwner" [.var "prevOwner", .var "oldOwner"] "_canRemove")
      .reverted := by
    apply internalCallFunctionRevert (callee := requireCanRemoveOwnerFunction)
      (argVals := [.address (AccountAddress.ofNat prev.toNat),
        .address (AccountAddress.ofNat old.toNat)])
      (locals := canRemoveOwnerArgs prev old)
    · simp [swapOwnerFrame₁, swapOwnerFrame, swapOwnerArgs, resumeAfterInternalCall,
        evalExprs?, evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, pure,
        Std.HashMap.getElem_insert]
    · rfl
    · rfl
    · exact hbody
  exact .execBlockRevert (.consNormal (.requireTrue (evalCallvalueEq_true hvalue))
    (.consNormal (.requireTrue (by simpa [hauth] using safeEvalAuthorized evm _))
      (.consNormal (.requireTrue (by
        simpa [hself] using (safeSwapOwnerSelfGuard evm prev old new)))
      (.consNormal (safeSwapOwnerCanAdd evm hs prev old new hn hvn he) (.consRevert hcall)))))

theorem safeSwapOwnerSourceUnauthorized (evm : EVM.State) (locals : Store)
    (hvalue : evm.executionEnv.weiValue = ⟨0⟩)
    (hauth : evm.executionEnv.source ≠ evm.executionEnv.codeOwner) :
    ExecTransitionBody config contract evm locals swapownerTransition.body .reverted :=
  .execBlockRevert (nonpayableSecondRequireReverts hvalue
    (by simpa [hauth] using safeEvalAuthorized evm _))

end Benchmarks.Safe.V0_cdb2eb5
