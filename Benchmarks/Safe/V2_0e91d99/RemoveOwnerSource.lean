import Benchmarks.Safe.V2_0e91d99.OwnerGuardTraces
import Benchmarks.Safe.V2_0e91d99.ThresholdChange
import Reasoning.SteleArithmetic

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace Benchmarks.Safe.V2_0e91d99

def removeOwnerArgs (prev key threshold : UInt256) : Store :=
  (((∅ : Store).insert "prevOwner" (.address (AccountAddress.ofNat prev.toNat))).insert
    "owner" (.address (AccountAddress.ofNat key.toNat))).insert
    "_threshold" (.int (Int.ofNat threshold.toNat))

def removeOwnerFrame (prev key threshold : UInt256) : Frame :=
  { contract := contract, locals := removeOwnerArgs prev key threshold }

def removeOwnerFrame₁ (prev key threshold : UInt256) : Frame :=
  resumeAfterInternalCall (removeOwnerFrame prev key threshold) "_ok" none

def removeOwnerCountSlots (s : SlotMap) : SlotMap :=
  s.store ⟨3⟩ (UInt256.sub (ownerCount s) ⟨1⟩)

def removeOwnerLinks (s : SlotMap) (prev key : UInt256) : SlotMap :=
  writeOwnerLink (writeOwnerLink s prev (ownerLink s key)) key ⟨0⟩

def removeOwnerTail : List Stmt :=
  [ .require (geE (.storage ownerCountRef) (.var "_threshold")),
    .internalCall "requireCanRemoveOwner" [.var "prevOwner", .var "owner"] "_ok",
    .assign .storage (ownersRef (.var "prevOwner")) (.storage (ownersRef (.var "owner"))),
    .assign .storage (ownersRef (.var "owner")) zeroAddr,
    .emit "RemovedOwner" [.var "owner"], thresholdChangeStmt ]

theorem safeRemoveOwnerEvalThreshold (evm : EVM.State) (prev key threshold : UInt256) :
    evalExpr? config (removeOwnerFrame prev key threshold) evm (.var "_threshold") =
      .ok (.int (Int.ofNat threshold.toNat)) := by
  simp [removeOwnerFrame, removeOwnerArgs, evalExpr?, EvalResult.ofOption]

theorem safeRemoveOwnerLocal (prev key threshold : UInt256) (name : Ident)
    (hn : name ≠ "prevOwner" ∧ name ≠ "owner" ∧ name ≠ "_threshold") :
    (removeOwnerFrame prev key threshold).locals[name]? = none := by
  simp [removeOwnerFrame, removeOwnerArgs, Std.HashMap.getElem_insert,
    hn.1, hn.2.1, hn.2.2, Ne.symm hn.1, Ne.symm hn.2.1, Ne.symm hn.2.2]

theorem safeRemoveOwnerDecrement (evm : EVM.State) {s : SlotMap} (hs : evm.storage = s)
    (prev key threshold : UInt256)
    (hnz : ownerCount s ≠ ⟨0⟩) :
    evalExpr? config (removeOwnerFrame prev key threshold) evm (dec256 (.storage ownerCountRef)) =
      .ok (.int (Int.ofNat (UInt256.sub (ownerCount s) ⟨1⟩).toNat)) := by
  apply evalExpr_checkedSub256_ok
    (safeEvalOwnerCount evm hs _ (safeRemoveOwnerLocal prev key threshold "ownerCount" (by decide)))
    (b := ⟨1⟩) (by simp [evalExpr?]; rfl) rfl
  have hpos : (ownerCount s).toNat ≠ 0 := fun hz ↦ hnz (uint256_toNat_eq_zero hz)
  change 1 ≤ (ownerCount s).toNat
  omega

theorem safeRemoveOwnerPrefix {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (prev key threshold : UInt256) {result : ExecResult}
    (hvalue : evm₀.executionEnv.weiValue = ⟨0⟩)
    (hauth : evm₀.executionEnv.source = evm₀.executionEnv.codeOwner)
    (hnz : ownerCount s ≠ ⟨0⟩)
    (htail : ExecBlock config (removeOwnerFrame prev key threshold)
      (evm₀.setStorage (removeOwnerCountSlots s)) removeOwnerTail result)
    (hperm : evm₀.executionEnv.perm = true) :
    ExecBlock config (removeOwnerFrame prev key threshold) (evm₀.setStorage s)
      removeownerTransition.body result :=
  .consNormal (.requireTrue (evalCallvalueEq_true
      (by simpa only [setStorage_executionEnv] using hvalue)))
    (.consNormal (.requireTrue (by simpa [hauth] using safeEvalAuthorized (evm₀.setStorage s) _))
      (.consNormal (.assign (hperm := Or.inr (by simpa only [setStorage_executionEnv] using hperm))
        (safeRemoveOwnerDecrement _ (storage_setStorage hex s) prev key threshold hnz)
        (safeAssignOwnerCount hex s _ _
          (safeRemoveOwnerLocal prev key threshold "ownerCount" (by decide)))) htail))

theorem safeRemoveOwnerUnderflow (evm : EVM.State) {s : SlotMap} (hs : evm.storage = s)
    (prev key threshold : UInt256)
    (hvalue : evm.executionEnv.weiValue = ⟨0⟩)
    (hauth : evm.executionEnv.source = evm.executionEnv.codeOwner)
    (hz : ownerCount s = ⟨0⟩) :
    ExecTransitionBody config contract evm (removeOwnerArgs prev key threshold)
      removeownerTransition.body .reverted := by
  have he := evalExpr_checkedSub256_revert
    (safeEvalOwnerCount evm hs _ (safeRemoveOwnerLocal prev key threshold "ownerCount" (by decide)))
    (b := ⟨1⟩) (y := .intLit 1) (by simp [evalExpr?]; rfl) (by rw [hz]; decide)
  exact .execBlockRevert (.consNormal (.requireTrue (evalCallvalueEq_true hvalue))
    (.consNormal (.requireTrue (by simpa [hauth] using safeEvalAuthorized evm _))
      (.consRevert (.assignExprRevert he))))

theorem safeRemoveOwnerStatic {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (prev key threshold : UInt256)
    (hvalue : evm₀.executionEnv.weiValue = ⟨0⟩)
    (hauth : evm₀.executionEnv.source = evm₀.executionEnv.codeOwner)
    (hnz : ownerCount s ≠ ⟨0⟩) (hperm : evm₀.executionEnv.perm = false) :
    ExecTransitionBody config contract (evm₀.setStorage s)
      (removeOwnerArgs prev key threshold) removeownerTransition.body .staticViolation :=
  .execBlockStatic (.consNormal (.requireTrue (evalCallvalueEq_true
      (by simpa only [setStorage_executionEnv] using hvalue)))
    (.consNormal (.requireTrue (by simpa [hauth] using safeEvalAuthorized (evm₀.setStorage s) _))
      (.consStatic (.assignStatic (safeRemoveOwnerDecrement _ (storage_setStorage hex s) prev key threshold hnz)
        (safeAssignOwnerCount hex s _ _
          (safeRemoveOwnerLocal prev key threshold "ownerCount" (by decide)))
        (by simpa only [setStorage_executionEnv] using hperm)))))

theorem safeRemoveOwnerCountGuard (evm : EVM.State) {s : SlotMap} (hs : evm.storage = s)
    (prev key threshold : UInt256) :
    evalExpr? config (removeOwnerFrame prev key threshold) evm
      (geE (.storage ownerCountRef) (.var "_threshold")) =
      .ok (.bool (decide (threshold.toNat ≤ (ownerCount s).toNat))) := by
  have he := safeEvalOwnerCount evm hs _
    (safeRemoveOwnerLocal prev key threshold "ownerCount" (by decide))
  change evalExpr? config (removeOwnerFrame prev key threshold) evm (.storage ownerCountRef) = _
    at he
  rw [geE, evalExpr_binary_nonshort (by decide) (by decide), he, safeRemoveOwnerEvalThreshold]
  simp [evalBinaryOp?, EvalResult.bind, bind, pure]

theorem safeRemoveOwnerCountTooSmall (evm : EVM.State) {s : SlotMap}
    (hs : evm.storage = s) (prev key threshold : UInt256)
    (hle : ¬threshold.toNat ≤ (ownerCount s).toNat) :
    ExecBlock config (removeOwnerFrame prev key threshold) evm removeOwnerTail .reverted :=
  .consRevert (.requireFalse (by
    simpa [hle] using safeRemoveOwnerCountGuard evm hs prev key threshold))

theorem safeRemoveOwnerCanRemove (evm : EVM.State) {s : SlotMap} (hs : evm.storage = s)
    (prev key threshold : UInt256)
    (hp : prev.toNat < EVM.addressModulus) (hc : key.toNat < EVM.addressModulus)
    (hv : validOwner evm.accountMap evm.executionEnv key) (hl : ownerLink s prev = key) :
    ExecStmt config (removeOwnerFrame prev key threshold) evm
      (.internalCall "requireCanRemoveOwner" [.var "prevOwner", .var "owner"] "_ok")
      (.ok (removeOwnerFrame₁ prev key threshold) evm) := by
  apply internalCallFunctionReturn (callee := requireCanRemoveOwnerFunction)
    (argVals := [.address (AccountAddress.ofNat prev.toNat),
      .address (AccountAddress.ofNat key.toNat)]) (locals := canRemoveOwnerArgs prev key)
    (calleeStele := canRemoveOwnerFrame prev key)
  · simp [removeOwnerFrame, removeOwnerArgs, evalExprs?, evalExpr?, EvalResult.ofOption,
      EvalResult.bind, bind, pure, Std.HashMap.getElem_insert]
  · rfl
  · rfl
  · exact safeCanRemoveOwnerSource evm hs prev key hp hc hv hl

theorem safeRemoveOwnerGuardRevert (evm : EVM.State) {s : SlotMap}
    (hs : evm.storage = s) (prev key threshold : UInt256)
    (hle : threshold.toNat ≤ (ownerCount s).toNat)
    (hbody : ExecFuncBody config (canRemoveOwnerFrame prev key) evm
      requireCanRemoveOwnerFunction.body .reverted) :
    ExecBlock config (removeOwnerFrame prev key threshold) evm removeOwnerTail .reverted := by
  have hcall : ExecStmt config (removeOwnerFrame prev key threshold) evm
      (.internalCall "requireCanRemoveOwner" [.var "prevOwner", .var "owner"] "_ok") .reverted := by
    apply internalCallFunctionRevert (callee := requireCanRemoveOwnerFunction)
      (argVals := [.address (AccountAddress.ofNat prev.toNat),
        .address (AccountAddress.ofNat key.toNat)]) (locals := canRemoveOwnerArgs prev key)
    · simp [removeOwnerFrame, removeOwnerArgs, evalExprs?, evalExpr?, EvalResult.ofOption,
        EvalResult.bind, bind, pure, Std.HashMap.getElem_insert]
    · rfl
    · rfl
    · exact hbody
  exact .consNormal (.requireTrue (by
    simpa [hle] using safeRemoveOwnerCountGuard evm hs prev key threshold)) (.consRevert hcall)

theorem safeRemoveOwnerEval₁ (evm : EVM.State) (prev key threshold : UInt256) :
    evalExpr? config (removeOwnerFrame₁ prev key threshold) evm (.var "owner") =
      .ok (.address (AccountAddress.ofNat key.toNat)) := by
  simp [removeOwnerFrame₁, removeOwnerFrame, removeOwnerArgs, resumeAfterInternalCall,
    evalExpr?, EvalResult.ofOption, Std.HashMap.getElem_insert]

theorem safeRemoveOwnerEvalPrev₁ (evm : EVM.State) (prev key threshold : UInt256) :
    evalExpr? config (removeOwnerFrame₁ prev key threshold) evm (.var "prevOwner") =
      .ok (.address (AccountAddress.ofNat prev.toNat)) := by
  simp [removeOwnerFrame₁, removeOwnerFrame, removeOwnerArgs, resumeAfterInternalCall,
    evalExpr?, EvalResult.ofOption, Std.HashMap.getElem_insert]

theorem safeRemoveOwnerEvalThreshold₁ (evm : EVM.State) (prev key threshold : UInt256) :
    evalExpr? config (removeOwnerFrame₁ prev key threshold) evm (.var "_threshold") =
      .ok (.int (Int.ofNat threshold.toNat)) := by
  simp [removeOwnerFrame₁, removeOwnerFrame, removeOwnerArgs, resumeAfterInternalCall,
    evalExpr?, EvalResult.ofOption, Std.HashMap.getElem_insert]

theorem safeRemoveOwnerLocal₁ (prev key threshold : UInt256) (name : Ident)
    (hn : name ≠ "prevOwner" ∧ name ≠ "owner" ∧ name ≠ "_threshold" ∧ name ≠ "_ok") :
    (removeOwnerFrame₁ prev key threshold).locals[name]? = none := by
  simp [removeOwnerFrame₁, removeOwnerFrame, removeOwnerArgs, resumeAfterInternalCall,
    Std.HashMap.getElem_insert, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2,
    Ne.symm hn.1, Ne.symm hn.2.1, Ne.symm hn.2.2.1, Ne.symm hn.2.2.2]

theorem safeRemoveOwnerLinksPrefix {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (prev key threshold : UInt256) {result : ExecResult}
    (hp : prev.toNat < EVM.addressModulus) (hc : key.toNat < EVM.addressModulus)
    (hle : threshold.toNat ≤ (ownerCount s).toNat)
    (hv : validOwner evm₀.accountMap evm₀.executionEnv key) (hl : ownerLink s prev = key)
    (ht : ExecStmt config (removeOwnerFrame₁ prev key threshold)
      (evm₀.setStorage (removeOwnerLinks s prev key)) thresholdChangeStmt result)
    (hperm : evm₀.executionEnv.perm = true) :
    ExecBlock config (removeOwnerFrame prev key threshold) (evm₀.setStorage s)
      removeOwnerTail result := by
  have hb := safeRemoveOwnerLocal₁ prev key threshold "owners" (by decide)
  have hload := safeEvalOwnerLink _ (storage_setStorage hex s) _ _ key hb hc
    (safeRemoveOwnerEval₁ _ prev key threshold)
  have hfirst := safeAssignOwnerLink hex s _ _ prev (ownerLink s key) hb hp
    (solcAddrMask_result_canonical _) (safeRemoveOwnerEvalPrev₁ _ prev key threshold)
  have hsecond := safeAssignOwnerLink hex (writeOwnerLink s prev (ownerLink s key)) _ _ key ⟨0⟩
    hb hc (by decide) (safeRemoveOwnerEval₁ _ prev key threshold)
  have hperm' : (evm₀.setStorage s).executionEnv.perm = true := by
    simpa only [setStorage_executionEnv] using hperm
  exact .consNormal (.requireTrue (by
    simpa [hle] using safeRemoveOwnerCountGuard _ (storage_setStorage hex s) prev key threshold))
    (.consNormal (safeRemoveOwnerCanRemove _ (storage_setStorage hex s) prev key threshold hp hc
        ((validOwner_setStorage hex s key).2 hv) hl)
      (.consNormal (.assign (hperm := Or.inr hperm') hload hfirst)
        (.consNormal (.assign (hperm := Or.inr (by simpa only [setStorage_executionEnv] using hperm)) (evalAddressLiteral _ _ _ (AccountAddress.ofNat 0)) hsecond)
          (.consNormal (.emit (hperm := by simpa only [setStorage_executionEnv] using hperm) (evalExprs?_singleton (safeRemoveOwnerEval₁ _ prev key threshold)))
            (execBlock_singleton ht)))))

theorem safeRemoveOwnerUnauthorized (evm : EVM.State) (locals : Store)
    (hvalue : evm.executionEnv.weiValue = ⟨0⟩)
    (hauth : evm.executionEnv.source ≠ evm.executionEnv.codeOwner) :
    ExecTransitionBody config contract evm locals removeownerTransition.body .reverted :=
  .execBlockRevert (nonpayableSecondRequireReverts hvalue
    (by simpa [hauth] using safeEvalAuthorized evm _))

end Benchmarks.Safe.V2_0e91d99
