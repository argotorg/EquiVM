import Benchmarks.Safe.V3_77901a5.OwnerGuardTraces
import Benchmarks.Safe.V3_77901a5.OwnerCount
import Benchmarks.Safe.V3_77901a5.ThresholdChange

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace Benchmarks.Safe.V3_77901a5

def addOwnerArgs (key threshold : UInt256) : Store :=
  ((∅ : Store).insert "owner" (.address (AccountAddress.ofNat key.toNat))).insert
    "_threshold" (.int (Int.ofNat threshold.toNat))

def addOwnerFrame (key threshold : UInt256) : Frame :=
  { contract := contract, locals := addOwnerArgs key threshold }

def addOwnerFrame₁ (key threshold : UInt256) : Frame :=
  resumeAfterInternalCall (addOwnerFrame key threshold) "_ok" none

def addOwnerLinks (s : SlotMap) (key : UInt256) : SlotMap :=
  writeOwnerLink (writeOwnerLink s key (ownerLink s ⟨1⟩)) ⟨1⟩ key

def addOwnerCountSlots (s : SlotMap) : SlotMap :=
  s.store ⟨3⟩ (UInt256.add (ownerCount s) ⟨1⟩)

def addOwnerTail : List Stmt :=
  [ .assign .storage ownerCountRef (inc256 (.storage ownerCountRef)),
    .emit "AddedOwner" [.var "owner"],
    .ite (neE (.storage thresholdRef) (.var "_threshold"))
      [.internalCall "changeThresholdBody" [.var "_threshold"] "_thresholdChanged"] [] ]

def addOwnerThresholdStmt : Stmt :=
  .ite (neE (.storage thresholdRef) (.var "_threshold"))
    [.internalCall "changeThresholdBody" [.var "_threshold"] "_thresholdChanged"] []

theorem safeAddOwnerEval (evm : EVM.State) (key threshold : UInt256) :
    evalExpr? config (addOwnerFrame₁ key threshold) evm (.var "owner") =
      .ok (.address (AccountAddress.ofNat key.toNat)) := by
  simp [addOwnerFrame₁, addOwnerFrame, addOwnerArgs, resumeAfterInternalCall,
    evalExpr?, EvalResult.ofOption, Std.HashMap.getElem_insert]

theorem safeAddOwnerEvalThreshold (evm : EVM.State) (key threshold : UInt256) :
    evalExpr? config (addOwnerFrame₁ key threshold) evm (.var "_threshold") =
      .ok (.int (Int.ofNat threshold.toNat)) := by
  simp [addOwnerFrame₁, addOwnerFrame, addOwnerArgs, resumeAfterInternalCall,
    evalExpr?, EvalResult.ofOption, Std.HashMap.getElem_insert]

theorem safeAddOwnerLocal (key threshold : UInt256) (name : Ident)
    (hn : name ≠ "owner" ∧ name ≠ "_threshold" ∧ name ≠ "_ok") :
    (addOwnerFrame₁ key threshold).locals[name]? = none := by
  simp [addOwnerFrame₁, addOwnerFrame, addOwnerArgs, resumeAfterInternalCall,
    Std.HashMap.getElem_insert, hn.1, hn.2.1, hn.2.2,
    Ne.symm hn.1, Ne.symm hn.2.1, Ne.symm hn.2.2]

theorem safeAddOwnerCanAdd {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (key threshold : UInt256)
    (hc : key.toNat < EVM.addressModulus)
    (hv : validOwner evm₀.accountMap evm₀.executionEnv key) (he : ownerLink s key = ⟨0⟩) :
    ExecStmt config (addOwnerFrame key threshold) (evm₀.setStorage s)
      (.internalCall "requireCanAddOwner" [.var "owner"] "_ok")
      (.ok (addOwnerFrame₁ key threshold) (evm₀.setStorage s)) := by
  apply internalCallFunctionReturn (callee := requireCanAddOwnerFunction)
    (argVals := [.address (AccountAddress.ofNat key.toNat)])
    (locals := canAddOwnerArgs key) (calleeStele := canAddOwnerFrame key)
  · simp [addOwnerFrame, addOwnerArgs, evalExprs?, evalExpr?, EvalResult.ofOption,
      EvalResult.bind, bind, pure, Std.HashMap.getElem_insert]
  · rfl
  · rfl
  · exact safeCanAddOwnerSource _ (storage_setStorage hex s) key hc
      ((validOwner_setStorage hex s key).2 hv) he

theorem safeAddOwnerPrefix {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (key threshold : UInt256) {result : ExecResult}
    (hc : key.toNat < EVM.addressModulus)
    (hvalue : evm₀.executionEnv.weiValue = ⟨0⟩)
    (hauth : evm₀.executionEnv.source = evm₀.executionEnv.codeOwner)
    (hv : validOwner evm₀.accountMap evm₀.executionEnv key) (he : ownerLink s key = ⟨0⟩)
    (htail : ExecBlock config (addOwnerFrame₁ key threshold)
      (evm₀.setStorage (addOwnerLinks s key)) addOwnerTail result)
    (hperm : evm₀.executionEnv.perm = true) :
    ExecBlock config (addOwnerFrame key threshold) (evm₀.setStorage s)
      addownerwiththresholdTransition.body result := by
  have hb := safeAddOwnerLocal key threshold "owners" (by decide)
  have hload := safeEvalOwnerLink _ (storage_setStorage hex s) _ sentinelAddr ⟨1⟩ hb (by decide)
    (safeEvalOwnerSentinel _ _)
  have hfirst := safeAssignOwnerLink hex s _ _ key (ownerLink s ⟨1⟩) hb hc
    (solcAddrMask_result_canonical _) (safeAddOwnerEval _ key threshold)
  have hsecond := safeAssignOwnerLink hex (writeOwnerLink s key (ownerLink s ⟨1⟩))
    _ sentinelAddr ⟨1⟩ key hb (by decide) hc (safeEvalOwnerSentinel _ _)
  exact .consNormal (.requireTrue (evalCallvalueEq_true
      (by simpa only [setStorage_executionEnv] using hvalue)))
    (.consNormal (.requireTrue (by simpa [hauth] using safeEvalAuthorized (evm₀.setStorage s) _))
      (.consNormal (safeAddOwnerCanAdd hex s key threshold hc hv he)
        (.consNormal (.assign (hperm := Or.inr (by simpa only [setStorage_executionEnv] using hperm)) hload hfirst)
          (.consNormal (.assign (hperm := Or.inr (by simpa only [setStorage_executionEnv] using hperm)) (safeAddOwnerEval _ key threshold) hsecond) htail))))

theorem safeAddOwnerIncrement {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (key threshold : UInt256)
    (hno : (ownerCount s).toNat + 1 < UInt256.size)
    (hperm : evm₀.executionEnv.perm = true) :
    ExecStmt config (addOwnerFrame₁ key threshold) (evm₀.setStorage s)
      (.assign .storage ownerCountRef (inc256 (.storage ownerCountRef)))
      (.ok (addOwnerFrame₁ key threshold) (evm₀.setStorage (addOwnerCountSlots s))) := by
  have hb := safeAddOwnerLocal key threshold "ownerCount" (by decide)
  exact .assign (hperm := Or.inr (by simpa only [setStorage_executionEnv] using hperm))
    (checkedAddSourceOk (safeEvalOwnerCount _ (storage_setStorage hex s) _ hb)
      (b := ⟨1⟩) (by simp [evalExpr?]; rfl) hno) (safeAssignOwnerCount hex s _ _ hb)

theorem safeAddOwnerIncrementOverflow (evm : EVM.State) {s : SlotMap}
    (hs : evm.storage = s) (key threshold : UInt256)
    (hno : ¬(ownerCount s).toNat + 1 < UInt256.size) :
    ExecBlock config (addOwnerFrame₁ key threshold) evm addOwnerTail .reverted :=
  .consRevert (.assignExprRevert (checkedAddSourceOverflow
    (safeEvalOwnerCount evm hs _ (safeAddOwnerLocal key threshold "ownerCount" (by decide)))
    (b := ⟨1⟩) (by simp [evalExpr?]; rfl) (by change UInt256.size ≤ _ + 1; omega)))

theorem safeAddOwnerThresholdGuard (evm : EVM.State) {s : SlotMap}
    (hs : evm.storage = s) (key threshold : UInt256) :
    evalExpr? config (addOwnerFrame₁ key threshold) evm
      (neE (.storage thresholdRef) (.var "_threshold")) =
      .ok (.bool (decide (storedThreshold s ≠ threshold))) :=
  safeThresholdChangeGuard evm hs _ threshold
    (safeAddOwnerLocal key threshold "threshold" (by decide))
    (safeAddOwnerEvalThreshold evm key threshold)

theorem safeAddOwnerThresholdUnchanged (evm : EVM.State) {s : SlotMap}
    (hs : evm.storage = s) (key threshold : UInt256)
    (ht : storedThreshold s = threshold) :
    ExecStmt config (addOwnerFrame₁ key threshold) evm addOwnerThresholdStmt
      (.ok (addOwnerFrame₁ key threshold) evm) :=
  safeThresholdChangeUnchanged evm hs _ threshold
    (safeAddOwnerLocal key threshold "threshold" (by decide))
    (safeAddOwnerEvalThreshold _ key threshold) ht

theorem safeAddOwnerThresholdChanged {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀)
    (s : SlotMap) (key threshold : UInt256)
    (ht : storedThreshold s ≠ threshold)
    (hle : threshold.toNat ≤ (ownerCount s).toNat) (hnz : threshold ≠ ⟨0⟩)
    (hperm : evm₀.executionEnv.perm = true) :
    ExecStmt config (addOwnerFrame₁ key threshold) (evm₀.setStorage s)
      addOwnerThresholdStmt
      (.ok (resumeAfterInternalCall (addOwnerFrame₁ key threshold) "_thresholdChanged" none)
        (evm₀.setStorage (s.store ⟨4⟩ threshold))) :=
  safeThresholdChangeChanged (hperm := hperm) hex s _ threshold
    (safeAddOwnerLocal key threshold "threshold" (by decide))
    (safeAddOwnerEvalThreshold _ key threshold) ht hle hnz

theorem safeAddOwnerThresholdRevert (evm : EVM.State) {s : SlotMap}
    (hs : evm.storage = s) (key threshold : UInt256)
    (ht : storedThreshold s ≠ threshold)
    (hb : ExecFuncBody config (thresholdFrame threshold) evm changeThresholdBodyFunction.body
      .reverted) :
    ExecStmt config (addOwnerFrame₁ key threshold) evm addOwnerThresholdStmt .reverted :=
  safeThresholdChangeRevert evm hs _ threshold
    (safeAddOwnerLocal key threshold "threshold" (by decide))
    (safeAddOwnerEvalThreshold _ key threshold) ht hb

theorem safeAddOwnerTailOK {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (key threshold : UInt256) {frame' evm'}
    (hno : (ownerCount s).toNat + 1 < UInt256.size)
    (ht : ExecStmt config (addOwnerFrame₁ key threshold)
      (evm₀.setStorage (addOwnerCountSlots s)) addOwnerThresholdStmt (.ok frame' evm'))
    (hperm : evm₀.executionEnv.perm = true) :
    ExecBlock config (addOwnerFrame₁ key threshold) (evm₀.setStorage s) addOwnerTail
      (.ok frame' evm') :=
  .consNormal (safeAddOwnerIncrement hex s key threshold hno hperm)
    (.consNormal (.emit (hperm := by simpa only [setStorage_executionEnv] using hperm) (evalExprs?_singleton (safeAddOwnerEval _ key threshold)))
      (.consNormal ht .nil))

theorem safeAddOwnerTailRevert {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (key threshold : UInt256)
    (hno : (ownerCount s).toNat + 1 < UInt256.size)
    (ht : ExecStmt config (addOwnerFrame₁ key threshold)
      (evm₀.setStorage (addOwnerCountSlots s)) addOwnerThresholdStmt .reverted)
    (hperm : evm₀.executionEnv.perm = true) :
    ExecBlock config (addOwnerFrame₁ key threshold) (evm₀.setStorage s) addOwnerTail
      .reverted :=
  .consNormal (safeAddOwnerIncrement hex s key threshold hno hperm)
    (.consNormal (.emit (hperm := by simpa only [setStorage_executionEnv] using hperm) (evalExprs?_singleton (safeAddOwnerEval _ key threshold)))
      (.consRevert ht))

theorem safeAddOwnerSourceStatic {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (key threshold : UInt256)
    (hc : key.toNat < EVM.addressModulus)
    (hvalue : evm₀.executionEnv.weiValue = ⟨0⟩)
    (hauth : evm₀.executionEnv.source = evm₀.executionEnv.codeOwner)
    (hv : validOwner evm₀.accountMap evm₀.executionEnv key) (he : ownerLink s key = ⟨0⟩)
    (hperm : evm₀.executionEnv.perm = false) :
    ExecTransitionBody config contract (evm₀.setStorage s) (addOwnerArgs key threshold)
      addownerwiththresholdTransition.body .staticViolation := by
  have hb := safeAddOwnerLocal key threshold "owners" (by decide)
  have hload := safeEvalOwnerLink _ (storage_setStorage hex s) _ sentinelAddr ⟨1⟩ hb (by decide)
    (safeEvalOwnerSentinel _ _)
  have hfirst := safeAssignOwnerLink hex s _ _ key (ownerLink s ⟨1⟩) hb hc
    (solcAddrMask_result_canonical _) (safeAddOwnerEval _ key threshold)
  exact .execBlockStatic (.consNormal (.requireTrue (evalCallvalueEq_true
      (by simpa only [setStorage_executionEnv] using hvalue)))
    (.consNormal (.requireTrue (by simpa [hauth] using safeEvalAuthorized (evm₀.setStorage s) _))
      (.consNormal (safeAddOwnerCanAdd hex s key threshold hc hv he)
        (.consStatic (.assignStatic hload hfirst
          (by simpa only [setStorage_executionEnv] using hperm))))))

theorem safeAddOwnerSourceGuardRevert (evm : EVM.State) (key threshold : UInt256)
    (hvalue : evm.executionEnv.weiValue = ⟨0⟩)
    (hauth : evm.executionEnv.source = evm.executionEnv.codeOwner)
    (hbody : ExecFuncBody config (canAddOwnerFrame key) evm requireCanAddOwnerFunction.body
      .reverted) :
    ExecTransitionBody config contract evm (addOwnerArgs key threshold)
      addownerwiththresholdTransition.body .reverted := by
  have hcall : ExecStmt config (addOwnerFrame key threshold) evm
      (.internalCall "requireCanAddOwner" [.var "owner"] "_ok") .reverted := by
    apply internalCallFunctionRevert (callee := requireCanAddOwnerFunction)
      (argVals := [.address (AccountAddress.ofNat key.toNat)]) (locals := canAddOwnerArgs key)
    · simp [addOwnerFrame, addOwnerArgs, evalExprs?, evalExpr?, EvalResult.ofOption,
        EvalResult.bind, bind, pure, Std.HashMap.getElem_insert]
    · rfl
    · rfl
    · exact hbody
  exact .execBlockRevert (.consNormal (.requireTrue (evalCallvalueEq_true hvalue))
    (.consNormal (.requireTrue (by simpa [hauth] using safeEvalAuthorized evm _)) (.consRevert
      hcall)))

theorem safeAddOwnerSourceUnauthorized (evm : EVM.State) (locals : Store)
    (hvalue : evm.executionEnv.weiValue = ⟨0⟩)
    (hauth : evm.executionEnv.source ≠ evm.executionEnv.codeOwner) :
    ExecTransitionBody config contract evm locals addownerwiththresholdTransition.body .reverted :=
  .execBlockRevert (nonpayableSecondRequireReverts hvalue
    (by simpa [hauth] using safeEvalAuthorized evm _))

end Benchmarks.Safe.V3_77901a5
