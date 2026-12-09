import Benchmarks.Safe.V2_0e91d99.OwnerCount
import Benchmarks.Safe.V2_0e91d99.Threshold

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace Benchmarks.Safe.V2_0e91d99

def thresholdChangeStmt : Stmt :=
  .ite (neE (.storage thresholdRef) (.var "_threshold"))
    [.internalCall "changeThresholdBody" [.var "_threshold"] "_thresholdChanged"] []

theorem safeThresholdChangeGuard (evm : EVM.State) {s : SlotMap}
    (hs : evm.storage = s) (locals : Store) (value : UInt256)
    (hb : locals["threshold"]? = none)
    (he : evalExpr? config { contract := contract, locals := locals } evm (.var "_threshold") =
      .ok (.int (Int.ofNat value.toNat))) :
    evalExpr? config { contract := contract, locals := locals } evm
      (neE (.storage thresholdRef) (.var "_threshold")) =
      .ok (.bool (decide (storedThreshold s ≠ value))) := by
  rw [neE, evalExpr_binary_nonshort (by decide) (by decide), safeEvalStoredThreshold evm hs locals
    hb, he]
  simp [evalBinaryOp?, EvalResult.bind, bind, pure]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, Value.int.injEq, Int.natCast_inj, decide_eq_true_eq]
  exact ⟨u256_inj, congrArg UInt256.toNat⟩

theorem safeThresholdChangeUnchanged (evm : EVM.State) {s : SlotMap}
    (hs : evm.storage = s) (locals : Store) (value : UInt256)
    (hb : locals["threshold"]? = none)
    (he : evalExpr? config { contract := contract, locals := locals } evm (.var "_threshold") =
      .ok (.int (Int.ofNat value.toNat)))
    (ht : storedThreshold s = value) :
    ExecStmt config { contract := contract, locals := locals } evm thresholdChangeStmt
      (.ok { contract := contract, locals := locals } evm) :=
  .iteFalse (by simpa only [ht, ne_eq, not_true_eq_false, decide_false] using
    safeThresholdChangeGuard evm hs locals value hb he) .nil

theorem safeThresholdChangeChanged {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (locals : Store) (value : UInt256)
    (hb : locals["threshold"]? = none)
    (he : evalExpr? config { contract := contract, locals := locals } (evm₀.setStorage s)
      (.var "_threshold") = .ok (.int (Int.ofNat value.toNat)))
    (ht : storedThreshold s ≠ value)
    (hle : value.toNat ≤ (ownerCount s).toNat) (hnz : value ≠ ⟨0⟩)
    (hperm : evm₀.executionEnv.perm = true) :
    ExecStmt config { contract := contract, locals := locals } (evm₀.setStorage s)
      thresholdChangeStmt
      (.ok (resumeAfterInternalCall { contract := contract, locals := locals }
        "_thresholdChanged" none)
        (evm₀.setStorage (s.store ⟨4⟩ value))) := by
  have hcall := internalCallFunctionReturn
    (caller := { contract := contract, locals := locals })
    (name := "changeThresholdBody") (retVar := "_thresholdChanged")
    (callee := changeThresholdBodyFunction) (evalExprs?_singleton he) rfl rfl
    (safeThresholdSource (hperm := hperm) hex s value hle hnz)
  exact .iteTrue (by simpa [ht] using safeThresholdChangeGuard _ (storage_setStorage hex s) locals value hb he)
    (.consNormal hcall .nil)

theorem safeThresholdChangeRevert (evm : EVM.State) {s : SlotMap}
    (hs : evm.storage = s) (locals : Store) (value : UInt256)
    (hb : locals["threshold"]? = none)
    (he : evalExpr? config { contract := contract, locals := locals } evm (.var "_threshold") =
      .ok (.int (Int.ofNat value.toNat)))
    (ht : storedThreshold s ≠ value)
    (hbody : ExecFuncBody config (thresholdFrame value) evm changeThresholdBodyFunction.body
      .reverted) :
    ExecStmt config { contract := contract, locals := locals } evm thresholdChangeStmt
      .reverted := by
  have hcall := internalCallFunctionRevert
    (caller := { contract := contract, locals := locals })
    (name := "changeThresholdBody") (retVar := "_thresholdChanged")
    (callee := changeThresholdBodyFunction) (evalExprs?_singleton he) rfl rfl hbody
  exact .iteTrue (by simpa [ht] using safeThresholdChangeGuard evm hs locals value hb he)
    (.consRevert hcall)

end Benchmarks.Safe.V2_0e91d99
