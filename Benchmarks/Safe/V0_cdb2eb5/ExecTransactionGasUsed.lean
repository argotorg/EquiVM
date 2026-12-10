import Benchmarks.Safe.V0_cdb2eb5.ExecTransactionExecuteTrace
import Benchmarks.Safe.V0_cdb2eb5.SafeSubSource
import Benchmarks.Safe.V0_cdb2eb5.SafeSubTrace
import Benchmarks.Safe.V0_cdb2eb5.Blocks.Runtime_020

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
open Benchmarks.Safe.V0_cdb2eb5.RuntimeBlocks

namespace Benchmarks.Safe.V0_cdb2eb5

def execResultSaved (p : ExecTransactionInput) (src : Nat)
    (sigPtr guard hash : UInt256) (z : Bool) (R : List UInt256) : List UInt256 :=
  [guard, hash, z.toUInt256, sigPtr, UInt256.ofNat p.tx.refundReceiver.val,
    UInt256.ofNat p.tx.gasToken.val, p.tx.gasPrice, p.tx.baseGas, p.tx.safeTxGas, p.tx.operation,
    UInt256.ofNat p.tx.payload.size, UInt256.ofNat src, p.tx.value,
    UInt256.ofNat p.tx.target.val] ++ R

def execGasUsedFrame (locals : Store) (before after : UInt256) : Frame :=
  { contract := contract
    locals := (locals.insert "gasAfter" (uint256Value after)).insert
      "gasUsed" (uint256Value (UInt256.sub before after)) }

set_option maxRecDepth 100000 in
theorem safeExecGasUsed (p : ExecTransactionInput) (evm : EVM.State)
    {I g s0 σ k C aw mem rdata src locals} {sigPtr guard hash before : UInt256}
    {z : Bool} {R : List UInt256}
    (h : RD fork safeBytecode I g s0 ⟨3846⟩
      (z.toUInt256 :: before :: execGuardSaved p src sigPtr guard hash R)
      mem aw rdata σ k C)
    (hb : locals["gasBefore"]? = some (uint256Value before))
    (hov : R.length + 28 ≤ 1024) :
    (RDrev fork safeBytecode g s0 ∧ ExecBlock fork config { contract := contract, locals := locals }
      evm (exectransactionTransition.body.drop 13) .reverted) ∨
    ∃ after k' C',
      (∀ result, ExecBlock fork config (execGasUsedFrame locals before after) evm
        (exectransactionTransition.body.drop 15) result →
        ExecBlock fork config { contract := contract, locals := locals } evm
          (exectransactionTransition.body.drop 13) result) ∧
      RD fork safeBytecode I g s0 ⟨3859⟩
        (UInt256.sub before after :: before :: execResultSaved p src sigPtr guard hash z R)
        mem aw rdata σ k' C' := by
  let after := (g.subNat (C + 9 + 2)).toUInt256
  have h₁ := safeRuntime_block_3846 (by simp [execGuardSaved]; omega) h
  change RD fork safeBytecode I g s0 _
    (after :: before :: ⟨3859⟩ :: before :: execResultSaved p src sigPtr guard hash z R)
    _ _ _ _ _ _ at h₁
  let f : Frame :=
    { contract := contract, locals := locals.insert "gasAfter" (uint256Value after) }
  have ha : evalExpr? config f evm (.var "gasBefore") = .ok (uint256Value before) := by
    apply evalLocalValue
    simp [f, Std.HashMap.getElem?_insert, hb]
  have hy : evalExpr? config f evm (.var "gasAfter") = .ok (uint256Value after) := by
    apply evalLocalValue
    simp [f]
  by_cases hfit : after.toNat ≤ before.toNat
  · obtain ⟨k₂, C₂, h₂⟩ := safeSubTrace h₁ hfit (by simp [execResultSaved]; omega)
      (by exact safeJumpdest rfl rfl)
    have hs := safeInternalSub (fork := fork) rfl ha hy hfit (retVar := "gasUsed")
    exact .inr ⟨after, k₂, C₂,
      fun _ ht ↦ .consNormal (.letGas after) (.consNormal hs ht), h₂⟩
  · have hr := safeSubUnderflow h₁ (by omega) (by simp [execResultSaved]; omega)
    have hs := safeInternalSubUnderflow (fork := fork) rfl ha hy (by omega) (retVar := "gasUsed")
    exact .inl ⟨hr, .consNormal (.letGas after) (.consRevert hs)⟩

end Benchmarks.Safe.V0_cdb2eb5
