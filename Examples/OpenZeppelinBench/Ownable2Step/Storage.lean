import Examples.OpenZeppelinBench.Ownable2Step.Common
import Examples.OpenZeppelinBench.Ownable2Step.Events
import Reasoning.Memory
import Reasoning.Storage
import Reasoning.WordArithmetic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Digits.Lemmas

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace OpenZeppelinBench.Ownable2Step

/-!
# Ownable2StepBench storage helpers

The contract has two scalar `address` slots.  The helper below proves the byte-level load/store
round trip for a Solidity `address` stored at offset 0 in a 32-byte EVM storage word.
-/


theorem ownable2StepSetAddressWord_eq (old addr : UInt256)
    (hcanon : addr.toNat < EVM.addressModulus) :
    ownable2StepSetAddressWord old addr =
      UInt256.ofNat (addr.toNat + (old.toNat / 2 ^ 160) * 2 ^ 160) := by
  simpa [ownable2StepSetAddressWord, setAddressOffset0Word] using
    setAddressOffset0Word_eq old addr hcanon

theorem ownable2StepSetAddressWord_toNat (old addr : UInt256)
    (hcanon : addr.toNat < EVM.addressModulus) :
    (ownable2StepSetAddressWord old addr).toNat =
      addr.toNat + (old.toNat / 2 ^ 160) * 2 ^ 160 := by
  simpa [ownable2StepSetAddressWord, setAddressOffset0Word] using
    setAddressOffset0Word_toNat old addr hcanon

theorem evalExpr_ownable2StepOwner (evm : EVM.State) {locals : Store}
    (hlocals : locals.get? "_owner" = none) :
    evalExpr? config { contract := contract, locals := locals } evm (.storage ownerRef) =
      .ok (.address (AccountAddress.ofNat
        (UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩)
          solcAddrMask).toNat)) := by
  have her : evalStorageRef config { contract := contract, locals := locals } evm
      ownerRef = .ok { base := "_owner", steps := [] } := by
    simp [evalStorageRef, evalStorageRefSteps, ownerRef, EvalResult.bind, pure, bind]
  have hty : storageTypeAt? contract.storage
      ({ base := "_owner", steps := [] } : EvaledStorageRef) = some (.elem .address) := by
    decide
  erw [evalExpr_storage_scalar (hbackend := rfl) (t := .address) (hbase := hlocals) (her := her)
    (hty := hty) (hloc := by rfl), storageLocLoad_address_offset0]

/-- The previous owner `_transferOwnership` reads from `_owner`. -/
def ownable2StepOldOwnerWord (evm : EVM.State) : UInt256 :=
  UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩) solcAddrMask

/-- The locals of a transition that has read the previous owner in state `evm`. -/
def ownable2StepOldOwnerStore (evm : EVM.State) : Store :=
  (∅ : Store).insert "oldOwner"
    (.address (AccountAddress.ofNat (ownable2StepOldOwnerWord evm).toNat))

/-- The frame of a transition that has read the previous owner in state `evm`. -/
abbrev ownable2StepOldOwnerFrame (evm : EVM.State) : Frame :=
  { contract := contract, locals := ownable2StepOldOwnerStore evm }

theorem ownable2StepOldOwnerStore_oldOwner (evm : EVM.State) :
    (ownable2StepOldOwnerStore evm).get? "oldOwner" =
      some (.address (AccountAddress.ofNat (ownable2StepOldOwnerWord evm).toNat)) := by
  rw [ownable2StepOldOwnerStore, store_get_self]

theorem evalExpr_ownable2StepOldOwner (evm evm' : EVM.State) :
    evalExpr? config (ownable2StepOldOwnerFrame evm) evm' (.var "oldOwner") =
      .ok (.address (AccountAddress.ofNat (ownable2StepOldOwnerWord evm).toNat)) := by
  rw [evalExpr?, ownable2StepOldOwnerStore_oldOwner]
  rfl

theorem ownable2StepOldOwnerStore_owner (evm : EVM.State) :
    (ownable2StepOldOwnerStore evm).get? "_owner" = none := by
  rw [ownable2StepOldOwnerStore, store_get_ne _ _ (by decide)]
  simp

theorem ownable2StepOldOwnerWord_ofNat_address (evm : EVM.State) :
    UInt256.ofNat (AccountAddress.ofNat (ownable2StepOldOwnerWord evm).toNat).val =
      ownable2StepOldOwnerWord evm :=
  addressWord_eq_ofNat_address (solcAddrMask_result_canonical _)

end OpenZeppelinBench.Ownable2Step
