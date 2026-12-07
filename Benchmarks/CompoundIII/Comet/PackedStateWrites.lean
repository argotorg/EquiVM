import Benchmarks.CompoundIII.Comet.PackedWrites
import Reasoning.ExternalCall

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace Benchmarks.CompoundIII.Comet

-- LIBRARY CANDIDATE: source-state update for one byte-aligned packed storage field.
def storePackedWord (evm : EVM.State) (slot data : UInt256) (offset size : Nat) : EVM.State :=
  Stele.EVM.storageStore evm evm.executionEnv.codeOwner slot
    (packedWriteWord (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner slot) data offset size)

-- LIBRARY CANDIDATE: slot-map update for one byte-aligned packed storage field.
def storePackedSlot (s : SlotMap) (slot data : UInt256) (offset size : Nat) : SlotMap :=
  s.store slot (packedWriteWord (s.load slot) data offset size)

-- LIBRARY CANDIDATE: reading the executing account's storage after replacing it.
theorem storageLoad_setStorage {evm : EVM.State}
    (hex : evm.accountMap.get? evm.executionEnv.codeOwner ≠ none) (s : SlotMap) (key : UInt256) :
    Stele.EVM.storageLoad (Stele.EVM.setStorage evm s) evm.executionEnv.codeOwner key =
      s.load key := by
  have h := Stele.EVM.storage_load (Stele.EVM.setStorage evm s) key
  rw [setStorage_executionEnv, storage_setStorage hex s] at h
  exact h.symm

-- LIBRARY CANDIDATE: lifting a slot-map packed write to the source state.
theorem setStorage_storePackedSlot (evm : EVM.State) (s : SlotMap) (slot data : UInt256)
    (offset size : Nat) :
    Stele.EVM.setStorage evm (storePackedSlot s slot data offset size) =
      storePackedWord (Stele.EVM.setStorage evm s) slot data offset size := by
  cases hacc : evm.accountMap.get? evm.executionEnv.codeOwner with
  | none =>
      rw [setStorage_of_get?_none hacc, setStorage_of_get?_none hacc, storePackedWord,
        storageStore_absent evm _ hacc]
  | some acc =>
      have hex : evm.accountMap.get? evm.executionEnv.codeOwner ≠ none := by
        rw [hacc]; exact Option.some_ne_none _
      rw [storePackedSlot, setStorage_slotStore, storePackedWord, setStorage_executionEnv,
        storageLoad_setStorage hex]

-- LIBRARY CANDIDATE: repeated writes to one slot, including an absent account.
theorem storageStore_same (evm : EVM.State) (owner : AccountAddress)
    (slot first last : UInt256) :
    Stele.EVM.storageStore (Stele.EVM.storageStore evm owner slot first) owner slot last =
      Stele.EVM.storageStore evm owner slot last := by
  have hm : (Stele.EVM.storageStore (Stele.EVM.storageStore evm owner slot first)
      owner slot last).accountMap = (Stele.EVM.storageStore evm owner slot last).accountMap := by
    rw [storageStore_accountMap, storageStore_accountMap, ← sstoreAccountMap_self_update,
      storageStore_accountMap]
  have hs := stateAccountMapUpdate_trans
    (storageStore_eq_accountMap_update evm owner slot first)
    (storageStore_eq_accountMap_update (Stele.EVM.storageStore evm owner slot first)
      owner slot last)
  rw [hm, storageStore_eq_accountMap_update] at hs
  exact hs.symm

-- LIBRARY CANDIDATE: compose read-modify-write operations without a presence assumption.
theorem storageModify_compose (evm : EVM.State) (slot : UInt256) (f g : UInt256 → UInt256) :
    (let evm' := Stele.EVM.storageStore evm evm.executionEnv.codeOwner slot
      (f (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner slot))
     Stele.EVM.storageStore evm' evm'.executionEnv.codeOwner slot
      (g (Stele.EVM.storageLoad evm' evm'.executionEnv.codeOwner slot))) =
    Stele.EVM.storageStore evm evm.executionEnv.codeOwner slot
      (g (f (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner slot))) := by
  dsimp only
  simp only [storageStore_executionEnv]
  cases hacc : evm.accountMap.get? evm.executionEnv.codeOwner with
  | none => simp only [storageStore_absent evm _ hacc]
  | some acc =>
      rw [storageLoad_storageStore_same_present evm _ hacc, storageStore_same]

theorem storePackedWord_after_modify (evm : EVM.State) (slot data : UInt256)
    (offset size : Nat) (f : UInt256 → UInt256) :
    storePackedWord
      (Stele.EVM.storageStore evm evm.executionEnv.codeOwner slot
        (f (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner slot)))
      slot data offset size =
    Stele.EVM.storageStore evm evm.executionEnv.codeOwner slot
      (packedWriteWord (f (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner slot))
        data offset size) := storageModify_compose evm slot f (packedWriteWord · data offset size)

end Benchmarks.CompoundIII.Comet
