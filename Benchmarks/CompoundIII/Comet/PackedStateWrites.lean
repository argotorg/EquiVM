import Benchmarks.CompoundIII.Comet.PackedWrites
import Reasoning.ExternalCall

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace Benchmarks.CompoundIII.Comet

-- LIBRARY CANDIDATE: source-state update for one byte-aligned packed storage field.
def storePackedWord (evm : EVM.State) (slot data : UInt256) (offset size : Nat) : EVM.State :=
  evm.setStorage (evm.storage.store slot
    (packedWriteWord (evm.storage.load slot) data offset size))

-- LIBRARY CANDIDATE: slot-map update for one byte-aligned packed storage field.
def storePackedSlot (s : SlotMap) (slot data : UInt256) (offset size : Nat) : SlotMap :=
  s.store slot (packedWriteWord (s.load slot) data offset size)

-- LIBRARY CANDIDATE: lifting a slot-map packed write to the source state.
theorem setStorage_storePackedSlot (evm : EVM.State) (s : SlotMap) (slot data : UInt256)
    (offset size : Nat) :
    evm.setStorage (storePackedSlot s slot data offset size) =
      storePackedWord (evm.setStorage s) slot data offset size := by
  cases hacc : evm.accountMap.get? evm.executionEnv.codeOwner with
  | none =>
      rw [storePackedWord, setStorage_of_get?_none hacc, setStorage_of_get?_none hacc,
        setStorage_of_get?_none hacc]
  | some acc =>
      have hex : evm.accountMap.get? evm.executionEnv.codeOwner ≠ none := by
        rw [hacc]; exact Option.some_ne_none _
      rw [storePackedSlot, storePackedWord, setStorage_setStorage, storage_setStorage hex]

-- LIBRARY CANDIDATE: compose read-modify-write operations without a presence assumption.
theorem storageModify_compose (evm : EVM.State) (slot : UInt256) (f g : UInt256 → UInt256) :
    (let evm' := evm.setStorage
        (evm.storage.store slot (f (evm.storage.load slot)))
     evm'.setStorage
        (evm'.storage.store slot (g (evm'.storage.load slot)))) =
    evm.setStorage
      (evm.storage.store slot
        (g (f (evm.storage.load slot)))) := by
  dsimp only
  cases hacc : evm.accountMap.get? evm.executionEnv.codeOwner with
  | none => simp only [setStorage_of_get?_none hacc]
  | some acc =>
      have hex : evm.accountMap.get? evm.executionEnv.codeOwner ≠ none := by
        rw [hacc]; exact Option.some_ne_none _
      rw [storage_setStorage hex, setStorage_setStorage, SlotMap.store_store_self,
        SlotMap.load_store_self]

theorem storePackedWord_after_modify (evm : EVM.State) (slot data : UInt256)
    (offset size : Nat) (f : UInt256 → UInt256) :
    storePackedWord
      (evm.setStorage (evm.storage.store slot
        (f (evm.storage.load slot))))
      slot data offset size =
    evm.setStorage (evm.storage.store slot
      (packedWriteWord (f (evm.storage.load slot))
        data offset size)) := storageModify_compose evm slot f (packedWriteWord · data offset size)

end Benchmarks.CompoundIII.Comet
