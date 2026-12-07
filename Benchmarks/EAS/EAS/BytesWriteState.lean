import Benchmarks.EAS.EAS.StoredBytesWrite
open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
namespace Benchmarks.EAS.EAS

-- LIBRARY CANDIDATE: a lifted slot-map write keeps the source/EVM relation on its account map.
theorem sourceState_setStorage {s0 ee σ evm} (hs : SourceState s0 ee σ evm) (s : SlotMap) :
    SourceState s0 ee (Stele.EVM.setStorage evm s).accountMap (Stele.EVM.setStorage evm s) := by
  refine ⟨?_, ?_, rfl⟩
  · rw [← setStorage_eq_accountMap_update]
    exact hs.world
  · rw [setStorage_executionEnv]
    exact hs.env

theorem bytesWriteClean_accountMap (evm : EVM.State) (slot : UInt256) (oldLen newLen : Nat) :
    (Stele.EVM.setStorage evm (bytesWriteClean (Stele.EVM.storage evm) slot oldLen newLen)).accountMap =
      bytesCleanAccounts evm.accountMap evm.executionEnv slot oldLen newLen := by
  unfold bytesCleanAccounts bytesWriteClean
  split
  · rw [setStorage_storage]
  · exact clearSolidityBytesDataWordsFrom_accountMap _ _ _ _

theorem bytesWriteState_accountMap (evm : EVM.State) (slot : UInt256) (bytes : ByteArray)
    (oldLen : Nat) :
    (bytesWriteState evm slot bytes oldLen).accountMap =
      bytesWriteAccounts evm.accountMap evm.executionEnv slot bytes oldLen := by
  unfold bytesWriteState bytesWriteSlots bytesWriteAccounts
  dsimp only
  split
  · rw [setStorage_slotStore, storageStore_accountMap, bytesWriteClean_accountMap]
  · rw [setStorage_slotStore, storageStore_accountMap,
      setStorage_writeSolidityBytesDataWordsFrom_accountMap, bytesWriteClean_accountMap]

theorem sourceState_bytesWrite {s0 ee σ evm} (hs : SourceState s0 ee σ evm)
    (slot : UInt256) (bytes : ByteArray) (oldLen : Nat) :
    SourceState s0 ee (bytesWriteAccounts σ ee slot bytes oldLen) (bytesWriteState evm slot bytes oldLen) := by
  have h := sourceState_setStorage hs
    (bytesWriteSlots (Stele.EVM.storage evm) slot bytes oldLen)
  change SourceState s0 ee (bytesWriteState evm slot bytes oldLen).accountMap _ at h
  obtain ⟨_, rfl, rfl⟩ := hs
  rw [bytesWriteState_accountMap] at h
  exact h

end Benchmarks.EAS.EAS
