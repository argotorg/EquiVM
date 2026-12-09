import Benchmarks.CompoundIII.Comet.ScalarWrites
import Benchmarks.CompoundIII.Comet.InitializeWords
import Benchmarks.CompoundIII.Comet.PackedStateWrites

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace Benchmarks.CompoundIII.Comet

def initializeSourceState (evm : EVM.State) : EVM.State :=
  storeTotalsIndex (storeTotalsIndex
    (storeLastAccrual evm (timestampWord evm.executionEnv)) false ⟨1000000000000000⟩)
    true ⟨1000000000000000⟩

def initializeTimeAccounts (σ : AccountMap) (I : ExecutionEnv) : AccountMap :=
  sstoreAccountMap I.codeOwner σ ⟨1⟩
    (initializeTimeWord (solcSlotWordAt ⟨1⟩ σ I) (timestampWord I))

def initializeAccounts (σ : AccountMap) (I : ExecutionEnv) : AccountMap :=
  let τ := initializeTimeAccounts σ I
  sstoreAccountMap I.codeOwner τ ⟨0⟩ (initializeIndicesWord (solcSlotWordAt ⟨0⟩ τ I))

-- LIBRARY CANDIDATE: combine successive writes to the two low uint64 fields.
theorem storeInitialIndices_accountMap (evm : EVM.State) :
    (storeTotalsIndex (storeTotalsIndex evm false ⟨1000000000000000⟩)
      true ⟨1000000000000000⟩).accountMap =
    sstoreAccountMap evm.executionEnv.codeOwner evm.accountMap ⟨0⟩
      (initializeIndicesWord (evm.storage.load ⟨0⟩)) := by
  have h := storageModify_compose evm ⟨0⟩
    (fun w ↦ packedWriteWord w ⟨1000000000000000⟩ (totalsIndexOffset false).val 8)
    (fun w ↦ packedWriteWord w ⟨1000000000000000⟩ (totalsIndexOffset true).val 8)
  unfold storeTotalsIndex
  dsimp only at h ⊢
  rw [h, setStorage_storage_store_accountMap]
  exact congrArg _ (initializeIndicesWord_packed _)

theorem initializeSourceState_accountMap {σ σ₀ A I} {g : Sat256} :
    (initializeSourceState (initState σ σ₀ g A I)).accountMap = initializeAccounts σ I := by
  unfold initializeSourceState
  rw [storeInitialIndices_accountMap, storage_load_eq_solcSlotWord]
  unfold storeLastAccrual
  rw [setStorage_storage_store_accountMap]
  simp only [setStorage_executionEnv, storage_initState_load, initializeTimeWord_packed]
  rfl

end Benchmarks.CompoundIII.Comet
