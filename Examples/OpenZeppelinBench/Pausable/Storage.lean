import Examples.OpenZeppelinBench.Pausable.Bytecode
import Reasoning.Storage

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace OpenZeppelinBench.Pausable

/-!
# Pausable storage helpers

The benchmark has one packed `bool` in slot `0`, byte offset `0`.  Most low-byte storage facts are
reused from `Reasoning.Storage` / packed scalar storage.
-/

def pausedRawWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  solcSlotWord σ I ⟨0⟩

def pausedWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.land (pausedRawWord σ I) ⟨255⟩

/-- The packed `_paused` byte of the executing account's current storage. -/
abbrev pausedStoredWord (evm : EVM.State) : UInt256 :=
  UInt256.land (evm.storage.load ⟨0⟩) ⟨255⟩

def pausedSetTrueWord (w : UInt256) : UInt256 :=
  UInt256.lor (UInt256.land w (UInt256.lnot ⟨255⟩)) ⟨1⟩

def pausedSetFalseWord (w : UInt256) : UInt256 :=
  UInt256.land w (UInt256.lnot ⟨255⟩)

def pausePostMap (σ : AccountMap) (I : ExecutionEnv) : AccountMap :=
  sstoreAccountMap I.codeOwner σ ⟨0⟩ (pausedSetTrueWord (pausedRawWord σ I))

def unpausePostMap (σ : AccountMap) (I : ExecutionEnv) : AccountMap :=
  sstoreAccountMap I.codeOwner σ ⟨0⟩ (pausedSetFalseWord (pausedRawWord σ I))

/-- `pause()` on the executing account's slot map. -/
def pauseSlots (s : SlotMap) : SlotMap :=
  s.store ⟨0⟩ (pausedSetTrueWord (s.load ⟨0⟩))

/-- `unpause()` on the executing account's slot map. -/
def unpauseSlots (s : SlotMap) : SlotMap :=
  s.store ⟨0⟩ (pausedSetFalseWord (s.load ⟨0⟩))

theorem pausedStoredWord_initState (σ σ₀ : AccountMap) (g : Sat256) (A : Substate)
    (I : ExecutionEnv) :
    pausedStoredWord (initState σ σ₀ g A I) = pausedWord σ I := by
  unfold pausedStoredWord pausedWord pausedRawWord
  rw [storage_initState_load]

theorem pausePostMap_eq (σ σ₀ : AccountMap) (g : Sat256) (A : Substate) (I : ExecutionEnv) :
    ((initState σ σ₀ g A I).setStorage
        (pauseSlots (initState σ σ₀ g A I).storage)).accountMap =
      pausePostMap σ I := by
  unfold pauseSlots
  rw [setStorage_storage_store_accountMap, storage_initState_load]
  rfl

theorem unpausePostMap_eq (σ σ₀ : AccountMap) (g : Sat256) (A : Substate) (I : ExecutionEnv) :
    ((initState σ σ₀ g A I).setStorage
        (unpauseSlots (initState σ σ₀ g A I).storage)).accountMap =
      unpausePostMap σ I := by
  unfold unpauseSlots
  rw [setStorage_storage_store_accountMap, storage_initState_load]
  rfl

end OpenZeppelinBench.Pausable
