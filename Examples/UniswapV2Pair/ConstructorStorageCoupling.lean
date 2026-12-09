import Examples.UniswapV2Pair.ConstructorSource
import Examples.UniswapV2Pair.ConstructorStoreRuntime

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace UniswapV2Pair

set_option maxRecDepth 2000

theorem constructorStoredAccountMap_eq {σ : AccountMap} {evm : EVM.State} {I : ExecutionEnv}
    (he : evm.executionEnv = I) (ha : Eq σ evm.accountMap) :
    Eq (constructorStoredAccountMap σ I
      (constructorDomainHashWord (UInt256.ofNat I.codeOwner.val)))
      (constructorFactoryState (constructorDomainState evm)).accountMap := by
  let σD := sstoreAccountMap I.codeOwner σ ⟨3⟩
    (constructorDomainHashWord (UInt256.ofNat I.codeOwner.val))
  have haD : Eq σD (constructorDomainState evm).accountMap := by
    simpa only [constructorDomainState, setStorage_storage_store_accountMap, setStorage_store_storage_setStorage, setStorage_store_accountMap, setStorage_storage, he] using
      congrArg (fun accounts => sstoreAccountMap I.codeOwner accounts ⟨3⟩
        (constructorDomainHashWord (UInt256.ofNat I.codeOwner.val))) ha
  have heD : (constructorDomainState evm).executionEnv = I := by
    simp only [constructorDomainState, setStorage_executionEnv, he]
  have hslot : solcSlotWordAt ⟨5⟩ σD I =
      (constructorDomainState evm).storage.load ⟨5⟩ := by
    rw [storage_load_eq_solcSlotWord, ← haD, heD]
    rfl
  unfold constructorStoredAccountMap constructorFactoryState
  rw [setStorage_storage_store_accountMap, heD]
  change Eq (sstoreAccountMap I.codeOwner σD ⟨5⟩ _)
    (sstoreAccountMap I.codeOwner (constructorDomainState evm).accountMap ⟨5⟩ _)
  rw [← hslot]
  rw [← haD]

end UniswapV2Pair
