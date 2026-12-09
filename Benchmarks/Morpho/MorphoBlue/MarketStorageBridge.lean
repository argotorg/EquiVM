import Benchmarks.Morpho.MorphoBlue.MarketParamsStorage
import Benchmarks.Morpho.MorphoBlue.MarketStorageCommon
import Reasoning.ExternalCall

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
namespace Benchmarks.Morpho.MorphoBlue
set_option maxRecDepth 1000

def storeAddressAccounts (σ : AccountMap) (I : ExecutionEnv) (slot value : UInt256) : AccountMap :=
  sstoreAccountMap I.codeOwner σ slot (setAddressOffset0Word (solcSlotWordAt slot σ I) value)

def storeMarketParamsAccounts (σ : AccountMap) (I : ExecutionEnv) (id : UInt256)
    (p : MarketParamsWords) : AccountMap :=
  let s1 := storeAddressAccounts σ I (marketParamsFieldSlot id 0) p.loanToken
  let s2 := storeAddressAccounts s1 I (marketParamsFieldSlot id 1) p.collateralToken
  let s3 := storeAddressAccounts s2 I (marketParamsFieldSlot id 2) p.oracle
  let s4 := storeAddressAccounts s3 I (marketParamsFieldSlot id 3) p.irm
  sstoreAccountMap I.codeOwner s4 (marketParamsFieldSlot id 4) p.lltv

theorem storeAddressAccounts_of_get? {σ : AccountMap} {I : ExecutionEnv} {acc : Account}
    (hacc : σ.get? I.codeOwner = some acc) (slot value : UInt256) :
    storeAddressAccounts σ I slot value =
      σ.insert I.codeOwner { acc with storage := storeAddressSlot acc.storage slot value } := by
  simp only [storeAddressAccounts, storeAddressSlot, solcSlotWordAt, solcSlotWord_of_get? hacc,
    sstoreAccountMap_of_get? hacc]

theorem storeAddressAccounts_insert_storage (σ : AccountMap) (I : ExecutionEnv) (acc : Account)
    (s : SlotMap) (slot value : UInt256) :
    storeAddressAccounts (σ.insert I.codeOwner { acc with storage := s }) I slot value =
      σ.insert I.codeOwner { acc with storage := storeAddressSlot s slot value } := by
  simp only [storeAddressAccounts, storeAddressSlot, solcSlotWordAt, solcSlotWord_insert_storage,
    sstoreAccountMap_insert_storage]

theorem storeMarketParams_accounts (evm : EVM.State) (id : UInt256) (p : MarketParamsWords) :
    (storeMarketParams evm id p).accountMap =
      storeMarketParamsAccounts evm.accountMap evm.executionEnv id p := by
  cases hacc : evm.accountMap.get? evm.executionEnv.codeOwner with
  | none =>
      simp only [storeMarketParams, setStorage_of_get?_none hacc, storeMarketParamsAccounts,
        storeAddressAccounts, sstoreAccountMap, hacc, Option.option]
  | some acc =>
      rw [storeMarketParams, setStorage_of_get? hacc, storage_of_get? hacc, storeMarketParamsAccounts,
        storeAddressAccounts_of_get? hacc]
      simp only [storeAddressAccounts_insert_storage, sstoreAccountMap_insert_storage,
        storeMarketParamsSlot]
      rfl

theorem storeMarketLastUpdate_accounts (evm : EVM.State) (id value : UInt256) :
    (storeMarketLastUpdate evm id value).accountMap =
      sstoreAccountMap evm.executionEnv.codeOwner evm.accountMap (marketFieldSlot id 4)
        (setUint128LowWord (solcSlotWordAt (marketFieldSlot id 4) evm.accountMap evm.executionEnv) value) :=
  setStorage_slotUpdate_accountMap evm _ (fun w => setUint128LowWord w value)

theorem storeMarketParams_world (evm : EVM.State) (id : UInt256) (p : MarketParamsWords) :
    (storeMarketParams evm id p).σ₀ = evm.σ₀ :=
  setStorage_σ₀ _ _

end Benchmarks.Morpho.MorphoBlue
