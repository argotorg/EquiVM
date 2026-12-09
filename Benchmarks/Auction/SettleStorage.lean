import Reasoning.PackedStorage
import Reasoning.ExternalCall
import Benchmarks.Auction.InitializerStorage
import Benchmarks.Auction.CallState
import Benchmarks.Auction.SettleSource

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace Auction


def settledState (evm : EVM.State) : EVM.State :=
  evm.setStorage (evm.storage.store ⟨211⟩
    (setBoolTrueOffset20Word (evm.storage.load ⟨211⟩)))

def settledAccounts (σ : AccountMap) (I : ExecutionEnv) : AccountMap :=
  sstoreAccountMap I.codeOwner σ ⟨211⟩ (setBoolTrueOffset20Word (solcSlotWord σ I ⟨211⟩))

theorem settleStoreSource {evm locals} (ha : locals.get? "auction" = none)
    (hperm : evm.executionEnv.perm = true) :
    ExecStmt auctionConfig { contract := auctionContract, locals := locals } evm
      (.assign .storage (aField "settled") (.boolLit true))
      (.ok { contract := auctionContract, locals := locals } (settledState evm)) := by
  apply ExecStmt.assign (hperm := Or.inr hperm) (value := .bool true) (by simp only [evalExpr?, pure])
  apply assignStorageRef_storage_scalar_value (hbackend := rfl)
    (er := { base := "auction", steps := [.field "settled"] })
    (ty := .elem .bool) (loc := auctionBoolLocAt ⟨211⟩ 20) (hleaf := by first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩) ha
  · simp [aField, evalStorageRef, evalStorageRefSteps, evalStorageRefStep,
      pure, bind, EvalResult.bind]
  · change storageTypeAt? auctionContract.storage
      { base := "auction", steps := [.field "settled"] } = some (.elem .bool)
    native_decide
  · rfl
  · exact storageLocStore_plain (storageLocStore_bool_true_offset20 evm.storage ⟨211⟩)


theorem SourceState.settled {s0 I σ evm} (hs : SourceState s0 I σ evm) :
    SourceState s0 I (settledAccounts σ I) (settledState evm) := by
  exact hs.slotReadModifyWrite ⟨211⟩ setBoolTrueOffset20Word

end Auction
