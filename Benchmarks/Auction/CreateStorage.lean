import Benchmarks.Auction.SettleStorage
import Benchmarks.Auction.InitializeState

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace Auction

def clearSettledWord (old : UInt256) : UInt256 :=
  UInt256.ofNat (old.toNat % 2 ^ 160 + 2 ^ 168 * (old.toNat / 2 ^ 168))

def clearAuctionPackedWord (old : UInt256) : UInt256 :=
  UInt256.land old (UInt256.lnot ⟨2 ^ 168 - 1⟩)

set_option maxRecDepth 2048 in
theorem clearAuctionPackedWord_toNat (old : UInt256) :
    (clearAuctionPackedWord old).toNat = old.toNat / 2 ^ 168 * 2 ^ 168 := by
  rw [clearAuctionPackedWord, u256_land_comm]
  exact u256_land_high_mask_toNat old 168 (by decide)

-- GENERALIZES the offset-zero bool write to the settled flag at byte 20.
set_option maxRecDepth 2048 in
theorem storageLocStore_settledFalse (evm : EVM.State) (slot : UInt256) :
    (storageLocStore (Stele.EVM.storage evm) (auctionBoolLocAt slot 20) (.bool false)).map (Stele.EVM.setStorage evm) =
      some (Stele.EVM.storageStore evm evm.executionEnv.codeOwner slot
        (clearSettledWord (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner slot))) := by
  unfold storageLocStore storageLocWriteWord auctionBoolLocAt
  simp only [valueToWord, bind, Option.bind]
  simp only [Option.map_some, Stele.EVM.setStorage_store, Stele.EVM.storage_load]
  refine congrArg (fun w => some (Stele.EVM.storageStore evm evm.executionEnv.codeOwner slot w)) ?_
  apply u256_inj
  change fromBytes'
    ((EVM.Word.toBytesLEWithSizeProof
        (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner slot)).1.take 20 ++
      (EVM.Word.toBytesLEWithSizeProof false.toUInt256).1.take 1 ++
      (EVM.Word.toBytesLEWithSizeProof
        (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner slot)).1.drop 21) = _
  rw [fromBytes'_append, fromBytes'_append, fromBytes'_take_wordLE,
    fromBytes'_take_wordLE, fromBytes'_drop_wordLE]
  simp only [List.length_append, List.length_take,
    (EVM.Word.toBytesLEWithSizeProof
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner slot)).2,
    (EVM.Word.toBytesLEWithSizeProof false.toUInt256).2]
  change _ % 2 ^ 160 + 2 ^ 160 * 0 + 2 ^ 168 * (_ / 2 ^ 168) =
    (_ % 2 ^ 160 + 2 ^ 168 * (_ / 2 ^ 168)) % UInt256.size
  rw [Nat.mul_zero, Nat.add_zero]
  apply (Nat.mod_eq_of_lt _).symm
  have hb : (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner slot).toNat < 2 ^ 256 :=
    (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner slot).val.isLt
  have hlo := Nat.mod_lt
    (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner slot).toNat (by decide : 0 < 2 ^ 160)
  change _ < 2 ^ 256
  omega

theorem clearBidderThenSettled (old : UInt256) :
    clearSettledWord (setAddressOffset0Word old ⟨0⟩) = clearAuctionPackedWord old := by
  apply u256_inj
  change ((setAddressOffset0Word old ⟨0⟩).toNat % 2 ^ 160 +
    2 ^ 168 * ((setAddressOffset0Word old ⟨0⟩).toNat / 2 ^ 168)) % UInt256.size = _
  rw [setAddressOffset0Word_toNat old ⟨0⟩ (by decide),
    clearAuctionPackedWord_toNat]
  change ((0 + old.toNat / 2 ^ 160 * 2 ^ 160) % 2 ^ 160 +
    2 ^ 168 * ((0 + old.toNat / 2 ^ 160 * 2 ^ 160) / 2 ^ 168)) % (2 ^ 256) = _
  have hb := old.val.isLt
  change old.toNat < 2 ^ 256 at hb
  omega

theorem auctionFieldWrite (evm evm' : EVM.State) (locals : Store) (name : Ident)
    (ty : StorageType) (loc : StorageLoc) (value : Value)
    (hbase : locals.get? "auction" = none)
    (hty : storageTypeAt? auctionContract.storage
      { base := "auction", steps := [.field name] } = some ty)
    (hloc : auctionConfig.storageBackend.locate?
      { base := "auction", steps := [.field name] } = some (.leaf loc))
    (hleaf : (∃ t, ty = .elem t) ∨ (∃ name, ty = .contract name))
    (hstore : (storageLocStore (Stele.EVM.storage evm) loc value).map (Stele.EVM.setStorage evm) = some evm') :
    assignStorageRef? auctionConfig { contract := auctionContract, locals := locals } evm
      .storage (aField name) value =
        .ok ({ contract := auctionContract, locals := locals }, evm') := by
  apply assignStorageRef_storage_scalar_value (hbackend := rfl) hbase _ hty hloc hleaf hstore
  simp [aField, evalStorageRef, evalStorageRefSteps, evalStorageRefStep, EvalResult.bind, pure,
    bind]

def clearBidderState (evm : EVM.State) : EVM.State :=
  Stele.EVM.storageStore evm evm.executionEnv.codeOwner ⟨211⟩
    (setAddressOffset0Word (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨211⟩) ⟨0⟩)

def clearSettledState (evm : EVM.State) : EVM.State :=
  Stele.EVM.storageStore evm evm.executionEnv.codeOwner ⟨211⟩
    (clearSettledWord (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨211⟩))

def clearAuctionPackedState (evm : EVM.State) : EVM.State :=
  clearSettledState (clearBidderState evm)

theorem clearAuctionPackedState_accounts (evm : EVM.State) :
    sstoreAccountMap evm.executionEnv.codeOwner evm.accountMap ⟨211⟩
      (clearAuctionPackedWord (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨211⟩)) =
      (clearAuctionPackedState evm).accountMap := by
  unfold clearAuctionPackedState clearSettledState clearBidderState
  rw [storageStore_executionEnv]
  cases ha : evm.accountMap.get? evm.executionEnv.codeOwner with
  | none =>
    rw [storageStore_absent evm _ ha, storageStore_absent evm _ ha,
      sstoreAccountMap_absent_same ha]
  | some acc =>
    rw [storageLoad_storageStore_same_present evm _ ha, clearBidderThenSettled,
      storageStore_accountMap, storageStore_accountMap]
    exact sstoreAccountMap_self_update _ _ _ _ _

theorem SourceState.clearAuctionPacked {s0 I σ evm} (hs : SourceState s0 I σ evm) :
    SourceState s0 I
      (sstoreAccountMap I.codeOwner σ ⟨211⟩ (clearAuctionPackedWord (solcSlotWord σ I ⟨211⟩)))
      (clearAuctionPackedState evm) := by
  have hs1 := hs.storageWrite ⟨211⟩
    (setAddressOffset0Word (Stele.EVM.storageLoad evm I.codeOwner ⟨211⟩) ⟨0⟩)
  have hs2 := hs1.storageWrite ⟨211⟩
    (clearSettledWord (Stele.EVM.storageLoad (clearBidderState evm) I.codeOwner ⟨211⟩))
  refine ⟨?_, ?_, ?_⟩
  · simpa only [clearAuctionPackedState, clearSettledState, clearBidderState,
      storageStore_executionEnv, hs.env] using hs2.world
  · simp only [clearAuctionPackedState, clearSettledState, clearBidderState,
      storageStore_executionEnv, hs.env]
  · have he := clearAuctionPackedState_accounts evm
    rw [hs.accounts, ← hs.env]
    simpa [solcSlotWord, Stele.EVM.storageLoad, State.lookupAccount, Account.lookupStorage] using he

end Auction
