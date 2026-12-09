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
theorem storageLocStore_settledFalse (s : SlotMap) (slot : UInt256) :
    storageLocStore s (auctionBoolLocAt slot 20) (.bool false) =
      some (s.store slot (clearSettledWord (s.load slot))) := by
  unfold storageLocStore storageLocWriteWord auctionBoolLocAt
  simp only [valueToWord, bind, Option.bind]
  congr 2
  apply u256_inj
  change fromBytes'
    ((EVM.Word.toBytesLEWithSizeProof (s.load slot)).1.take 20 ++
      (EVM.Word.toBytesLEWithSizeProof false.toUInt256).1.take 1 ++
      (EVM.Word.toBytesLEWithSizeProof (s.load slot)).1.drop 21) = _
  rw [fromBytes'_append, fromBytes'_append, fromBytes'_take_wordLE,
    fromBytes'_take_wordLE, fromBytes'_drop_wordLE]
  simp only [List.length_append, List.length_take,
    (EVM.Word.toBytesLEWithSizeProof (s.load slot)).2,
    (EVM.Word.toBytesLEWithSizeProof false.toUInt256).2]
  change _ % 2 ^ 160 + 2 ^ 160 * 0 + 2 ^ 168 * (_ / 2 ^ 168) =
    (_ % 2 ^ 160 + 2 ^ 168 * (_ / 2 ^ 168)) % UInt256.size
  rw [Nat.mul_zero, Nat.add_zero]
  apply (Nat.mod_eq_of_lt _).symm
  have hb : (s.load slot).toNat < 2 ^ 256 := (s.load slot).val.isLt
  have hlo := Nat.mod_lt (s.load slot).toNat (by decide : 0 < 2 ^ 160)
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
    (hstore : (storageLocStore evm.storage loc value).map evm.setStorage = some evm') :
    assignStorageRef? auctionConfig { contract := auctionContract, locals := locals } evm
      .storage (aField name) value =
        .ok ({ contract := auctionContract, locals := locals }, evm') := by
  apply assignStorageRef_storage_scalar_value (hbackend := rfl) hbase _ hty hloc hleaf hstore
  simp [aField, evalStorageRef, evalStorageRefSteps, evalStorageRefStep, EvalResult.bind, pure,
    bind]

def clearBidderState (evm : EVM.State) : EVM.State :=
  slotUpdate evm ⟨211⟩ (setAddressOffset0Word (evm.storage.load ⟨211⟩) ⟨0⟩)

def clearSettledState (evm : EVM.State) : EVM.State :=
  slotUpdate evm ⟨211⟩ (clearSettledWord (evm.storage.load ⟨211⟩))

def clearAuctionPackedState (evm : EVM.State) : EVM.State :=
  clearSettledState (clearBidderState evm)

theorem SourceState.clearAuctionPacked {s0 I σ evm} (hs : SourceState s0 I σ evm) :
    SourceState s0 I
      (sstoreAccountMap I.codeOwner σ ⟨211⟩ (clearAuctionPackedWord (solcSlotWord σ I ⟨211⟩)))
      (clearAuctionPackedState evm) := by
  have h2 := (hs.slotReadModifyWrite ⟨211⟩ (fun w ↦ setAddressOffset0Word w ⟨0⟩)).slotReadModifyWrite ⟨211⟩
    clearSettledWord
  refine ⟨h2.world, h2.env, ?_⟩
  refine Eq.trans ?_ h2.accounts
  cases ha : σ.get? I.codeOwner with
  | none => simp only [sstoreAccountMap_absent_same ha]
  | some acc =>
      simp only [sstoreAccountMap_of_get? ha, solcSlotWord_insert_storage,
        sstoreAccountMap_insert_storage, SlotMap.store_store_self, SlotMap.load_store_self,
        clearBidderThenSettled, solcSlotWord_of_get? ha]

end Auction
