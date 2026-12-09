import Reasoning.Solc
import Reasoning.EVMWord
import Benchmarks.Auction.ValueGuard
import Benchmarks.Auction.Returns
import Reasoning.Storage
import Reasoning.ExternalCall

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace Auction

/-- One slot write to the executing account's storage on a state whose storage map is not
    threaded (a state returned by an external call). -/
abbrev slotUpdate (evm : EVM.State) (slot value : UInt256) : EVM.State :=
  evm.setStorage (evm.storage.store slot value)

@[simp] theorem slotUpdate_executionEnv (evm : EVM.State) (slot value : UInt256) :
    (slotUpdate evm slot value).executionEnv = evm.executionEnv :=
  setStorage_executionEnv _ _

theorem scalarRead (evm : EVM.State) (locals : Store) (name : Ident)
    (ty : ABI.ElemType) (loc : StorageLoc)
    (hbase : locals.get? name = none)
    (hty : storageTypeAt? auctionContract.storage { base := name } = some (.elem ty))
    (hloc : auctionConfig.storageBackend.locate? { base := name } = some (.leaf loc)) :
    evalExpr? auctionConfig { contract := auctionContract, locals := locals } evm
      (.storage { base := name }) = .ok (storageLocLoad evm.storage loc) := by
  apply evalExpr_storage_scalar (hbackend := rfl) hbase _ hty hloc
  simp [evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind]

theorem loadUint256 (s : SlotMap) (slot : UInt256) :
    storageLocLoad s (auctionUint256Loc slot) =
      .int (Int.ofNat (s.load slot).toNat) :=
  storageLocLoad_uint256 s slot

theorem auctionFieldRead (evm : EVM.State) (locals : Store) (name : Ident)
    (ty : ABI.ElemType) (loc : StorageLoc)
    (hbase : locals.get? "auction" = none)
    (hty : storageTypeAt? auctionContract.storage
      { base := "auction", steps := [.field name] } = some (.elem ty))
    (hloc : auctionConfig.storageBackend.locate?
      { base := "auction", steps := [.field name] } = some (.leaf loc)) :
    evalExpr? auctionConfig { contract := auctionContract, locals := locals } evm
      (.storage (aField name)) = .ok (storageLocLoad evm.storage loc) := by
  apply evalExpr_storage_scalar (hbackend := rfl) hbase _ hty hloc
  simp [evalStorageRef, evalStorageRefSteps, evalStorageRefStep, aField,
    EvalResult.bind, pure, bind]

theorem loadAddress (s : SlotMap) (slot : UInt256) :
    storageLocLoad s (auctionAddrLoc slot) =
      .address (AccountAddress.ofNat
        (UInt256.land (s.load slot) solcAddrMask).toNat) :=
  storageLocLoad_address_offset0 s slot

theorem loadUint8 (s : SlotMap) (slot : UInt256) :
    storageLocLoad s (auctionUint8LocAt slot 0) =
      .int (Int.ofNat (UInt256.land (s.load slot) ⟨255⟩).toNat) :=
  storageLocLoad_uint_offset0 s slot 1 ⟨8, by decide⟩ (by decide) (by decide)

theorem loadBool (s : SlotMap) (slot : UInt256) :
    storageLocLoad s (auctionBoolLoc slot) =
      wordToElem .bool (UInt256.land (s.load slot) ⟨255⟩) :=
  storageLocLoad_bool_offset0 s slot

theorem loadBoolAt (s : SlotMap) (slot : UInt256) (offset : Fin 32) :
    storageLocLoad s (auctionBoolLocAt slot offset) =
      wordToElem .bool
        (UInt256.land (UInt256.div (s.load slot)
          (UInt256.ofNat (256 ^ offset.val))) ⟨255⟩) := by
  unfold storageLocLoad auctionBoolLocAt
  apply congrArg (wordToElem .bool)
  apply u256_inj
  change fromBytes' (((EVM.Word.toBytesLEWithSizeProof
    (s.load slot)).1).extract offset.val (offset.val + 1)) = _
  rw [List.extract_eq_take_drop]
  simpa only [Nat.add_sub_cancel_left] using
    fromBytes'_drop_take_wordLE_land_div_mask
      (s.load slot) offset.val 1
      (by have := offset.isLt; omega) (by decide)

end Auction
