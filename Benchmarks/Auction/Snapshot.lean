import Benchmarks.Auction.Storage
import Benchmarks.Auction.ABI

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace Auction

/-- The auction's five storage words, with bidder and settled sharing the last word. -/
structure Snapshot where
  nounId : UInt256
  amount : UInt256
  startTime : UInt256
  endTime : UInt256
  packed : UInt256

def snapshotOf (σ : AccountMap) (I : ExecutionEnv) : Snapshot :=
  ⟨solcSlotWord σ I ⟨207⟩, solcSlotWord σ I ⟨208⟩, solcSlotWord σ I ⟨209⟩,
    solcSlotWord σ I ⟨210⟩, solcSlotWord σ I ⟨211⟩⟩

/-- The snapshot of a storage map. -/
def snapshotOfSlots (s : SlotMap) : Snapshot :=
  ⟨s.load ⟨207⟩, s.load ⟨208⟩, s.load ⟨209⟩,
    s.load ⟨210⟩, s.load ⟨211⟩⟩

def snapshotOfState (evm : EVM.State) : Snapshot :=
  snapshotOfSlots evm.storage

theorem snapshotOfState_initState (σ σ₀ : AccountMap) (g : Sat256) (A : Substate)
    (I : ExecutionEnv) :
    snapshotOfState (initState σ σ₀ g A I) = snapshotOf σ I := by
  simp [snapshotOfState, snapshotOfSlots, snapshotOf, storage_initState_load]

def Snapshot.bidderWord (s : Snapshot) : UInt256 := UInt256.land s.packed solcAddrMask
def Snapshot.settledSourceWord (s : Snapshot) : UInt256 := UInt256.div s.packed ⟨2 ^ 160⟩
def Snapshot.settledByte (s : Snapshot) : UInt256 := UInt256.land s.settledSourceWord ⟨255⟩
def Snapshot.settledWord (s : Snapshot) : UInt256 :=
  UInt256.isZero (UInt256.isZero s.settledByte)

def Snapshot.values (s : Snapshot) : List Value :=
  [.int (Int.ofNat s.nounId.toNat), .int (Int.ofNat s.amount.toNat),
    .int (Int.ofNat s.startTime.toNat), .int (Int.ofNat s.endTime.toNat),
    .address (AccountAddress.ofNat s.bidderWord.toNat), wordToElem .bool s.settledByte]

def Snapshot.words (s : Snapshot) : List UInt256 :=
  [s.nounId, s.amount, s.startTime, s.endTime, s.bidderWord, s.settledWord]

theorem snapshotReturnEncoding (s : Snapshot) :
    encodeReturnValues? auctionGetter.returnType s.values = some (wordBytes s.words) := by
  have hu (w : UInt256) :
      encodeABIValue? uint256 (.int (Int.ofNat w.toNat)) = some (EVM.Word.toBytesBE w) :=
    scalarValueEncoding (by native_decide) rfl (uint256ReturnEncoding w)
  have ha : encodeABIValue? addr (.address (AccountAddress.ofNat s.bidderWord.toNat)) =
      some (EVM.Word.toBytesBE s.bidderWord) :=
    scalarValueEncoding (by native_decide) rfl
      (solcAddressReturnEncoding (addrTy := addr) rfl s.packed)
  have hb : encodeABIValue? boolTy (wordToElem .bool s.settledByte) =
      some (EVM.Word.toBytesBE s.settledWord) :=
    scalarValueEncoding (by native_decide) rfl (boolWordReturnEncoding s.settledSourceWord)
  have hhead : abiTupleHeadSize? [uint256, uint256, uint256, uint256, addr, boolTy] =
      some 192 := by native_decide
  rw [wordBytes_eq_list]
  simp only [encodeReturnValues?, encodeABIValues?, hhead, Snapshot.values, Snapshot.words,
    show auctionGetter.returnType = [uint256, uint256, uint256, uint256, addr, boolTy] from rfl,
    encodeABIValuesFrom?, hu, ha, hb, show isDynamicABIType uint256 = false from rfl,
    show isDynamicABIType addr = false from rfl, show isDynamicABIType boolTy = false from rfl,
    bind, Option.bind, if_false, Bool.false_eq_true, List.nil_append, List.append_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_assoc]
  apply congrArg some
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp

end Auction
