import Reasoning.WordArithmetic
import Examples.SimpleAuction.Storage
import Reasoning.SteleBody
import Reasoning.ExternalCall

variable {fork : Ethereum.Fork} {logs : Ethereum.LogSeries}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace SimpleAuction

/-! ## `auctionEnd()` local bridge facts -/

def auctionEndTimestampWord (I : ExecutionEnv) : UInt256 :=
  UInt256.ofNat I.header.timestamp

def auctionEndAuctionEndWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨1⟩ ⟨0⟩)

def auctionEndBeneficiaryRawWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨0⟩ ⟨0⟩)

def auctionEndBeneficiaryWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.land (auctionEndBeneficiaryRawWord σ I) solcAddrMask

def auctionEndHighestBidderRawWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨2⟩ ⟨0⟩)

def auctionEndWinnerWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.land (auctionEndHighestBidderRawWord σ I) solcAddrMask

def auctionEndHighestBidWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨3⟩ ⟨0⟩)

def auctionEndEndedRawWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨5⟩ ⟨0⟩)

def auctionEndEndedWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.land (auctionEndEndedRawWord σ I) ⟨255⟩

def auctionEndSetEndedWord (old : UInt256) : UInt256 :=
  UInt256.lor (UInt256.land old (UInt256.lnot ⟨255⟩)) ⟨1⟩

def auctionEndAfterEndedMap (σ : AccountMap) (I : ExecutionEnv) : AccountMap :=
  sstoreAccountMap I.codeOwner σ ⟨5⟩ (auctionEndSetEndedWord (auctionEndEndedRawWord σ I))

def auctionEndEventMemWinner (σ : AccountMap) (I : ExecutionEnv) : ByteArray :=
  (UInt256.toByteArray (auctionEndWinnerWord σ I)).write 0 solcFreePtrMem 128 32

def auctionEndEventMem (σ : AccountMap) (I : ExecutionEnv) : ByteArray :=
  (UInt256.toByteArray (auctionEndHighestBidWord σ I)).write 0
    (auctionEndEventMemWinner σ I) 160 32

theorem auctionEndEventMemWinner_size (σ : AccountMap) (I : ExecutionEnv) :
    (auctionEndEventMemWinner σ I).size = 160 := by
  simpa [auctionEndEventMemWinner, solcReturnMem] using
    solcReturnMem_size (auctionEndWinnerWord σ I)

theorem auctionEndEventMem_size (σ : AccountMap) (I : ExecutionEnv) :
    (auctionEndEventMem σ I).size = 192 := by
  unfold auctionEndEventMem
  rw [toByteArray_write_eq _ _ 160 (by rw [auctionEndEventMemWinner_size])
      (by rw [auctionEndEventMemWinner_size]; exact lt_usize _ (by norm_num)),
    ByteArray.size_append, ByteArray.size_append, auctionEndEventMemWinner_size,
    zeroes_ofNat_size _ (by norm_num), toByteArray_size]

theorem auctionEndEventMem_read64 (σ : AccountMap) (I : ExecutionEnv) :
    (auctionEndEventMem σ I).readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩ := by
  unfold auctionEndEventMem
  rw [write32_read_below _ _ 160 64 (by rw [toByteArray_size])
    (by rw [auctionEndEventMemWinner_size]) (by omega)]
  simpa [auctionEndEventMemWinner, solcReturnMem] using
    solcReturnMem_read64 (auctionEndWinnerWord σ I)

theorem auctionEndEventMem_read128 (σ : AccountMap) (I : ExecutionEnv) :
    (auctionEndEventMem σ I).readWithPadding 128 32 =
      UInt256.toByteArray (auctionEndWinnerWord σ I) :=
  (writeWord_sparse_read_preserved _ 160 128 (auctionEndHighestBidWord σ I)
    (Or.inl ⟨by omega, by rw [auctionEndEventMemWinner_size]⟩)).trans
    (writeWord_sparse_read_back _ 128 (auctionEndWinnerWord σ I))

theorem auctionEndEventMem_read160 (σ : AccountMap) (I : ExecutionEnv) :
    (auctionEndEventMem σ I).readWithPadding 160 32 =
      UInt256.toByteArray (auctionEndHighestBidWord σ I) :=
  writeWord_sparse_read_back _ 160 (auctionEndHighestBidWord σ I)

/-- The `AuctionEnded(highestBidder, highestBid)` log of `auctionEnd`, read from `σ`. -/
def auctionEndLog (σ : AccountMap) (I : ExecutionEnv) : LogEntry :=
  auctionEndedLog I.codeOwner (auctionEndWinnerWord σ I) (auctionEndHighestBidWord σ I)

theorem auctionEndLog_eq_logEntry (σ : AccountMap) (I : ExecutionEnv) :
    auctionEndLog σ I =
      logEntry I #[auctionEndedTopic] (auctionEndEventMem σ I) ⟨128⟩ ⟨64⟩ :=
  auctionEndedLog_eq_logEntry I (auctionEndEventMem_read128 σ I) (auctionEndEventMem_read160 σ I)

theorem auctionEndEventMem_mload64 (σ : AccountMap) (I : ExecutionEnv) :
    (if (⟨64⟩ : UInt256).toNat ≥ (auctionEndEventMem σ I).size then ⟨0⟩
     else UInt256.ofNat
       (fromByteArrayBigEndian ((auctionEndEventMem σ I).readWithPadding
         (⟨64⟩ : UInt256).toNat 32))) = ⟨128⟩ :=
  mloadFreePtrValue (by rw [auctionEndEventMem_size]; decide)
    (auctionEndEventMem_read64 σ I)

theorem simpleAuctionAuctionEndSelector_size {I : ExecutionEnv}
    (hsel : ((⟨#[0x2a, 0x24, 0xf4, 0x6c]⟩ : ByteArray) == I.calldata.extract 0 4) =
      true) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (⟨#[0x2a, 0x24, 0xf4, 0x6c]⟩ : ByteArray).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem simpleAuctionDispatch_auctionEnd {cd : ByteArray}
    (hsel : ((⟨#[0x2a, 0x24, 0xf4, 0x6c]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg simpleAuctionContract cd = some auctionEndTransition := by
  have hcd : cd.extract 0 4 = (⟨#[0x2a, 0x24, 0xf4, 0x6c]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  refine dispatchMsg_eq_some_of_split
    (pre := [bidTransition, withdrawTransition])
    (post := [beneficiaryGetter, auctionEndTimeGetter, highestBidderGetter, highestBidGetter])
    rfl rfl ?_ (by rw [selectorOf, simpleAuctionAuctionEndSelectorBytes]; exact hsel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · rw [selectorOf, simpleAuctionBidSelectorBytes, hcd]; decide
  · rw [selectorOf, simpleAuctionWithdrawSelectorBytes, hcd]; decide

theorem simpleAuctionDecode_auctionEnd {I : ExecutionEnv} (hsz : 4 ≤ I.calldata.size) :
    decodeCalldata (auctionEndTransition.params.map Param.name)
      (transitionSignature auctionEndTransition).paramTypes I.calldata = some ∅ := by
  show decodeCalldata [] [] I.calldata = some ∅
  exact decodeCalldata_empty_ok hsz

theorem simpleAuctionAuctionEndBodyReverts_nonpayable {evm : EVM.State} {locals : Store}
    (h : evm.executionEnv.weiValue ≠ ⟨0⟩) :
    ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm locals
      auctionEndTransition.body .reverted := by
  exact bodyReverts_nonPayable h

theorem simpleAuctionX_auctionEnd_nonpayable {σ σ₀ A I} {g : Sat256}
    (hwv : I.weiValue ≠ ⟨0⟩)
    (hreach : ∃ k C, RD fork simpleAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨124⟩ [simpleAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork simpleAuctionBytecode g (initState σ σ₀ g A I) := by
  obtain ⟨_, _, rd124⟩ := hreach
  have rd132 := evm_run rd124 with [
    jumpdest, callvalue, dup1, iszero, push2 ⟨135⟩,
    jumpiNT (isZero_eq_zero_of_ne hwv)]
  exact rd132.revertStub (by decide) (by decide) (by decide)
    (by simp only [List.length_cons, List.length_nil]; omega)

theorem simpleAuctionX_auctionEndToBody {σ σ₀ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork simpleAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨124⟩ [simpleAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork simpleAuctionBytecode I g (initState σ σ₀ g A I) ⟨555⟩
      [⟨122⟩, simpleAuctionSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      σ k C := by
  obtain ⟨_, _, rd124⟩ := hreach
  exact ⟨_, _, evm_run rd124 with [
    jumpdest, callvalue, dup1, iszero, push2 ⟨135⟩,
    jumpiT (by rw [hwv]; decide) (by jump_dest),
    jumpdest, pop, push2 ⟨122⟩, push2 ⟨555⟩, jump (by jump_dest)]⟩

theorem simpleAuctionX_auctionEnd_timeRevert {σ σ₀ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork simpleAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨124⟩ [simpleAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (htime : (auctionEndTimestampWord I).toNat < (auctionEndAuctionEndWord σ I).toNat) :
    RDrev fork simpleAuctionBytecode g (initState σ σ₀ g A I) := by
  obtain ⟨_, _, rd555⟩ := simpleAuctionX_auctionEndToBody
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g) hwv hreach
  have rd558 := evm_run rd555 with [jumpdest, push1 ⟨1⟩]
  obtain ⟨_, _, rd559₀⟩ := rd558.sload (by decide) (by evm_ov)
  obtain ⟨_, _, rd559⟩ : ∃ k C, RD fork simpleAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨559⟩
      [auctionEndAuctionEndWord σ I, ⟨122⟩, simpleAuctionSelWord I] solcFreePtrMem
      (UInt256.ofNat 3) ByteArray.empty σ k C := by
    exact ⟨_, _, by simpa [auctionEndAuctionEndWord, initState] using rd559₀⟩
  have hlt : UInt256.lt (auctionEndTimestampWord I) (auctionEndAuctionEndWord σ I) = ⟨1⟩ :=
    ult_one htime
  have rd560 := RD.timestamp rd559 (by decide) (by evm_ov)
  have rd562₀ := evm_run rd560 with [lt, iszero]
  have rd562 := rd562₀
  rw [show UInt256.lt (UInt256.ofNat I.header.timestamp) (auctionEndAuctionEndWord σ I) =
      ⟨1⟩ from by simpa [auctionEndTimestampWord] using hlt,
    show UInt256.isZero (⟨1⟩ : UInt256) = ⟨0⟩ from by decide] at rd562
  have rd566 := evm_run rd562 with [push2 ⟨590⟩, jumpiNT (by decide)]
  let errSel : UInt256 := UInt256.shiftLeft (⟨0x044cee29⟩ : UInt256) ⟨228⟩
  have rd579 := evm_run rd566 with [
    push1 ⟨64⟩,
    raw mload 0 ⟨128⟩ (UInt256.ofNat 3) (by decide)
      mem_cost solcFreePtrMem_mload64 (by decide) (by evm_ov),
    push4 ⟨0x044cee29⟩, push1 ⟨228⟩, shl, dup2,
    raw mstore 6 (solcReturnMem errSel) (UInt256.ofNat 5) (by decide)
      mem_cost
      (by rw [show (⟨128⟩ : UInt256).toNat = 128 from by decide]; rfl)
      (by decide) (by evm_ov)]
  have rd589 := evm_run rd579 with [
    push1 ⟨4⟩, add, push1 ⟨64⟩,
    raw mload 0 ⟨128⟩ (UInt256.ofNat 5) (by decide)
      mem_cost (solcReturnMem_mload64 errSel) (by decide) (by evm_ov),
    dup1, swap2, sub, swap1]
  exact rd589.rev 0 (by decide) mem_cost (by evm_ov)

theorem simpleAuctionX_auctionEnd_afterTime {σ σ₀ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork simpleAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨124⟩ [simpleAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (htime : (auctionEndAuctionEndWord σ I).toNat ≤ (auctionEndTimestampWord I).toNat) :
    ∃ k C, RD fork simpleAuctionBytecode I g (initState σ σ₀ g A I) ⟨590⟩
      [⟨122⟩, simpleAuctionSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      σ k C := by
  obtain ⟨_, _, rd555⟩ := simpleAuctionX_auctionEndToBody
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g) hwv hreach
  have rd558 := evm_run rd555 with [jumpdest, push1 ⟨1⟩]
  obtain ⟨_, _, rd559₀⟩ := rd558.sload (by decide) (by evm_ov)
  obtain ⟨_, _, rd559⟩ : ∃ k C, RD fork simpleAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨559⟩
      [auctionEndAuctionEndWord σ I, ⟨122⟩, simpleAuctionSelWord I] solcFreePtrMem
      (UInt256.ofNat 3) ByteArray.empty σ k C := by
    exact ⟨_, _, by simpa [auctionEndAuctionEndWord, initState] using rd559₀⟩
  have hlt : UInt256.lt (auctionEndTimestampWord I) (auctionEndAuctionEndWord σ I) = ⟨0⟩ :=
    ult_zero htime
  have rd560 := RD.timestamp rd559 (by decide) (by evm_ov)
  have rd562₀ := evm_run rd560 with [lt, iszero]
  have rd562 := rd562₀
  rw [show UInt256.lt (UInt256.ofNat I.header.timestamp) (auctionEndAuctionEndWord σ I) =
      ⟨0⟩ from by simpa [auctionEndTimestampWord] using hlt,
    show UInt256.isZero (⟨0⟩ : UInt256) = ⟨1⟩ from by decide] at rd562
  exact ⟨_, _, evm_run rd562 with [push2 ⟨590⟩, jumpiT one_ne_zero_uint (by jump_dest)]⟩

theorem simpleAuctionX_auctionEnd_endedRevert {σ σ₀ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork simpleAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨124⟩ [simpleAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (htime : (auctionEndAuctionEndWord σ I).toNat ≤ (auctionEndTimestampWord I).toNat)
    (hended : auctionEndEndedWord σ I ≠ ⟨0⟩) :
    RDrev fork simpleAuctionBytecode g (initState σ σ₀ g A I) := by
  obtain ⟨_, _, rd590⟩ := simpleAuctionX_auctionEnd_afterTime
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g) hwv hreach htime
  have rd593 := evm_run rd590 with [jumpdest, push1 ⟨5⟩]
  obtain ⟨_, _, rd594₀⟩ := rd593.sload (by decide) (by evm_ov)
  obtain ⟨_, _, rd594⟩ : ∃ k C, RD fork simpleAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨594⟩
      [auctionEndEndedRawWord σ I, ⟨122⟩, simpleAuctionSelWord I] solcFreePtrMem
      (UInt256.ofNat 3) ByteArray.empty σ k C := by
    exact ⟨_, _, by simpa [auctionEndEndedRawWord, initState] using rd594₀⟩
  have rd598₀ := evm_run rd594 with [push1 ⟨255⟩, and, iszero]
  have rd598 := rd598₀
  have hmask : UInt256.land ⟨255⟩ (auctionEndEndedRawWord σ I) =
      auctionEndEndedWord σ I := by
    rw [u256_land_comm ⟨255⟩ (auctionEndEndedRawWord σ I)]
    rfl
  rw [hmask, isZero_eq_zero_of_ne hended] at rd598
  have rd602 := evm_run rd598 with [push2 ⟨626⟩, jumpiNT (by decide)]
  let errSel : UInt256 := UInt256.shiftLeft (⟨0x0c39fb9f⟩ : UInt256) ⟨227⟩
  have rd615 := evm_run rd602 with [
    push1 ⟨64⟩,
    raw mload 0 ⟨128⟩ (UInt256.ofNat 3) (by decide)
      mem_cost solcFreePtrMem_mload64 (by decide) (by evm_ov),
    push4 ⟨0x0c39fb9f⟩, push1 ⟨227⟩, shl, dup2,
    raw mstore 6 (solcReturnMem errSel) (UInt256.ofNat 5) (by decide)
      mem_cost
      (by rw [show (⟨128⟩ : UInt256).toNat = 128 from by decide]; rfl)
      (by decide) (by evm_ov)]
  have rd625 := evm_run rd615 with [
    push1 ⟨4⟩, add, push1 ⟨64⟩,
    raw mload 0 ⟨128⟩ (UInt256.ofNat 5) (by decide)
      mem_cost (solcReturnMem_mload64 errSel) (by decide) (by evm_ov),
    dup1, swap2, sub, swap1]
  exact rd625.rev 0 (by decide) mem_cost (by evm_ov)

theorem simpleAuctionX_auctionEnd_afterNotEnded {σ σ₀ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork simpleAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨124⟩ [simpleAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (htime : (auctionEndAuctionEndWord σ I).toNat ≤ (auctionEndTimestampWord I).toNat)
    (hended : auctionEndEndedWord σ I = ⟨0⟩) :
    ∃ k C, RD fork simpleAuctionBytecode I g (initState σ σ₀ g A I) ⟨626⟩
      [⟨122⟩, simpleAuctionSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      σ k C := by
  obtain ⟨_, _, rd590⟩ := simpleAuctionX_auctionEnd_afterTime
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g) hwv hreach htime
  have rd593 := evm_run rd590 with [jumpdest, push1 ⟨5⟩]
  obtain ⟨_, _, rd594₀⟩ := rd593.sload (by decide) (by evm_ov)
  obtain ⟨_, _, rd594⟩ : ∃ k C, RD fork simpleAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨594⟩
      [auctionEndEndedRawWord σ I, ⟨122⟩, simpleAuctionSelWord I] solcFreePtrMem
      (UInt256.ofNat 3) ByteArray.empty σ k C := by
    exact ⟨_, _, by simpa [auctionEndEndedRawWord, initState] using rd594₀⟩
  have rd598₀ := evm_run rd594 with [push1 ⟨255⟩, and, iszero]
  have rd598 := rd598₀
  have hmask : UInt256.land ⟨255⟩ (auctionEndEndedRawWord σ I) =
      auctionEndEndedWord σ I := by
    rw [u256_land_comm ⟨255⟩ (auctionEndEndedRawWord σ I)]
    rfl
  rw [hmask, hended, show UInt256.isZero (⟨0⟩ : UInt256) = ⟨1⟩ from by decide] at rd598
  exact ⟨_, _, evm_run rd598 with [push2 ⟨626⟩, jumpiT one_ne_zero_uint (by jump_dest)]⟩

theorem simpleAuctionX_auctionEnd_afterStoreAndLog {σ σ₀ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork simpleAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨124⟩ [simpleAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (htime : (auctionEndAuctionEndWord σ I).toNat ≤ (auctionEndTimestampWord I).toNat)
    (hended : auctionEndEndedWord σ I = ⟨0⟩) :
    (I.perm = true ∧ ∃ k C, RD fork simpleAuctionBytecode I g (initState σ σ₀ g A I) ⟨714⟩
      [⟨122⟩, simpleAuctionSelWord I]
      (auctionEndEventMem (auctionEndAfterEndedMap σ I) I) (UInt256.ofNat 6)
      ByteArray.empty (auctionEndAfterEndedMap σ I) k C
      ((initState σ σ₀ g A I).substate.logSeries.push
        (auctionEndLog (auctionEndAfterEndedMap σ I) I)))
    ∨ (I.perm = false ∧ RDstatic fork simpleAuctionBytecode g (initState σ σ₀ g A I)) := by
  rw [auctionEndLog_eq_logEntry]
  obtain ⟨_, _, rd626⟩ := simpleAuctionX_auctionEnd_afterNotEnded
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g) hwv hreach htime hended
  have rd630 := evm_run rd626 with [jumpdest, push1 ⟨5⟩, dup1]
  obtain ⟨_, _, rd631₀⟩ := rd630.sload (by decide) (by evm_ov)
  obtain ⟨_, _, rd631⟩ : ∃ k C, RD fork simpleAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨631⟩
      [auctionEndEndedRawWord σ I, ⟨5⟩, ⟨122⟩, simpleAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
    exact ⟨_, _, by simpa [auctionEndEndedRawWord, initState] using rd631₀⟩
  have rd635₀ := evm_run rd631 with [push1 ⟨255⟩, not, and, push1 ⟨1⟩]
  have rd635 := rd635₀
  have hland : UInt256.land (UInt256.lnot ⟨255⟩) (auctionEndEndedRawWord σ I) =
      UInt256.land (auctionEndEndedRawWord σ I) (UInt256.lnot ⟨255⟩) := by
    exact u256_land_comm (UInt256.lnot ⟨255⟩) (auctionEndEndedRawWord σ I)
  rw [hland] at rd635
  have rd638₀ := RD.or rd635 (by decide) (by evm_ov)
  have rd638 := rd638₀
  have hlor : UInt256.lor ⟨1⟩
        (UInt256.land (auctionEndEndedRawWord σ I) (UInt256.lnot ⟨255⟩)) =
      auctionEndSetEndedWord (auctionEndEndedRawWord σ I) := by
    unfold auctionEndSetEndedWord
    exact u256_lor_comm ⟨1⟩
      (UInt256.land (auctionEndEndedRawWord σ I) (UInt256.lnot ⟨255⟩))
  rw [hlor] at rd638
  have rd639 := evm_run rd638 with [swap1]
  by_cases hp : I.perm = true
  swap
  · have hpf : I.perm = false := by simpa using hp
    exact Or.inr ⟨hpf, rd639.sstoreStatic hpf (by decide) (by evm_ov)⟩
  refine Or.inl ⟨hp, ?_⟩
  obtain ⟨_, _, rd640₀⟩ := rd639.sstore hp (by decide) (by evm_ov)
  obtain ⟨_, _, rd640⟩ : ∃ k C, RD fork simpleAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨640⟩
      [⟨122⟩, simpleAuctionSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      (auctionEndAfterEndedMap σ I) k C := by
    exact ⟨_, _, by simpa [auctionEndAfterEndedMap] using rd640₀⟩
  let σa := auctionEndAfterEndedMap σ I
  have rd642 := evm_run rd640 with [push1 ⟨2⟩]
  obtain ⟨_, _, rd643₀⟩ := rd642.sload (by decide) (by evm_ov)
  obtain ⟨_, _, rd643⟩ : ∃ k C, RD fork simpleAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨643⟩
      [auctionEndHighestBidderRawWord σa I, ⟨122⟩, simpleAuctionSelWord I] solcFreePtrMem
      (UInt256.ofNat 3) ByteArray.empty σa k C := by
    exact ⟨_, _, by simpa [σa, auctionEndHighestBidderRawWord] using rd643₀⟩
  have rd645 := evm_run rd643 with [push1 ⟨3⟩]
  obtain ⟨_, _, rd646₀⟩ := rd645.sload (by decide) (by evm_ov)
  obtain ⟨_, _, rd646⟩ : ∃ k C, RD fork simpleAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨646⟩
      [auctionEndHighestBidWord σa I, auctionEndHighestBidderRawWord σa I,
        ⟨122⟩, simpleAuctionSelWord I] solcFreePtrMem
      (UInt256.ofNat 3) ByteArray.empty σa k C := by
    exact ⟨_, _, by simpa [σa, auctionEndHighestBidWord] using rd646₀⟩
  have rd649 := evm_run rd646 with [
    push1 ⟨64⟩, dup1,
    raw mload 0 ⟨128⟩ (UInt256.ofNat 3) (by decide)
      mem_cost solcFreePtrMem_mload64 (by decide) (by evm_ov)]
  have rd660₀ := evm_run rd649 with [
    push1 ⟨1⟩, push1 ⟨1⟩, push1 ⟨160⟩, shl, sub, swap1, swap4, and]
  have rd660 := rd660₀
  have haddrMask : UInt256.sub (UInt256.shiftLeft (⟨1⟩ : UInt256) ⟨160⟩) ⟨1⟩ =
      solcAddrMask := by
    decide
  rw [haddrMask] at rd660
  have rd662 := evm_run rd660 with [
    dup4,
    raw mstore 6 (auctionEndEventMemWinner σa I) (UInt256.ofNat 5) (by decide)
      mem_cost (by rfl) (by decide) (by evm_ov)]
  have rd670 := evm_run rd662 with [
    push1 ⟨32⟩, dup4, add, swap2, swap1, swap2,
    raw mstore 3 (auctionEndEventMem σa I) (UInt256.ofNat 6) (by decide)
      mem_cost (by rfl) (by decide) (by evm_ov)]
  have rd704 := rd670.pushConst auctionEndedTopic (width := 32) (op := .PUSH32)
    (by decide +kernel) (by decide +kernel) (by evm_ov)
  have rd713 := evm_run rd704 with [
    swap2, add, push1 ⟨64⟩,
    raw mload 0 ⟨128⟩ (UInt256.ofNat 6) (by decide)
      mem_cost (auctionEndEventMem_mload64 σa I) (by decide) (by evm_ov),
    dup1, swap2, sub, swap1]
  have hlen64 : ((⟨128⟩ : UInt256) + ⟨64⟩).sub ⟨128⟩ = ⟨64⟩ := by
    decide
  have rd713' := rd713
  rw [hlen64] at rd713'
  have rd714 := RD.log1 0 (UInt256.ofNat 6) rd713' (by decide) hp
    (by simp [M, MachineState.M, u256_ofNat_toNat]; native_decide)
    (by decide) (by evm_ov)
  exact ⟨_, _, by simpa [σa] using rd714⟩

theorem simpleAuctionX_auctionEnd_toCall {σ σ₀ A I} {g : Sat256}
    (hperm : I.perm = true) (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork simpleAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨124⟩ [simpleAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (htime : (auctionEndAuctionEndWord σ I).toNat ≤ (auctionEndTimestampWord I).toNat)
    (hended : auctionEndEndedWord σ I = ⟨0⟩) :
    ∃ gasArg k C, RD fork simpleAuctionBytecode I g (initState σ σ₀ g A I) ⟨742⟩
      [gasArg, auctionEndBeneficiaryWord (auctionEndAfterEndedMap σ I) I,
        auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I,
        ⟨128⟩, ⟨0⟩, ⟨128⟩, ⟨0⟩, ⟨128⟩,
        auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I,
        auctionEndBeneficiaryWord (auctionEndAfterEndedMap σ I) I,
        ⟨0⟩, ⟨122⟩, simpleAuctionSelWord I]
      (auctionEndEventMem (auctionEndAfterEndedMap σ I) I) (UInt256.ofNat 6)
      ByteArray.empty (auctionEndAfterEndedMap σ I) k C
      ((initState σ σ₀ g A I).substate.logSeries.push
        (auctionEndLog (auctionEndAfterEndedMap σ I) I)) := by
  obtain ⟨_, _, rd714⟩ := permSplit_true hperm (simpleAuctionX_auctionEnd_afterStoreAndLog
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g)
    hwv hreach htime hended)
  let σa := auctionEndAfterEndedMap σ I
  have rd716 := evm_run rd714 with [push0, dup1]
  obtain ⟨_, _, rd717₀⟩ := rd716.sload (by decide) (by evm_ov)
  obtain ⟨_, _, rd717⟩ : ∃ k C, RD fork simpleAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨717⟩
      [auctionEndBeneficiaryRawWord σa I, ⟨0⟩, ⟨122⟩, simpleAuctionSelWord I]
      (auctionEndEventMem σa I) (UInt256.ofNat 6) ByteArray.empty σa k C
      ((initState σ σ₀ g A I).substate.logSeries.push (auctionEndLog σa I)) := by
    exact ⟨_, _, by simpa [σa, auctionEndBeneficiaryRawWord] using rd717₀⟩
  have rd719 := evm_run rd717 with [push1 ⟨3⟩]
  obtain ⟨_, _, rd720₀⟩ := rd719.sload (by decide) (by evm_ov)
  obtain ⟨_, _, rd720⟩ : ∃ k C, RD fork simpleAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨720⟩
      [auctionEndHighestBidWord σa I, auctionEndBeneficiaryRawWord σa I,
        ⟨0⟩, ⟨122⟩, simpleAuctionSelWord I]
      (auctionEndEventMem σa I) (UInt256.ofNat 6) ByteArray.empty σa k C
      ((initState σ σ₀ g A I).substate.logSeries.push (auctionEndLog σa I)) := by
    exact ⟨_, _, by simpa [σa, auctionEndHighestBidWord] using rd720₀⟩
  have rd723 := evm_run rd720 with [
    push1 ⟨64⟩,
    raw mload 0 ⟨128⟩ (UInt256.ofNat 6) (by decide)
      mem_cost (auctionEndEventMem_mload64 σa I) (by decide) (by evm_ov)]
  have rd734₀ := evm_run rd723 with [
    push1 ⟨1⟩, push1 ⟨1⟩, push1 ⟨160⟩, shl, sub, swap1, swap3, and]
  have rd734 := rd734₀
  have haddrMask : UInt256.sub (UInt256.shiftLeft (⟨1⟩ : UInt256) ⟨160⟩) ⟨1⟩ =
      solcAddrMask := by
    decide
  rw [haddrMask] at rd734
  have rd741 := evm_run rd734 with [swap2, dup4, dup2, dup2, dup2, dup6, dup8]
  obtain ⟨gasArg, rd742⟩ := rd741.gas (by decide) (by evm_ov)
  exact ⟨gasArg, _, _, by simpa [σa] using rd742⟩

theorem simpleAuctionX_auctionEnd_postCallEmpty_toRequire {σ σ₀ A I} {g : Sat256}
    {acc : AccountMap}
    {mem : ByteArray} {aw : UInt256} {k C : ℕ} {z high benef : UInt256}
    (rd : RD fork simpleAuctionBytecode I g (initState σ σ₀ g A I) ⟨743⟩
      [z, ⟨128⟩, high, benef, ⟨0⟩, ⟨122⟩, simpleAuctionSelWord I]
      mem aw ByteArray.empty acc k C logs) :
    ∃ k' C', RD fork simpleAuctionBytecode I g (initState σ σ₀ g A I) ⟨798⟩
      [z, ⟨122⟩, simpleAuctionSelWord I] mem aw ByteArray.empty acc k' C' logs := by
  refine ⟨_, _, evm_run rd with [
    swap3, pop, pop, pop,
    returndatasize, dup1, push0, dup2, eq, push2 ⟨788⟩,
    jumpiT (by decide) (by jump_dest),
    jumpdest, push1 ⟨96⟩, swap2, pop,
    jumpdest, pop, pop, swap1, pop]⟩

theorem simpleAuctionX_auctionEnd_postCallNonempty_toRequire {σ σ₀ A I} {g : Sat256}
    {acc : AccountMap}
    {mem : ByteArray} {k C : ℕ} {z high benef : UInt256} {o : ByteArray}
    (rd : RD fork simpleAuctionBytecode I g (initState σ σ₀ g A I) ⟨743⟩
      [z, ⟨128⟩, high, benef, ⟨0⟩, ⟨122⟩, simpleAuctionSelWord I]
      mem (UInt256.ofNat 6) o acc k C logs)
    (hfp : (if (⟨64⟩ : UInt256).toNat ≥ mem.size then ⟨0⟩
        else UInt256.ofNat
          (fromByteArrayBigEndian (mem.readWithPadding (⟨64⟩ : UInt256).toNat 32))) =
        ⟨128⟩)
    (ho0 : o.size ≠ 0) (hosz : o.size < UInt256.size) :
    ∃ mem' aw' k' C', RD fork simpleAuctionBytecode I g (initState σ σ₀ g A I) ⟨798⟩
      [z, ⟨122⟩, simpleAuctionSelWord I] mem' aw' o acc k' C' logs := by
  let rdsz : UInt256 := UInt256.ofNat o.size
  have hrdsz_toNat : rdsz.toNat = o.size := by
    simpa [rdsz] using UInt256.toNat_ofNat_of_lt hosz
  have hrdsz_ne : rdsz ≠ ⟨0⟩ := by
    intro h
    have hnat : rdsz.toNat = 0 := by rw [h]; rfl
    exact ho0 (by rwa [hrdsz_toNat] at hnat)
  have heq0 : UInt256.eq rdsz (⟨0⟩ : UInt256) = ⟨0⟩ := u256_eq_of_ne hrdsz_ne
  have rd752₀ := evm_run rd with [swap3, pop, pop, pop, returndatasize, dup1, push0, dup2, eq]
  have rd752 := rd752₀
  change UInt256.eq rdsz (⟨0⟩ : UInt256) = ⟨0⟩ at heq0
  rw [show UInt256.ofNat o.size = rdsz from rfl, heq0] at rd752
  have rd756 := evm_run rd752 with [push2 ⟨788⟩, jumpiNT (by decide)]
  let rounded : UInt256 := UInt256.land (UInt256.add rdsz ⟨63⟩) (UInt256.lnot ⟨31⟩)
  let mem2 : ByteArray := (UInt256.toByteArray (UInt256.add ⟨128⟩ rounded)).write 0 mem 64 32
  have rd774 := evm_run rd756 with [
    push1 ⟨64⟩,
    raw mload 0 ⟨128⟩ (UInt256.ofNat 6) (by decide)
      mem_cost hfp (by decide) (by evm_ov),
    swap2, pop, push1 ⟨31⟩, not, push1 ⟨63⟩, returndatasize, add, and, dup3, add,
    push1 ⟨64⟩,
    raw mstore 0 mem2 (UInt256.ofNat 6) (by decide)
      mem_cost (by rfl) (by decide) (by evm_ov)]
  let mem3 : ByteArray := (UInt256.toByteArray rdsz).write 0 mem2 128 32
  have rd777 := evm_run rd774 with [
    returndatasize, dup3,
    raw mstore 0 mem3 (UInt256.ofNat 6) (by decide)
      mem_cost (by rfl) (by decide) (by evm_ov)]
  have rd783 := evm_run rd777 with [returndatasize, push0, push1 ⟨32⟩, dup5, add]
  let copyDest : UInt256 := (⟨128⟩ : UInt256) + ⟨32⟩
  let copyLen : UInt256 := UInt256.ofNat o.size
  have hcopyLen_toNat : copyLen.toNat = o.size := by
    simpa [copyLen] using UInt256.toNat_ofNat_of_lt hosz
  let mem4 : ByteArray := o.write 0 mem3 copyDest.toNat copyLen.toNat
  have rd784 := RD.returndatacopy
    (Cₘ (UInt256.ofNat (MachineState.M (UInt256.ofNat 6).toNat
      copyDest.toNat copyLen.toNat)) - Cₘ (UInt256.ofNat 6))
    mem4
    (UInt256.ofNat (MachineState.M (UInt256.ofNat 6).toNat copyDest.toNat copyLen.toNat))
    rd783 (by decide)
    (by rw [show (⟨0⟩ : UInt256).toNat = 0 from rfl, hcopyLen_toNat]; omega)
    (by rfl)
    (by rfl)
    (by rfl)
    (by evm_ov)
  have rd793 := evm_run rd784 with [push2 ⟨793⟩, jump (by jump_dest), jumpdest]
  exact ⟨_, _, _, _, evm_run rd793 with [pop, pop, swap1, pop]⟩

theorem simpleAuctionX_auctionEnd_requireSuccess_return {σ σ₀ A I} {g : Sat256}
    {acc : AccountMap}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {k C : ℕ}
    (rd : RD fork simpleAuctionBytecode I g (initState σ σ₀ g A I) ⟨798⟩
      [⟨1⟩, ⟨122⟩, simpleAuctionSelWord I] mem aw rdata acc k C logs) :
    RDret fork simpleAuctionBytecode g (initState σ σ₀ g A I) acc ByteArray.empty logs := by
  have rd122 := evm_run rd with [
    dup1, push2 ⟨806⟩, jumpiT (by decide) (by jump_dest),
    jumpdest, pop, jump (by jump_dest), jumpdest]
  exact rd122.stop (by decide) (by evm_ov)

theorem simpleAuctionX_auctionEnd_requireSuccess_revert {σ σ₀ A I} {g : Sat256}
    {acc : AccountMap}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {k C : ℕ}
    (rd : RD fork simpleAuctionBytecode I g (initState σ σ₀ g A I) ⟨798⟩
      [⟨0⟩, ⟨122⟩, simpleAuctionSelWord I] mem aw rdata acc k C logs) :
    RDrev fork simpleAuctionBytecode g (initState σ σ₀ g A I) := by
  have rd803 := evm_run rd with [dup1, push2 ⟨806⟩, jumpiNT (by decide), push0, push0]
  exact RD.rev _ rd803 (by decide)
    (by rfl)
    (by evm_ov)

theorem simpleAuctionX_auctionEnd_callMade {σ σ₀ A I} {g : Sat256}
    (hperm : I.perm = true) (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork simpleAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨124⟩ [simpleAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (htime : (auctionEndAuctionEndWord σ I).toNat ≤ (auctionEndTimestampWord I).toNat)
    (hended : auctionEndEndedWord σ I = ⟨0⟩)
    (hbalance : auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I ≤
      (auctionEndAfterEndedMap σ I |>.get? I.codeOwner |>.elim ⟨0⟩ (·.balance)))
    (hdepth : I.depth.val < 1024) :
    ∃ (σ' : AccountMap)
      (z : Bool) (o : ByteArray) (A_in A' : Substate) (callGas : UInt256) (k C : ℕ),
      (∃ g'' : UInt256,
        (σ', g'', A', z, o) = Ethereum.EVM.Θ fork (auctionEndAfterEndedMap σ I) σ₀ A_in
          (AccountAddress.ofUInt256 (UInt256.ofNat I.codeOwner)) I.sender
          (AccountAddress.ofUInt256 (auctionEndBeneficiaryWord (auctionEndAfterEndedMap σ I) I))
          (toExecute fork (auctionEndAfterEndedMap σ I)
            (AccountAddress.ofUInt256 (auctionEndBeneficiaryWord (auctionEndAfterEndedMap σ I) I)))
          callGas (UInt256.ofNat I.gasPrice)
          (auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I)
          (auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I)
          ByteArray.empty (I.depth + 1) I.header I.blobVersionedHashes I.blocks I.perm)
      ∧ A_in.logSeries = (initState σ σ₀ g A I).substate.logSeries.push
          (auctionEndLog (auctionEndAfterEndedMap σ I) I)
      ∧ RD fork simpleAuctionBytecode I g (initState σ σ₀ g A I) ⟨743⟩
          [(if z then ⟨1⟩ else ⟨0⟩), ⟨128⟩,
            auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I,
            auctionEndBeneficiaryWord (auctionEndAfterEndedMap σ I) I,
            ⟨0⟩, ⟨122⟩, simpleAuctionSelWord I]
          (auctionEndEventMem (auctionEndAfterEndedMap σ I) I) (UInt256.ofNat 6) o
          σ' k C A'.logSeries := by
  obtain ⟨gasArg, _, _, rd742⟩ := simpleAuctionX_auctionEnd_toCall
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g)
    hperm hwv hreach htime hended
  obtain ⟨σ', z, o, A_in, A', callGas, k', C', hΘ, hlogs, rd743₀, _hosz⟩ :=
    rd742.callValueMade (by decide) hperm hbalance hdepth (by evm_ov)
  have hmin : (min (⟨0⟩ : UInt256) (UInt256.ofNat o.size)).toNat = 0 := by
    have hle : (⟨0⟩ : UInt256) ≤ UInt256.ofNat o.size := by
      show (0 : Nat) ≤ (UInt256.ofNat o.size).val.val
      exact Nat.zero_le _
    simp [min, hle]
  have hcd : (auctionEndEventMem (auctionEndAfterEndedMap σ I) I).readWithPadding
      (⟨128⟩ : UInt256).toNat (⟨0⟩ : UInt256).toNat = ByteArray.empty := by
    exact byteArray_readWithPadding_zero _ _
  have hΘ' : ∃ g'' : UInt256,
      (σ', g'', A', z, o) = Ethereum.EVM.Θ fork (auctionEndAfterEndedMap σ I) σ₀ A_in
        (AccountAddress.ofUInt256 (UInt256.ofNat I.codeOwner)) I.sender
        (AccountAddress.ofUInt256 (auctionEndBeneficiaryWord (auctionEndAfterEndedMap σ I) I))
        (toExecute fork (auctionEndAfterEndedMap σ I)
          (AccountAddress.ofUInt256 (auctionEndBeneficiaryWord (auctionEndAfterEndedMap σ I) I)))
        callGas (UInt256.ofNat I.gasPrice)
        (auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I)
        (auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I)
        ByteArray.empty (I.depth + 1) I.header I.blobVersionedHashes I.blocks I.perm := by
    rcases hΘ with ⟨g'', hΘeq⟩
    refine ⟨g'', ?_⟩
    rw [hcd] at hΘeq
    exact hΘeq
  have haw : UInt256.ofNat
      (MachineState.M (MachineState.M (UInt256.ofNat 6).toNat (⟨128⟩ : UInt256).toNat
        (⟨0⟩ : UInt256).toNat) (⟨128⟩ : UInt256).toNat (⟨0⟩ : UInt256).toNat) =
      (UInt256.ofNat 6) := by
    decide
  refine ⟨σ', z, o, A_in, A', callGas, k', C', hΘ', hlogs, ?_⟩
  rw [hmin, byteArray_write_len_zero, haw] at rd743₀
  simpa [initState] using rd743₀

theorem simpleAuctionX_auctionEnd_callDepthRevert {σ σ₀ A I} {g : Sat256}
    (hperm : I.perm = true) (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork simpleAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨124⟩ [simpleAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (htime : (auctionEndAuctionEndWord σ I).toNat ≤ (auctionEndTimestampWord I).toNat)
    (hended : auctionEndEndedWord σ I = ⟨0⟩)
    (hdepth : I.depth = 1024) :
    RDrev fork simpleAuctionBytecode g (initState σ σ₀ g A I) := by
  obtain ⟨gasArg, _, _, rd742⟩ := simpleAuctionX_auctionEnd_toCall
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g)
    hperm hwv hreach htime hended
  obtain ⟨_, _, rd743⟩ := rd742.callValueDepthLimit hperm (by decide) hdepth (by evm_ov)
  obtain ⟨_, _, rd798⟩ :=
    simpleAuctionX_auctionEnd_postCallEmpty_toRequire
      (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g) rd743
  exact simpleAuctionX_auctionEnd_requireSuccess_revert rd798

theorem simpleAuctionX_auctionEnd_callInsufficientRevert {σ σ₀ A I} {g : Sat256}
    (hperm : I.perm = true) (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork simpleAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨124⟩ [simpleAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (htime : (auctionEndAuctionEndWord σ I).toNat ≤ (auctionEndTimestampWord I).toNat)
    (hended : auctionEndEndedWord σ I = ⟨0⟩)
    (hbalance : ¬ auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I ≤
      (auctionEndAfterEndedMap σ I |>.get? I.codeOwner |>.elim ⟨0⟩ (·.balance)))
    (hdepth : I.depth.val < 1024) :
    RDrev fork simpleAuctionBytecode g (initState σ σ₀ g A I) := by
  obtain ⟨gasArg, _, _, rd742⟩ := simpleAuctionX_auctionEnd_toCall
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g)
    hperm hwv hreach htime hended
  obtain ⟨_, _, rd743⟩ :=
    RD.callValueInsufficientBalance rd742 hperm (by decide) hbalance hdepth (by evm_ov)
  obtain ⟨_, _, rd798⟩ :=
    simpleAuctionX_auctionEnd_postCallEmpty_toRequire
      (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g) rd743
  exact simpleAuctionX_auctionEnd_requireSuccess_revert rd798

/-! ## `auctionEnd()` Stele-side source execution helpers -/

def auctionEndAfterEndedState (evm : EVM.State) : EVM.State :=
  Stele.EVM.storageStore evm evm.executionEnv.codeOwner ⟨5⟩
    (auctionEndSetEndedWord (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨5⟩))

/-- The state after `auctionEnd` sets `ended` and emits `AuctionEnded`. -/
def auctionEndEmittedState (evm : EVM.State) : EVM.State :=
  appendLog (auctionEndAfterEndedState evm)
    (auctionEndLog (auctionEndAfterEndedState evm).accountMap
      (auctionEndAfterEndedState evm).executionEnv)

def auctionEndBeneficiaryRawWordState (evm : EVM.State) : UInt256 :=
  Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩

def auctionEndBeneficiaryWordState (evm : EVM.State) : UInt256 :=
  UInt256.land (auctionEndBeneficiaryRawWordState evm) solcAddrMask

def auctionEndHighestBidWordState (evm : EVM.State) : UInt256 :=
  Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨3⟩

def auctionEndEndedRawWordState (evm : EVM.State) : UInt256 :=
  Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨5⟩

def auctionEndEndedWordState (evm : EVM.State) : UInt256 :=
  UInt256.land (auctionEndEndedRawWordState evm) ⟨255⟩

def auctionEndCallStore (success : Bool) (out : ByteArray) : Store :=
  ((∅ : Store).insert "success" (.bool success)).insert "_data" (.bytes out)


theorem auctionEndCallStore_success_get (success : Bool) (out : ByteArray) :
    (auctionEndCallStore success out)["success"]? = some (.bool success) := by
  change (auctionEndCallStore success out).get? "success" = some (.bool success)
  unfold auctionEndCallStore
  rw [store_get_ne]
  · exact store_get_self _ _ _
  · decide

theorem evalExpr_auctionEnd_auctionEndTime (evm : EVM.State) :
    evalExpr? simpleAuctionConfig { contract := simpleAuctionContract, locals := ∅ } evm
      (.storage auctionEndTimeRef) =
        .ok (.int (Int.ofNat (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩).toNat)) := by
  have her : evalStorageRef simpleAuctionConfig
      { contract := simpleAuctionContract, locals := ∅ } evm auctionEndTimeRef =
      .ok { base := "auctionEndTime", steps := [] } := by
    simp [evalStorageRef, evalStorageRefSteps, auctionEndTimeRef, EvalResult.bind, pure, bind]
  have hty : storageTypeAt? simpleAuctionContract.storage
      ({ base := "auctionEndTime", steps := [] } : EvaledStorageRef) =
      some (.elem (.int uint256Int)) := by
    decide
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .int uint256Int) (hbase := by simp) (her := her)
    (hty := hty) (hloc := simpleAuctionConfig_storage_auctionEndTime)]
  erw [storageLocLoad_uint256]

theorem evalExpr_auctionEnd_beneficiary (evm : EVM.State) :
    evalExpr? simpleAuctionConfig { contract := simpleAuctionContract, locals := ∅ } evm
      (.storage beneficiaryRef) =
        .ok (.address (AccountAddress.ofNat (auctionEndBeneficiaryWordState evm).toNat)) := by
  have her : evalStorageRef simpleAuctionConfig
      { contract := simpleAuctionContract, locals := ∅ } evm beneficiaryRef =
      .ok { base := "beneficiary", steps := [] } := by
    simp [evalStorageRef, evalStorageRefSteps, beneficiaryRef, EvalResult.bind, pure, bind]
  have hty : storageTypeAt? simpleAuctionContract.storage
      ({ base := "beneficiary", steps := [] } : EvaledStorageRef) = some (.elem .address) := by
    decide
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .address) (hbase := by simp) (her := her)
    (hty := hty) (hloc := simpleAuctionConfig_storage_beneficiary)]
  erw [storageLocLoad_address_offset0]
  rfl

theorem evalExpr_auctionEnd_highestBid (evm : EVM.State) :
    evalExpr? simpleAuctionConfig { contract := simpleAuctionContract, locals := ∅ } evm
      (.storage highestBidRef) =
        .ok (.int (Int.ofNat (auctionEndHighestBidWordState evm).toNat)) := by
  have her : evalStorageRef simpleAuctionConfig
      { contract := simpleAuctionContract, locals := ∅ } evm highestBidRef =
      .ok { base := "highestBid", steps := [] } := by
    simp [evalStorageRef, evalStorageRefSteps, highestBidRef, EvalResult.bind, pure, bind]
  have hty : storageTypeAt? simpleAuctionContract.storage
      ({ base := "highestBid", steps := [] } : EvaledStorageRef) =
      some (.elem (.int uint256Int)) := by
    decide
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .int uint256Int) (hbase := by simp) (her := her)
    (hty := hty) (hloc := simpleAuctionConfig_storage_highestBid)]
  erw [storageLocLoad_uint256]
  rfl

theorem evalExpr_auctionEnd_highestBidder (evm : EVM.State) :
    evalExpr? simpleAuctionConfig { contract := simpleAuctionContract, locals := ∅ } evm
      (.storage highestBidderRef) =
        .ok (.address (AccountAddress.ofNat
          (auctionEndWinnerWord evm.accountMap evm.executionEnv).toNat)) := by
  have her : evalStorageRef simpleAuctionConfig
      { contract := simpleAuctionContract, locals := ∅ } evm highestBidderRef =
      .ok { base := "highestBidder", steps := [] } := by
    simp [evalStorageRef, evalStorageRefSteps, highestBidderRef, EvalResult.bind, pure, bind]
  have hty : storageTypeAt? simpleAuctionContract.storage
      ({ base := "highestBidder", steps := [] } : EvaledStorageRef) =
      some (.elem .address) := by
    decide
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .address) (hbase := by simp) (her := her)
    (hty := hty) (hloc := simpleAuctionConfig_storage_highestBidder)]
  erw [storageLocLoad_address_offset0]
  rfl

theorem evalExprs_auctionEnd_event (evm : EVM.State) :
    evalExprs? simpleAuctionConfig { contract := simpleAuctionContract, locals := ∅ } evm
      [.storage highestBidderRef, .storage highestBidRef] =
        .ok [.address (AccountAddress.ofNat
            (auctionEndWinnerWord evm.accountMap evm.executionEnv).toNat),
          .int (Int.ofNat (auctionEndHighestBidWordState evm).toNat)] := by
  simp only [evalExprs?, evalExpr_auctionEnd_highestBidder, evalExpr_auctionEnd_highestBid,
    EvalResult.bind, bind, pure]

/-- `emit AuctionEnded(highestBidder, highestBid)`. -/
theorem execStmt_auctionEnd_emit (evm : EVM.State) (hperm : evm.executionEnv.perm = true) :
    ExecStmt fork simpleAuctionConfig { contract := simpleAuctionContract, locals := ∅ } evm
      (.emit "AuctionEnded" [.storage highestBidderRef, .storage highestBidRef])
      (.ok { contract := simpleAuctionContract, locals := ∅ }
        (appendLog evm (auctionEndLog evm.accountMap evm.executionEnv))) := by
  have hwinner : UInt256.ofNat (AccountAddress.ofNat
      (auctionEndWinnerWord evm.accountMap evm.executionEnv).toNat).val =
        auctionEndWinnerWord evm.accountMap evm.executionEnv :=
    addressWord_eq_ofNat_address (solcAddrMask_result_canonical _)
  refine ExecStmt.emit hperm (evalExprs_auctionEnd_event evm) ?_
  rw [emitLog?_auctionEnded, hwinner]
  rfl

theorem evalExpr_auctionEnd_ended_false (evm : EVM.State)
    (hzero : auctionEndEndedWordState evm = ⟨0⟩) :
    evalExpr? simpleAuctionConfig { contract := simpleAuctionContract, locals := ∅ } evm
      (.storage endedRef) = .ok (.bool false) := by
  have her : evalStorageRef simpleAuctionConfig
      { contract := simpleAuctionContract, locals := ∅ } evm endedRef =
      .ok { base := "ended", steps := [] } := by
    simp [evalStorageRef, evalStorageRefSteps, endedRef, EvalResult.bind, pure, bind]
  have hty : storageTypeAt? simpleAuctionContract.storage
      ({ base := "ended", steps := [] } : EvaledStorageRef) = some (.elem .bool) := by
    decide
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .bool) (hbase := by simp) (her := her)
    (hty := hty) (hloc := simpleAuctionConfig_storage_ended)]
  simpa [auctionEndEndedWordState, auctionEndEndedRawWordState] using
    storageLocLoad_bool_offset0_false evm ⟨5⟩ hzero

theorem evalExpr_auctionEnd_ended_true (evm : EVM.State)
    (hnz : auctionEndEndedWordState evm ≠ ⟨0⟩) :
    evalExpr? simpleAuctionConfig { contract := simpleAuctionContract, locals := ∅ } evm
      (.storage endedRef) = .ok (.bool true) := by
  have her : evalStorageRef simpleAuctionConfig
      { contract := simpleAuctionContract, locals := ∅ } evm endedRef =
      .ok { base := "ended", steps := [] } := by
    simp [evalStorageRef, evalStorageRefSteps, endedRef, EvalResult.bind, pure, bind]
  have hty : storageTypeAt? simpleAuctionContract.storage
      ({ base := "ended", steps := [] } : EvaledStorageRef) = some (.elem .bool) := by
    decide
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .bool) (hbase := by simp) (her := her)
    (hty := hty) (hloc := simpleAuctionConfig_storage_ended)]
  simpa [auctionEndEndedWordState, auctionEndEndedRawWordState] using
    storageLocLoad_bool_offset0_true evm ⟨5⟩ hnz

theorem evalExpr_auctionEnd_time_true (evm : EVM.State)
    (htime :
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩).toNat ≤
        (UInt256.ofNat evm.executionEnv.header.timestamp).toNat) :
    evalExpr? simpleAuctionConfig { contract := simpleAuctionContract, locals := ∅ } evm
      (.binary .ge now (.storage auctionEndTimeRef)) = .ok (.bool true) := by
  simp only [evalExpr?, now, envValue, evalExpr_auctionEnd_auctionEndTime, bind,
    EvalResult.bind, pure]
  simpa [evalBinaryOp?, UInt256.toNat] using htime

theorem evalExpr_auctionEnd_time_false (evm : EVM.State)
    (htime :
      (UInt256.ofNat evm.executionEnv.header.timestamp).toNat <
        (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩).toNat) :
    evalExpr? simpleAuctionConfig { contract := simpleAuctionContract, locals := ∅ } evm
      (.binary .ge now (.storage auctionEndTimeRef)) = .ok (.bool false) := by
  simp only [evalExpr?, now, envValue, evalExpr_auctionEnd_auctionEndTime, bind,
    EvalResult.bind, pure]
  simpa [evalBinaryOp?, UInt256.toNat] using htime

theorem evalExpr_auctionEnd_not_ended_true (evm : EVM.State)
    (hzero : auctionEndEndedWordState evm = ⟨0⟩) :
    evalExpr? simpleAuctionConfig { contract := simpleAuctionContract, locals := ∅ } evm
      (.unary .not (.storage endedRef)) = .ok (.bool true) := by
  rw [evalExpr?]
  rw [evalExpr_auctionEnd_ended_false evm hzero]
  rfl

theorem evalExpr_auctionEnd_not_ended_false (evm : EVM.State)
    (hnz : auctionEndEndedWordState evm ≠ ⟨0⟩) :
    evalExpr? simpleAuctionConfig { contract := simpleAuctionContract, locals := ∅ } evm
      (.unary .not (.storage endedRef)) = .ok (.bool false) := by
  rw [evalExpr?]
  rw [evalExpr_auctionEnd_ended_true evm hnz]
  rfl

theorem evalExpr_auctionEnd_emptyBytes (evm : EVM.State) :
    evalExpr? simpleAuctionConfig { contract := simpleAuctionContract, locals := ∅ } evm
      (.newBytes (.intLit 0)) = .ok (.bytes ByteArray.empty) := by
  simp [evalExpr?, pure, bind, EvalResult.bind]
  rfl

theorem evalExpr_auctionEnd_success (evm : EVM.State) (success : Bool) (out : ByteArray) :
    evalExpr? simpleAuctionConfig
      { contract := simpleAuctionContract, locals := auctionEndCallStore success out } evm
      (.var "success") = .ok (.bool success) := by
  rw [evalExpr?]
  simp [EvalResult.ofOption, auctionEndCallStore_success_get]

theorem auctionEndAssignEnded (evm : EVM.State) :
    assignStorageRef? simpleAuctionConfig { contract := simpleAuctionContract, locals := ∅ } evm
      .storage endedRef (.bool true) =
        .ok ({ contract := simpleAuctionContract, locals := ∅ }, auctionEndAfterEndedState evm) := by
  apply assignStorageRef_storage_scalar_value (hbackend := rfl)
      (hleaf := Or.inl ⟨_, rfl⟩) (ty := boolSt)
      (hbase := by simp)
      (her := by
        simp [evalStorageRef, evalStorageRefSteps, endedRef, EvalResult.bind, pure, bind])
      (hty := by decide)
      (hloc := simpleAuctionConfig_storage_ended)
  erw [storageLocStore_bool_true_offset0]
  rfl

theorem simpleAuctionAuctionEndBodyReverts_time (evm : EVM.State)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (htime :
      (UInt256.ofNat evm.executionEnv.header.timestamp).toNat <
        (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩).toNat) :
    ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm ∅
      auctionEndTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  unfold auctionEndTransition
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  exact ExecBlock.consRevert (ExecStmt.requireFalse (evalExpr_auctionEnd_time_false evm htime))

theorem simpleAuctionAuctionEndBodyReverts_ended (evm : EVM.State)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (htime :
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩).toNat ≤
        (UInt256.ofNat evm.executionEnv.header.timestamp).toNat)
    (hnz : auctionEndEndedWordState evm ≠ ⟨0⟩) :
    ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm ∅
      auctionEndTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  unfold auctionEndTransition
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalExpr_auctionEnd_time_true evm htime)) ?_
  exact ExecBlock.consRevert
    (ExecStmt.requireFalse (evalExpr_auctionEnd_not_ended_false evm hnz))

theorem simpleAuctionAuctionEndBodyReverts_callFailure
    (evm evm' : EVM.State) (out : ByteArray)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (htime :
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩).toNat ≤
        (UInt256.ofNat evm.executionEnv.header.timestamp).toNat)
    (hended : auctionEndEndedWordState evm = ⟨0⟩)
    (hcall :
      callViaEVM fork (auctionEndEmittedState evm)
        (EVM.address
          (AccountAddress.ofNat
            (auctionEndBeneficiaryWordState (auctionEndEmittedState evm)).toNat))
        (Int.ofNat (auctionEndHighestBidWordState (auctionEndEmittedState evm)).toNat)
        ByteArray.empty (false, evm', out))
    (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm ∅
      auctionEndTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  unfold auctionEndTransition
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalExpr_auctionEnd_time_true evm htime)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_auctionEnd_not_ended_true evm hended)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr hperm)
      (by simp [evalExpr?, pure]) (auctionEndAssignEnded evm)) ?_
  have hpermAfter : (auctionEndAfterEndedState evm).executionEnv.perm = true := by
    simpa [auctionEndAfterEndedState] using hperm
  refine ExecBlock.consNormal (execStmt_auctionEnd_emit _ hpermAfter) ?_
  refine ExecBlock.consNormal
    (ExecStmt.lowLevelCallFailure (hperm := Or.inr hpermAfter)
      (evalExpr_auctionEnd_beneficiary (auctionEndEmittedState evm))
      (evalExpr_auctionEnd_highestBid (auctionEndEmittedState evm))
      (evalExpr_auctionEnd_emptyBytes (auctionEndEmittedState evm)) hcall) ?_
  exact ExecBlock.consRevert (ExecStmt.requireFalse (evalExpr_auctionEnd_success evm' false out))

/-- Static mode: the body halts at the `ended` write. -/
theorem simpleAuctionAuctionEndBodyStatic (evm : EVM.State)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (htime :
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩).toNat ≤
        (UInt256.ofNat evm.executionEnv.header.timestamp).toNat)
    (hended : auctionEndEndedWordState evm = ⟨0⟩)
    (hperm : evm.executionEnv.perm = false) :
    ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm ∅
      auctionEndTransition.body .staticViolation := by
  refine ExecFuncBody.execBlockStatic ?_
  unfold auctionEndTransition
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalExpr_auctionEnd_time_true evm htime)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_auctionEnd_not_ended_true evm hended)) ?_
  exact ExecBlock.consStatic
    (ExecStmt.assignStatic (by simp [evalExpr?, pure]) (auctionEndAssignEnded evm) hperm)

theorem simpleAuctionAuctionEndBodyReturns_callSuccess
    (evm evm' : EVM.State) (out : ByteArray)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (htime :
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩).toNat ≤
        (UInt256.ofNat evm.executionEnv.header.timestamp).toNat)
    (hended : auctionEndEndedWordState evm = ⟨0⟩)
    (hcall :
      callViaEVM fork (auctionEndEmittedState evm)
        (EVM.address
          (AccountAddress.ofNat
            (auctionEndBeneficiaryWordState (auctionEndEmittedState evm)).toNat))
        (Int.ofNat (auctionEndHighestBidWordState (auctionEndEmittedState evm)).toNat)
        ByteArray.empty (true, evm', out))
    (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm ∅ auctionEndTransition.body
      (.returned { contract := simpleAuctionContract, locals := auctionEndCallStore true out }
        evm' none) := by
  refine ExecFuncBody.execBlockOK ?_
  unfold auctionEndTransition
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalExpr_auctionEnd_time_true evm htime)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_auctionEnd_not_ended_true evm hended)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr hperm)
      (by simp [evalExpr?, pure]) (auctionEndAssignEnded evm)) ?_
  have hpermAfter : (auctionEndAfterEndedState evm).executionEnv.perm = true := by
    simpa [auctionEndAfterEndedState] using hperm
  refine ExecBlock.consNormal (execStmt_auctionEnd_emit _ hpermAfter) ?_
  refine ExecBlock.consNormal
    (ExecStmt.lowLevelCallSuccess (hperm := Or.inr hpermAfter)
      (evalExpr_auctionEnd_beneficiary (auctionEndEmittedState evm))
      (evalExpr_auctionEnd_highestBid (auctionEndEmittedState evm))
      (evalExpr_auctionEnd_emptyBytes (auctionEndEmittedState evm)) hcall) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_auctionEnd_success evm' true out)) ?_
  exact ExecBlock.nil

theorem auctionEndAfterEndedState_accountMap (evm : EVM.State) :
    (auctionEndAfterEndedState evm).accountMap =
      sstoreAccountMap evm.executionEnv.codeOwner evm.accountMap ⟨5⟩
        (auctionEndSetEndedWord (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨5⟩)) := by
  simp [auctionEndAfterEndedState, storageStore_accountMap]

theorem auctionEndAfterEndedState_executionEnv (evm : EVM.State) :
    (auctionEndAfterEndedState evm).executionEnv = evm.executionEnv := by
  simp [auctionEndAfterEndedState, storageStore_executionEnv]

theorem auctionEndAfterEndedState_originalMap (evm : EVM.State) :
    (auctionEndAfterEndedState evm).σ₀ = evm.σ₀ := by
  unfold auctionEndAfterEndedState Stele.EVM.storageStore State.lookupAccount
  cases evm.accountMap.get? evm.executionEnv.codeOwner <;> simp [Option.option, State.setAccount]

theorem auctionEndAfterEndedState_substate (evm : EVM.State) :
    (auctionEndAfterEndedState evm).substate = evm.substate := by
  unfold auctionEndAfterEndedState Stele.EVM.storageStore State.lookupAccount
  cases evm.accountMap.get? evm.executionEnv.codeOwner <;> simp [Option.option, State.setAccount]

theorem auctionEndAfterEndedState_accountMap_init {σ σ₀ A I} {g : Sat256} :
    (auctionEndAfterEndedState (initState σ σ₀ g A I)).accountMap =
      auctionEndAfterEndedMap σ I := by
  simp [auctionEndAfterEndedState_accountMap, auctionEndAfterEndedMap,
    auctionEndEndedRawWord, initState, Stele.EVM.storageLoad, State.lookupAccount,
    Account.lookupStorage]

theorem auctionEndEmittedState_executionEnv (evm : EVM.State) :
    (auctionEndEmittedState evm).executionEnv = evm.executionEnv :=
  auctionEndAfterEndedState_executionEnv evm

theorem auctionEndEmittedState_originalMap (evm : EVM.State) :
    (auctionEndEmittedState evm).σ₀ = evm.σ₀ :=
  auctionEndAfterEndedState_originalMap evm

theorem auctionEndEmittedState_accountMap_init {σ σ₀ A I} {g : Sat256} :
    (auctionEndEmittedState (initState σ σ₀ g A I)).accountMap =
      auctionEndAfterEndedMap σ I :=
  auctionEndAfterEndedState_accountMap_init

theorem auctionEndEmittedState_logSeries_init {σ σ₀ A I} {g : Sat256} :
    (auctionEndEmittedState (initState σ σ₀ g A I)).substate.logSeries =
      (initState σ σ₀ g A I).substate.logSeries.push
        (auctionEndLog (auctionEndAfterEndedMap σ I) I) := by
  rw [auctionEndEmittedState, appendLog, auctionEndAfterEndedState_substate,
    auctionEndAfterEndedState_executionEnv, auctionEndAfterEndedState_accountMap_init]
  rfl

theorem auctionEndBeneficiaryWordState_afterEnded_init {σ σ₀ A I} {g : Sat256} :
    auctionEndBeneficiaryWordState
      (auctionEndEmittedState (initState σ σ₀ g A I)) =
      auctionEndBeneficiaryWord (auctionEndAfterEndedMap σ I) I := by
  unfold auctionEndBeneficiaryWordState auctionEndBeneficiaryRawWordState
    auctionEndBeneficiaryWord auctionEndBeneficiaryRawWord
  unfold Stele.EVM.storageLoad State.lookupAccount Account.lookupStorage
  rw [auctionEndEmittedState_executionEnv, auctionEndEmittedState_accountMap_init]
  simp [initState]

theorem auctionEndHighestBidWordState_afterEnded_init {σ σ₀ A I} {g : Sat256} :
    auctionEndHighestBidWordState
      (auctionEndEmittedState (initState σ σ₀ g A I)) =
      auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I := by
  unfold auctionEndHighestBidWordState auctionEndHighestBidWord
  unfold Stele.EVM.storageLoad State.lookupAccount Account.lookupStorage
  rw [auctionEndEmittedState_executionEnv, auctionEndEmittedState_accountMap_init]
  simp [initState]

theorem auctionEndEmittedState_balance_init {σ σ₀ A I} {g : Sat256} :
    (auctionEndAfterEndedMap σ I |>.get? I.codeOwner |>.elim ⟨0⟩ (·.balance)) =
      ((auctionEndEmittedState (initState σ σ₀ g A I)).accountMap.get?
        (auctionEndEmittedState (initState σ σ₀ g A I)).executionEnv.codeOwner
          |>.elim ⟨0⟩ (·.balance)) := by
  rw [auctionEndEmittedState_executionEnv, auctionEndEmittedState_accountMap_init]
  rfl

theorem simpleAuctionX_auctionEnd_afterCall_revert {σ σ₀ A I} {g : Sat256}
    {acc : AccountMap} {o : ByteArray} {k C : ℕ}
    (rd : RD fork simpleAuctionBytecode I g (initState σ σ₀ g A I) ⟨743⟩
      [⟨0⟩, ⟨128⟩,
        auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I,
        auctionEndBeneficiaryWord (auctionEndAfterEndedMap σ I) I,
        ⟨0⟩, ⟨122⟩, simpleAuctionSelWord I]
      (auctionEndEventMem (auctionEndAfterEndedMap σ I) I) (UInt256.ofNat 6) o
      acc k C logs)
    (hosz : o.size < UInt256.size) :
    RDrev fork simpleAuctionBytecode g (initState σ σ₀ g A I) := by
  by_cases ho : o.size = 0
  · have hoempty : o = ByteArray.empty := byteArray_eq_empty_of_size_eq_zero o ho
    subst o
    obtain ⟨_, _, rd798⟩ :=
      simpleAuctionX_auctionEnd_postCallEmpty_toRequire
        (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g) rd
    exact simpleAuctionX_auctionEnd_requireSuccess_revert rd798
  · obtain ⟨_, _, _, _, rd798⟩ :=
      simpleAuctionX_auctionEnd_postCallNonempty_toRequire
        (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g) rd
        (auctionEndEventMem_mload64 (auctionEndAfterEndedMap σ I) I) ho hosz
    exact simpleAuctionX_auctionEnd_requireSuccess_revert rd798

theorem simpleAuctionX_auctionEnd_afterCall_return {σ σ₀ A I} {g : Sat256}
    {acc : AccountMap} {o : ByteArray} {k C : ℕ}
    (rd : RD fork simpleAuctionBytecode I g (initState σ σ₀ g A I) ⟨743⟩
      [⟨1⟩, ⟨128⟩,
        auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I,
        auctionEndBeneficiaryWord (auctionEndAfterEndedMap σ I) I,
        ⟨0⟩, ⟨122⟩, simpleAuctionSelWord I]
      (auctionEndEventMem (auctionEndAfterEndedMap σ I) I) (UInt256.ofNat 6) o
      acc k C logs)
    (hosz : o.size < UInt256.size) :
    RDret fork simpleAuctionBytecode g (initState σ σ₀ g A I) acc ByteArray.empty logs := by
  by_cases ho : o.size = 0
  · have hoempty : o = ByteArray.empty := byteArray_eq_empty_of_size_eq_zero o ho
    subst o
    obtain ⟨_, _, rd798⟩ :=
      simpleAuctionX_auctionEnd_postCallEmpty_toRequire
        (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g) rd
    exact simpleAuctionX_auctionEnd_requireSuccess_return rd798
  · obtain ⟨_, _, _, _, rd798⟩ :=
      simpleAuctionX_auctionEnd_postCallNonempty_toRequire
        (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g) rd
        (auctionEndEventMem_mload64 (auctionEndAfterEndedMap σ I) I) ho hosz
    exact simpleAuctionX_auctionEnd_requireSuccess_return rd798

theorem simpleAuctionAuctionEndBody {σ σ₀ A I}
    {g : UInt256}
    (hcode : I.code = simpleAuctionBytecode)
    (hsel : selIs I ⟨#[0x2a, 0x24, 0xf4, 0x6c]⟩)
    (hreach : ∃ k C, RD fork simpleAuctionBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨124⟩
      [simpleAuctionSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      σ k C)
 :
    runtimeRefinementFor fork simpleAuctionConfig simpleAuctionContract
      σ σ₀ g A I := by
  have hsel' : ((⟨#[0x2a, 0x24, 0xf4, 0x6c]⟩ : ByteArray) ==
      I.calldata.extract 0 4) = true := by
    simpa [selIs] using hsel
  have hsz := simpleAuctionAuctionEndSelector_size hsel'
  have hd := simpleAuctionDispatch_auctionEnd (cd := I.calldata) hsel'
  have hdec := simpleAuctionDecode_auctionEnd (I := I) hsz
  let evm := initState σ σ₀ (Sat256.ofUInt256 g) A I
  by_cases hwv : I.weiValue = ⟨0⟩
  · by_cases htimeBad :
        (auctionEndTimestampWord I).toNat < (auctionEndAuctionEndWord σ I).toNat
    · have hbody :
          ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm ∅
            auctionEndTransition.body .reverted :=
        simpleAuctionAuctionEndBodyReverts_time evm
          (by simpa [evm, initState] using hwv)
          (by
            simpa [evm, initState, auctionEndAuctionEndWord, auctionEndTimestampWord,
              Stele.EVM.storageLoad, State.lookupAccount] using htimeBad)
      exact (simpleAuctionX_auctionEnd_timeRevert (g := Sat256.ofUInt256 g) hwv hreach
          htimeBad)
        |>.reEquivExecutionRevert hcode hd hdec hbody
    · have htimeLe :
          (auctionEndAuctionEndWord σ I).toNat ≤ (auctionEndTimestampWord I).toNat := by
        omega
      by_cases hendedZero : auctionEndEndedWord σ I = ⟨0⟩
      · have hendedSState : auctionEndEndedWordState evm = ⟨0⟩ := by
          simpa [evm, initState, auctionEndEndedWordState, auctionEndEndedRawWordState,
            auctionEndEndedWord, Stele.EVM.storageLoad, State.lookupAccount] using hendedZero
        by_cases hperm : I.perm = true
        swap
        · -- static mode: both sides halt at the `ended` write
          have hpf : I.perm = false := by simpa using hperm
          have hbody := simpleAuctionAuctionEndBodyStatic (fork := fork) evm
            (by simpa [evm, initState] using hwv)
            (by
              simpa [evm, initState, auctionEndAuctionEndWord, auctionEndTimestampWord,
                Stele.EVM.storageLoad, State.lookupAccount] using htimeLe)
            hendedSState
            (by simp only [evm, initState]; exact hpf)
          exact (permSplit_false hpf (simpleAuctionX_auctionEnd_afterStoreAndLog
              (g := Sat256.ofUInt256 g) hwv hreach htimeLe hendedZero))
            |>.reEquivStaticHalt hcode hd hdec hbody
        let evmAfter := auctionEndEmittedState evm
        by_cases hdepthEq : I.depth = 1024
        · let evmSFail : EVM.State :=
            { evmAfter with
              substate := (Ethereum.EVM.callSubstate fork evmAfter.accountMap
                (EVM.address
                  (AccountAddress.ofNat (auctionEndBeneficiaryWordState evmAfter).toNat))
                    evmAfter.substate) }
          have hcall :
              callViaEVM fork evmAfter
                (EVM.address
                  (AccountAddress.ofNat (auctionEndBeneficiaryWordState evmAfter).toNat))
                (Int.ofNat (auctionEndHighestBidWordState evmAfter).toNat)
                ByteArray.empty (false, evmSFail, ByteArray.empty) := by
            apply callViaEVM.callNotMade
            · rfl
            · rfl
            · rintro ⟨_, hdepthNe⟩
              exact hdepthNe (by
                simpa [evmAfter, evm, initState, auctionEndEmittedState_executionEnv]
                  using hdepthEq)
          have hbody :
              ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm ∅
                auctionEndTransition.body .reverted :=
            simpleAuctionAuctionEndBodyReverts_callFailure (hperm := hperm) evm evmSFail ByteArray.empty
              (by simpa [evm, initState] using hwv)
              (by
                simpa [evm, initState, auctionEndAuctionEndWord, auctionEndTimestampWord,
                  Stele.EVM.storageLoad, State.lookupAccount] using htimeLe)
              hendedSState
              (by simpa [evmAfter] using hcall)
          exact (simpleAuctionX_auctionEnd_callDepthRevert (g := Sat256.ofUInt256 g) hperm
              hwv hreach htimeLe hendedZero hdepthEq)
            |>.reEquivExecutionRevert hcode hd hdec hbody
        · have hdepthLt : I.depth.val < 1024 := by
            have hle : I.depth.val ≤ 1024 := Nat.le_of_lt_succ I.depth.isLt
            have hneVal : I.depth.val ≠ 1024 := by
              intro hv
              apply hdepthEq
              exact Fin.ext hv
            omega
          by_cases hbalance : (
                auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I ≤
                  ((auctionEndAfterEndedMap σ I).get? I.codeOwner).elim ⟨0⟩
                    (fun x => x.balance))
          · obtain ⟨σ', z, out, A_in, A', callGas, kCall, CCall, hTheta, hlogsIn, rd743⟩ :=
              simpleAuctionX_auctionEnd_callMade (g := Sat256.ofUInt256 g) hperm hwv
                hreach htimeLe hendedZero hbalance hdepthLt
            obtain ⟨g'', hThetaEq⟩ := hTheta
            let targetE : EVM.Address :=
              AccountAddress.ofUInt256 (auctionEndBeneficiaryWord
                evmAfter.accountMap evmAfter.executionEnv)
            let valueE : ℤ :=
              Int.ofNat (auctionEndHighestBidWord evmAfter.accountMap evmAfter.executionEnv).toNat
            let evmECall : EVM.State :=
              { evmAfter with accountMap := σ', substate := A' }
            have hBenefE :
                auctionEndBeneficiaryWordState evmAfter =
                  auctionEndBeneficiaryWord (auctionEndAfterEndedMap σ I) I := by
              simpa [evmAfter, evm] using
                (auctionEndBeneficiaryWordState_afterEnded_init
                  (σ := σ) (σ₀ := σ₀) (A := A)
                  (I := I) (g := Sat256.ofUInt256 g))
            have hHighE :
                auctionEndHighestBidWordState evmAfter =
                  auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I := by
              simpa [evmAfter, evm] using
                (auctionEndHighestBidWordState_afterEnded_init
                  (σ := σ) (σ₀ := σ₀) (A := A)
                  (I := I) (g := Sat256.ofUInt256 g))
            have hAfterMapE :
                evmAfter.accountMap = auctionEndAfterEndedMap σ I := by
              simpa [evmAfter, evm] using
                (auctionEndEmittedState_accountMap_init
                  (σ := σ) (σ₀ := σ₀) (A := A)
                  (I := I) (g := Sat256.ofUInt256 g))
            have hAfterEnvE : evmAfter.executionEnv = I := by
              simpa [evmAfter, evm] using
                (auctionEndEmittedState_executionEnv
                  (initState σ σ₀ (Sat256.ofUInt256 g) A I))
            have hOrigE : evmAfter.σ₀ = σ₀ := by
              simpa [evmAfter, evm, initState] using
                (auctionEndEmittedState_originalMap
                  (initState σ σ₀ (Sat256.ofUInt256 g) A I))
            have hBalE :
                (auctionEndAfterEndedMap σ I |>.get? I.codeOwner |>.elim ⟨0⟩
                    (·.balance)) =
                  (evmAfter.accountMap.get? evmAfter.executionEnv.codeOwner |>.elim
                    ⟨0⟩ (·.balance)) := by
              simpa [evmAfter, evm] using
                (auctionEndEmittedState_balance_init
                  (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
                  (g := Sat256.ofUInt256 g))
            have hcallE :
                callViaEVM fork evmAfter targetE valueE ByteArray.empty (z, evmECall, out) := by
              refine callViaEVM.callMade
                (valueWord := auctionEndHighestBidWord evmAfter.accountMap evmAfter.executionEnv)
                (σ' := σ') (g' := g'') (A' := A')
                ?_ ?_ ?_ ?_ ?_
              · exact (wordOfInt_ofNat_toNat
                  (auctionEndHighestBidWord evmAfter.accountMap evmAfter.executionEnv)).symm
              · refine ⟨callGas, A_in, ?_,
                  hlogsIn.trans auctionEndEmittedState_logSeries_init.symm⟩
                rw [hAfterEnvE, hAfterMapE, hOrigE]
                simpa [targetE, hperm, accountAddress_roundtrip, hAfterMapE, hAfterEnvE,
                  initState] using hThetaEq
              · simp [evmECall]
              · simpa [hAfterMapE, hAfterEnvE, hBalE] using hbalance
              · intro hd
                exact hdepthEq (by
                  simpa [evmAfter, evm, initState, auctionEndEmittedState_executionEnv] using hd)
            have houtsz : out.size < UInt256.size := by
              have hsizeΘ := Theta_returnData_size_lt (fork := fork)
                (auctionEndAfterEndedMap σ I) σ₀ A_in
                (AccountAddress.ofUInt256 (UInt256.ofNat I.codeOwner)) I.sender
                (AccountAddress.ofUInt256 (auctionEndBeneficiaryWord
                  (auctionEndAfterEndedMap σ I) I))
                (toExecute fork (auctionEndAfterEndedMap σ I)
                  (AccountAddress.ofUInt256 (auctionEndBeneficiaryWord
                    (auctionEndAfterEndedMap σ I) I)))
                callGas (UInt256.ofNat I.gasPrice)
                (auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I)
                (auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I)
                ByteArray.empty (I.depth + 1) I.header I.blobVersionedHashes I.blocks I.perm
                (by simp [UInt256.size])
              rw [← hThetaEq] at hsizeΘ
              exact hsizeΘ
            let evmSCall : EVM.State := evmECall
            have hBenefTarget :
                auctionEndBeneficiaryWord evmAfter.accountMap evmAfter.executionEnv =
                  auctionEndBeneficiaryWordState evmAfter := by
              simpa [hAfterMapE, hAfterEnvE] using hBenefE.symm
            have hTargetEq :
                targetE =
                  EVM.address
                    (AccountAddress.ofNat (auctionEndBeneficiaryWordState evmAfter).toNat) := by
              calc
                targetE =
                    AccountAddress.ofUInt256 (auctionEndBeneficiaryWordState evmAfter) := by
                  simp [targetE, hBenefTarget]
                _ = AccountAddress.ofNat (auctionEndBeneficiaryWordState evmAfter).toNat := by
                  simpa [auctionEndBeneficiaryWordState] using
                    (accountAddress_masked_ofNat_toNat
                      (auctionEndBeneficiaryRawWordState evmAfter)).symm
                _ = EVM.address
                    (AccountAddress.ofNat (auctionEndBeneficiaryWordState evmAfter).toNat) := by
                  exact (evm_address_of_address_toNat
                    (AccountAddress.ofNat (auctionEndBeneficiaryWordState evmAfter).toNat)).symm
            have hValueTarget :
                auctionEndHighestBidWord evmAfter.accountMap evmAfter.executionEnv =
                  auctionEndHighestBidWordState evmAfter := by
              simpa [hAfterMapE, hAfterEnvE] using hHighE.symm
            have hValueEq :
                valueE = Int.ofNat (auctionEndHighestBidWordState evmAfter).toNat := by
              simpa [valueE, hValueTarget]
            have hcallS :
                callViaEVM fork evmAfter
                  (EVM.address
                    (AccountAddress.ofNat (auctionEndBeneficiaryWordState evmAfter).toNat))
                  (Int.ofNat (auctionEndHighestBidWordState evmAfter).toNat)
                  ByteArray.empty (z, evmSCall, out) := by
              simpa [evmSCall, hTargetEq, hValueEq] using hcallE
            cases z
            · have hbody :
                  ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm ∅
                    auctionEndTransition.body .reverted :=
                simpleAuctionAuctionEndBodyReverts_callFailure (hperm := hperm) evm evmSCall out
                  (by simpa [evm, initState] using hwv)
                  (by
                    simpa [evm, initState, auctionEndAuctionEndWord, auctionEndTimestampWord,
                      Stele.EVM.storageLoad, State.lookupAccount] using htimeLe)
                  hendedSState
                  (by simpa [evmAfter] using hcallS)
              have hrev : RDrev fork simpleAuctionBytecode (Sat256.ofUInt256 g)
                  (initState σ σ₀ (Sat256.ofUInt256 g) A I) :=
                simpleAuctionX_auctionEnd_afterCall_revert
                  (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
                  (g := Sat256.ofUInt256 g)
                  (rd := by simpa using rd743) houtsz
              exact hrev.reEquivExecutionRevert hcode hd hdec hbody
            · have hbody :
                  ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm ∅
                    auctionEndTransition.body
                    (.returned { contract := simpleAuctionContract, locals := auctionEndCallStore true out }
                      evmSCall none) :=
                simpleAuctionAuctionEndBodyReturns_callSuccess (hperm := hperm) evm evmSCall out
                  (by simpa [evm, initState] using hwv)
                  (by
                    simpa [evm, initState, auctionEndAuctionEndWord, auctionEndTimestampWord,
                      Stele.EVM.storageLoad, State.lookupAccount] using htimeLe)
                  hendedSState
                  (by simpa [evmAfter] using hcallS)
              have hret : RDret fork simpleAuctionBytecode (Sat256.ofUInt256 g)
                  (initState σ σ₀ (Sat256.ofUInt256 g) A I)
                  σ' ByteArray.empty A'.logSeries :=
                simpleAuctionX_auctionEnd_afterCall_return
                  (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
                  (g := Sat256.ofUInt256 g)
                  (rd := by simpa using rd743) houtsz
              exact hret.reEquivExecutionGen hcode hd hdec hbody
                (by rfl)
                (returnEquiv.fallthrough rfl rfl (by native_decide))
          · let evmSFail : EVM.State :=
              { evmAfter with
                substate := (Ethereum.EVM.callSubstate fork
                  evmAfter.accountMap (EVM.address
                    (AccountAddress.ofNat (auctionEndBeneficiaryWordState evmAfter).toNat))
                      evmAfter.substate) }
            have hHighE :
                auctionEndHighestBidWordState evmAfter =
                  auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I := by
              simpa [evmAfter, evm] using
                (auctionEndHighestBidWordState_afterEnded_init
                  (σ := σ) (σ₀ := σ₀) (A := A)
                  (I := I) (g := Sat256.ofUInt256 g))
            have hBalE :
                ((auctionEndAfterEndedMap σ I).get? I.codeOwner).elim ⟨0⟩
                    (fun x => x.balance) =
                  (evmAfter.accountMap.get? evmAfter.executionEnv.codeOwner |>.elim
                    ⟨0⟩ (·.balance)) := by
              simpa [evmAfter, evm] using
                (auctionEndEmittedState_balance_init
                  (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
                  (g := Sat256.ofUInt256 g))
            have hcall :
                callViaEVM fork evmAfter
                  (EVM.address
                    (AccountAddress.ofNat (auctionEndBeneficiaryWordState evmAfter).toNat))
                  (Int.ofNat (auctionEndHighestBidWordState evmAfter).toNat)
                  ByteArray.empty (false, evmSFail, ByteArray.empty) := by
              apply callViaEVM.callNotMade
              · rfl
              · rfl
              · rintro ⟨hvalueBal, _⟩
                have hvalueBal' :
                    auctionEndHighestBidWordState evmAfter ≤
                      (evmAfter.accountMap.get? evmAfter.executionEnv.codeOwner |>.elim
                        ⟨0⟩ (·.balance)) := by
                  rw [wordOfInt_ofNat_toNat] at hvalueBal
                  exact hvalueBal
                have hvalueBalE :
                    auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I ≤
                      (evmAfter.accountMap.get? evmAfter.executionEnv.codeOwner |>.elim
                        ⟨0⟩ (·.balance)) := by
                  simpa only [hHighE] using hvalueBal'
                exact hbalance (by simpa only [hBalE] using hvalueBalE)
            have hbody :
                ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm ∅
                  auctionEndTransition.body .reverted :=
              simpleAuctionAuctionEndBodyReverts_callFailure (hperm := hperm) evm evmSFail ByteArray.empty
                (by simpa [evm, initState] using hwv)
                (by
                  simpa [evm, initState, auctionEndAuctionEndWord, auctionEndTimestampWord,
                    Stele.EVM.storageLoad, State.lookupAccount] using htimeLe)
                hendedSState
                (by simpa [evmAfter] using hcall)
            exact (simpleAuctionX_auctionEnd_callInsufficientRevert (g := Sat256.ofUInt256 g)
                hperm hwv hreach htimeLe hendedZero hbalance hdepthLt)
              |>.reEquivExecutionRevert hcode hd hdec hbody
      · have hbody :
            ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm ∅
              auctionEndTransition.body .reverted :=
          simpleAuctionAuctionEndBodyReverts_ended evm
            (by simpa [evm, initState] using hwv)
            (by
              simpa [evm, initState, auctionEndAuctionEndWord, auctionEndTimestampWord,
                Stele.EVM.storageLoad, State.lookupAccount] using htimeLe)
            (by
              simpa [evm, initState, auctionEndEndedWordState, auctionEndEndedRawWordState,
                auctionEndEndedWord, Stele.EVM.storageLoad, State.lookupAccount] using hendedZero)
        exact (simpleAuctionX_auctionEnd_endedRevert (g := Sat256.ofUInt256 g) hwv hreach
            htimeLe hendedZero)
          |>.reEquivExecutionRevert hcode hd hdec hbody
  · have hbody :
        ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm ∅
          auctionEndTransition.body .reverted :=
      simpleAuctionAuctionEndBodyReverts_nonpayable
        (by simpa [evm, initState] using hwv)
    exact (simpleAuctionX_auctionEnd_nonpayable (g := Sat256.ofUInt256 g) hwv hreach)
      |>.reEquivExecutionRevert hcode hd hdec hbody

end SimpleAuction
