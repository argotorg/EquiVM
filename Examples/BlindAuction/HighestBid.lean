import Examples.BlindAuction.Storage
import Reasoning.SteleBody

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace BlindAuction

/-! ## `highestBid()` getter -/

def highestBidWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨6⟩ ⟨0⟩)

theorem blindAuctionHighestBidBodyReturns (evm : EVM.State) (locals : Store)
    (h : evm.executionEnv.weiValue = ⟨0⟩)
    (hlocals : locals.get? "highestBid" = none) :
    ExecTransitionBody fork blindAuctionConfig blindAuctionContract evm locals highestBidGetter.body
      (.returned { contract := blindAuctionContract, locals := locals } evm
        (some [(.int (Int.ofNat
          (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨6⟩).toNat))])) := by
  exact ExecFuncBody.execBlockRet <|
    (ABlock.start.requireStep (evalCallvalueEq_true h)).returns (by
      have her : evalStorageRef blindAuctionConfig
          { contract := blindAuctionContract, locals := locals } evm highestBidRef =
          .ok { base := "highestBid", steps := [] } := by
        simp [evalStorageRef, evalStorageRefSteps, highestBidRef, EvalResult.bind, pure, bind]
      have hty : storageTypeAt? blindAuctionContract.storage
          ({ base := "highestBid", steps := [] } : EvaledStorageRef) =
          some (.elem (.int uint256Int)) := by
        decide
      erw [evalExpr_storage_scalar (hbackend := rfl) (t := .int uint256Int) (hbase := hlocals) (her := her)
        (hty := hty) (hloc := blindAuctionConfig_storage_highestBid),
        storageLocLoad_uint256])

theorem blindAuctionX_highestBid {σ σ₀ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨489⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDret fork blindAuctionBytecode g (initState σ σ₀ g A I) σ
      (UInt256.toByteArray (highestBidWord σ I)) := by
  obtain ⟨_, _, rd489⟩ := hreach
  have rd507 := evm_run rd489 with [
    jumpdest, callvalue, dup1, iszero, push2 ⟨500⟩,
    jumpiT (by rw [hwv]; decide) (by jump_dest),
    jumpdest, pop, push2 ⟨373⟩, push1 ⟨6⟩ ]
  obtain ⟨_, _, rd508₀⟩ := rd507.sload (by decide) (by evm_ov)
  obtain ⟨_, _, rd508⟩ :
      ∃ k C, RD fork blindAuctionBytecode I g (initState σ σ₀ g A I) ⟨508⟩
        [highestBidWord σ I, ⟨373⟩, blindAuctionSelWord I] solcFreePtrMem
        (UInt256.ofNat 3) ByteArray.empty σ k C := by
    exact ⟨_, _, by simpa [highestBidWord, initState] using! rd508₀⟩
  have rd373 := evm_run rd508 with [
    dup2, jump (by jump_dest) ]
  obtain ⟨_, _, rd206⟩ := blindAuctionRoutineEncodeWord373
    (val := highestBidWord σ I) (ret := ⟨373⟩) (R := [blindAuctionSelWord I])
    rd373 (by simp only [List.length_singleton]; omega)
  exact blindAuctionReturnOneWord206 (R := [⟨373⟩, blindAuctionSelWord I]) rd206
    (by simp only [List.length_cons, List.length_nil]; omega)

theorem blindAuctionX_highestBid_nonpayable {σ σ₀ A I} {g : Sat256}
    (hwv : I.weiValue ≠ ⟨0⟩)
    (hreach : ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨489⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork blindAuctionBytecode g (initState σ σ₀ g A I) := by
  obtain ⟨_, _, rd489⟩ := hreach
  have rd497 := evm_run rd489 with [
    jumpdest, callvalue, dup1, iszero, push2 ⟨500⟩,
    jumpiNT (isZero_eq_zero_of_ne hwv)]
  exact rd497.revertStub (by decide) (by decide) (by decide)
    (by simp only [List.length_cons, List.length_nil]; omega)

theorem blindAuctionHighestBidSelector_size {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0xd5, 0x7b, 0xde, 0x79]⟩) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (⟨#[0xd5, 0x7b, 0xde, 0x79]⟩ : ByteArray).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem blindAuctionDispatch_highestBid {cd : ByteArray}
    (hsel : ((⟨#[0xd5, 0x7b, 0xde, 0x79]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg blindAuctionContract cd = some highestBidGetter := by
  have hcd : cd.extract 0 4 = (⟨#[0xd5, 0x7b, 0xde, 0x79]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  refine dispatchMsg_eq_some_of_split
    (pre := [bidTransition, revealTransition, withdrawTransition, auctionEndTransition,
      beneficiaryGetter, biddingEndGetter, revealEndGetter, endedGetter, highestBidderGetter])
    (post := [bidsGetter])
    rfl rfl ?_ (by rw [selectorOf, blindAuctionHighestBidSelectorBytes]; exact hsel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [selectorOf, blindAuctionBidSelectorBytes, hcd]; decide
  · rw [selectorOf, blindAuctionRevealSelectorBytes, hcd]; decide
  · rw [selectorOf, blindAuctionWithdrawSelectorBytes, hcd]; decide
  · rw [selectorOf, blindAuctionAuctionEndSelectorBytes, hcd]; decide
  · rw [selectorOf, blindAuctionBeneficiarySelectorBytes, hcd]; decide
  · rw [selectorOf, blindAuctionBiddingEndSelectorBytes, hcd]; decide
  · rw [selectorOf, blindAuctionRevealEndSelectorBytes, hcd]; decide
  · rw [selectorOf, blindAuctionEndedSelectorBytes, hcd]; decide
  · rw [selectorOf, blindAuctionHighestBidderSelectorBytes, hcd]; decide

theorem blindAuctionDecode_highestBid {I : ExecutionEnv} (hsz : 4 ≤ I.calldata.size) :
    decodeCalldata (highestBidGetter.params.map Param.name)
      (transitionSignature highestBidGetter).paramTypes I.calldata = some ∅ := by
  show decodeCalldata [] [] I.calldata = some ∅
  exact decodeCalldata_empty_ok hsz

/-- `highestBid()` getter body (pc 489) refines its transition. -/
theorem blindAuctionHighestBidBodyCore {σ σ₀ A I}
    {g : UInt256}
    (hcode : I.code = blindAuctionBytecode) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I ⟨#[0xd5, 0x7b, 0xde, 0x79]⟩)
    (hreach : ∃ k C, RD fork blindAuctionBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨489⟩
      [blindAuctionSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ
      k C) :
    runtimeRefinementFor fork blindAuctionConfig blindAuctionContract
      σ σ₀ g A I := by
  have _hsize : I.calldata.size < UInt256.size := hsize

  have hsz := blindAuctionHighestBidSelector_size hsel
  have hd := blindAuctionDispatch_highestBid (cd := I.calldata) hsel
  have hdec := blindAuctionDecode_highestBid (I := I) hsz
  by_cases hwv : I.weiValue = ⟨0⟩
  · have hbody :
        ExecTransitionBody fork blindAuctionConfig blindAuctionContract
          (initState σ σ₀ (Sat256.ofUInt256 g) A I) ∅
          highestBidGetter.body
          (.returned { contract := blindAuctionContract, locals := ∅ }
            (initState σ σ₀ (Sat256.ofUInt256 g) A I)
            (some [(.int (Int.ofNat (highestBidWord σ I).toNat))])) := by
      simpa [highestBidWord, initState, Stele.EVM.storageLoad, State.lookupAccount] using!
        blindAuctionHighestBidBodyReturns
          (initState σ σ₀ (Sat256.ofUInt256 g) A I) ∅
          (by simp only [initState]; exact hwv) (by simp)
    exact (blindAuctionX_highestBid (g := Sat256.ofUInt256 g) hwv hreach)
      |>.reEquivExecutionGen hcode hd hdec hbody (by rfl)
        (returnEquiv_of_encode (uint256ReturnEncoding (highestBidWord σ I)))
  · have hbody :
        ExecTransitionBody fork blindAuctionConfig blindAuctionContract
          (initState σ σ₀ (Sat256.ofUInt256 g) A I) ∅
          highestBidGetter.body .reverted := by
      simpa [highestBidGetter, initState] using
        (bodyReverts_nonPayable (cfg := blindAuctionConfig) (contract := blindAuctionContract)
          (evm := initState σ σ₀ (Sat256.ofUInt256 g) A I)
          (locals := (∅ : Store))
          (rest := [.return [(.storage highestBidRef)]])
          (by simp only [initState]; exact hwv))
    exact (blindAuctionX_highestBid_nonpayable (g := Sat256.ofUInt256 g) hwv hreach)
      |>.reEquivExecutionRevert hcode hd hdec hbody

end BlindAuction
