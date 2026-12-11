import Examples.SimpleAuction.Storage
import Reasoning.SteleBody

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace SimpleAuction

def highestBidWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨3⟩ ⟨0⟩)

theorem simpleAuctionHighestBidBodyReturns (evm : EVM.State) (locals : Store)
    (h : evm.executionEnv.weiValue = ⟨0⟩)
    (hlocals : locals.get? "highestBid" = none) :
    ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract evm locals highestBidGetter.body
      (.returned { contract := simpleAuctionContract, locals := locals } evm
        (some [(.int (Int.ofNat
          (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨3⟩).toNat))])) := by
  exact ExecFuncBody.execBlockRet <|
    (ABlock.start.requireStep (evalCallvalueEq_true h)).returns (by
      have her : evalStorageRef simpleAuctionConfig
          { contract := simpleAuctionContract, locals := locals } evm highestBidRef =
          .ok { base := "highestBid", steps := [] } := by
        simp [evalStorageRef, evalStorageRefSteps, highestBidRef, EvalResult.bind, pure, bind]
      have hty : storageTypeAt? simpleAuctionContract.storage
          ({ base := "highestBid", steps := [] } : EvaledStorageRef) =
          some (.elem (.int uint256Int)) := by
        decide
      rw [evalExpr_storage_scalar (hbackend := rfl) (t := .int uint256Int) (hbase := hlocals) (her := her)
        (hty := hty) (hloc := simpleAuctionConfig_storage_highestBid)]
      erw [storageLocLoad_uint256])

theorem simpleAuctionX_highestBid_callvalue_ne {σ σ₀ A I} {g : Sat256}
    (hreach : ∃ k C, RD fork simpleAuctionBytecode I g (initState σ σ₀ g A I) ⟨305⟩
      [simpleAuctionSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hwv : I.weiValue ≠ ⟨0⟩) :
    RDrev fork simpleAuctionBytecode g (initState σ σ₀ g A I) := by
  obtain ⟨_, _, rd305⟩ := hreach
  exact evm_run rd305 with [
    jumpdest, callvalue, dup1, iszero, push2 ⟨316⟩,
    jumpiNT (isZero_eq_zero_of_ne hwv),
    raw revertStub (by decide) (by decide) (by decide) (by evm_ov) ]

theorem simpleAuctionX_highestBid {σ σ₀ A I} {g : Sat256}
    (hreach : ∃ k C, RD fork simpleAuctionBytecode I g (initState σ σ₀ g A I) ⟨305⟩
      [simpleAuctionSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hwv : I.weiValue = ⟨0⟩) :
    RDret fork simpleAuctionBytecode g (initState σ σ₀ g A I) σ
      (UInt256.toByteArray (highestBidWord σ I)) := by
  obtain ⟨_, _, rd305⟩ := hreach
  have rd323 := evm_run rd305 with [
    jumpdest, callvalue, dup1, iszero, push2 ⟨316⟩,
    jumpiT (by rw [hwv]; decide) (by jump_dest),
    jumpdest, pop, push2 ⟨260⟩, push1 ⟨3⟩ ]
  obtain ⟨_, _, rd324⟩ := rd323.sload (by decide) (by evm_ov)
  have rd260 := evm_run rd324 with [
    dup2, jump (by jump_dest) ]
  have rd194 := evm_run rd260 with [
    jumpdest, push1 ⟨64⟩,
    raw mload 0 ⟨128⟩ (UInt256.ofNat 3) (by decide)
      mem_cost
      solcFreePtrMem_mload64
      (by decide) (by evm_ov),
    swap1, dup2,
    raw mstore 6 (solcReturnMem (highestBidWord σ I)) (UInt256.ofNat 5) (by decide)
      mem_cost
      (by rw [show (⟨128⟩ : UInt256).toNat = 128 from by decide]; rfl)
      (by decide) (by evm_ov),
    push1 ⟨32⟩, add, push2 ⟨194⟩, jump (by jump_dest) ]
  exact evm_run rd194 with [
    jumpdest, push1 ⟨64⟩,
    raw mload 0 ⟨128⟩ (UInt256.ofNat 5) (by decide)
      mem_cost
      (solcReturnMem_mload64 (highestBidWord σ I))
      (by decide) (by evm_ov),
    dup1, swap2, sub, swap1,
    raw ret 0 (UInt256.toByteArray (highestBidWord σ I)) (by decide)
      mem_cost
      (by
        rw [show (⟨128⟩ : UInt256).toNat = 128 from by decide,
          show (UInt256.sub ((⟨32⟩ : UInt256) + ⟨128⟩) ⟨128⟩).toNat = 32 from by decide,
          solcReturnMem_read128])
      (by evm_ov) ]

theorem simpleAuctionHighestBidSelector_size {I : ExecutionEnv}
    (hsel : ((⟨#[0xd5, 0x7b, 0xde, 0x79]⟩ : ByteArray) == I.calldata.extract 0 4) =
      true) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (⟨#[0xd5, 0x7b, 0xde, 0x79]⟩ : ByteArray).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem simpleAuctionDispatch_highestBid {cd : ByteArray}
    (hsel : ((⟨#[0xd5, 0x7b, 0xde, 0x79]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg simpleAuctionContract cd = some highestBidGetter := by
  have hcd : cd.extract 0 4 = (⟨#[0xd5, 0x7b, 0xde, 0x79]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  refine dispatchMsg_eq_some_of_split
    (pre := [bidTransition, withdrawTransition, auctionEndTransition, beneficiaryGetter,
      auctionEndTimeGetter, highestBidderGetter])
    (post := []) rfl rfl ?_ (by rw [selectorOf, simpleAuctionHighestBidSelectorBytes]; exact hsel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [selectorOf, simpleAuctionBidSelectorBytes, hcd]; decide
  · rw [selectorOf, simpleAuctionWithdrawSelectorBytes, hcd]; decide
  · rw [selectorOf, simpleAuctionAuctionEndSelectorBytes, hcd]; decide
  · rw [selectorOf, simpleAuctionBeneficiarySelectorBytes, hcd]; decide
  · rw [selectorOf, simpleAuctionAuctionEndTimeSelectorBytes, hcd]; decide
  · rw [selectorOf, simpleAuctionHighestBidderSelectorBytes, hcd]; decide

theorem simpleAuctionDecode_highestBid {I : ExecutionEnv} (hsz : 4 ≤ I.calldata.size) :
    decodeCalldata (highestBidGetter.params.map Param.name)
      (transitionSignature highestBidGetter).paramTypes I.calldata = some ∅ := by
  show decodeCalldata [] [] I.calldata = some ∅
  exact decodeCalldata_empty_ok hsz

theorem simpleAuctionHighestBidBody {σ σ₀ A I}
    {g : UInt256}
    (hcode : I.code = simpleAuctionBytecode) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I ⟨#[0xd5, 0x7b, 0xde, 0x79]⟩)
    (hreach : ∃ k C, RD fork simpleAuctionBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨305⟩
      [simpleAuctionSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      σ k C) :
    runtimeRefinementFor fork simpleAuctionConfig simpleAuctionContract
      σ σ₀ g A I := by
  have hsel' : ((⟨#[0xd5, 0x7b, 0xde, 0x79]⟩ : ByteArray) == I.calldata.extract 0 4) =
      true := by
    simpa [selIs] using hsel
  have hsz := simpleAuctionHighestBidSelector_size hsel'
  have hd := simpleAuctionDispatch_highestBid (cd := I.calldata) hsel'
  have hdec := simpleAuctionDecode_highestBid (I := I) hsz
  by_cases hwv : I.weiValue = ⟨0⟩
  · have hbody :
        ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract
          (initState σ σ₀ (Sat256.ofUInt256 g) A I) ∅
          highestBidGetter.body
          (.returned { contract := simpleAuctionContract, locals := ∅ }
            (initState σ σ₀ (Sat256.ofUInt256 g) A I)
            (some [(.int (Int.ofNat (highestBidWord σ I).toNat))])) := by
      simpa [highestBidWord, initState, Stele.EVM.storageLoad, State.lookupAccount] using!
        simpleAuctionHighestBidBodyReturns
          (initState σ σ₀ (Sat256.ofUInt256 g) A I) ∅
          (by simp only [initState]; exact hwv) (by simp)
    exact (simpleAuctionX_highestBid (g := Sat256.ofUInt256 g) hreach hwv)
      |>.reEquivExecutionGen hcode hd hdec hbody (by rfl)
        (returnEquiv_of_encode (uint256ReturnEncoding (highestBidWord σ I)))
  · have hbody :
        ExecTransitionBody fork simpleAuctionConfig simpleAuctionContract
          (initState σ σ₀ (Sat256.ofUInt256 g) A I) ∅
          highestBidGetter.body .reverted :=
      bodyReverts_nonPayable (by simp only [initState]; exact hwv)
    exact (simpleAuctionX_highestBid_callvalue_ne (g := Sat256.ofUInt256 g) hreach hwv)
      |>.reEquivExecutionRevert hcode hd hdec hbody

end SimpleAuction
