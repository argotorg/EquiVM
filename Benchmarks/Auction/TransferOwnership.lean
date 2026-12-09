import Benchmarks.Auction.OwnershipRoutine
import Benchmarks.Auction.AddressDecoder
import Benchmarks.Auction.AddressSource
import Benchmarks.Auction.ErrorMemory

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 100000

namespace Auction

theorem transferOwnershipBodySplit {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀)
    (s : SlotMap) (value : UInt256)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (ho : solcSourceWord evm₀.executionEnv = ownerWordOf s)
    (hc : value.toNat < EVM.addressModulus) (hz : value ≠ ⟨0⟩) :
    (evm₀.executionEnv.perm = true → ExecTransitionBody auctionConfig auctionContract
      (evm₀.setStorage s)
      ((∅ : Store).insert "newOwner" (.address (AccountAddress.ofNat value.toNat)))
      transferOwnershipTransition.body
      (.returned
        { contract := auctionContract
          locals := (∅ : Store).insert "newOwner" (.address (AccountAddress.ofNat value.toNat)) }
        (evm₀.setStorage (ownerSlots s value)) none)) ∧
      (evm₀.executionEnv.perm = false → ExecTransitionBody auctionConfig auctionContract
      (evm₀.setStorage s)
      ((∅ : Store).insert "newOwner" (.address (AccountAddress.ofNat value.toNat)))
      transferOwnershipTransition.body .staticViolation) := by
  let locals := (∅ : Store).insert "newOwner" (.address (AccountAddress.ofNat value.toNat))
  have hwv' : (evm₀.setStorage s).executionEnv.weiValue = ⟨0⟩ := by
    simpa only [setStorage_executionEnv] using hwv
  have hvalue : evalExpr? auctionConfig { contract := auctionContract, locals := locals }
      (evm₀.setStorage s) (.var "newOwner") =
        .ok (.address (AccountAddress.ofNat value.toNat)) := by
    simp [locals, evalExpr?, EvalResult.ofOption]
  have hassign := assignOwner hex s locals value (by simp [locals]) hc
  have hprefix {result : ExecResult}
      (htail : ExecBlock auctionConfig { contract := auctionContract, locals := locals }
        (evm₀.setStorage s) (transferOwnershipTransition.body.drop 3) result) :
      ExecBlock auctionConfig { contract := auctionContract, locals := locals }
        (evm₀.setStorage s) transferOwnershipTransition.body result := by
    apply ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv'))
    apply ExecBlock.consNormal (ExecStmt.requireTrue
      (evalOwnerEq_true (evm₀.setStorage s) _ (by simp [locals])
        (by rw [storage_setStorage hex, setStorage_executionEnv]; exact ho)))
    apply ExecBlock.consNormal (ExecStmt.requireTrue (evalAddressNeZero_true
      (by simp [locals, evalExpr?, EvalResult.ofOption])
      (fun h ↦ hz ((canonicalAddress_eq_zero_iff value hc).mp h))))
    exact htail
  constructor
  · intro hperm
    exact ExecFuncBody.execBlockOK (hprefix (assignStorageBlock hvalue hassign
      (by simpa only [setStorage_executionEnv] using hperm)))
  · intro hperm
    exact ExecFuncBody.execBlockStatic
      (hprefix (ExecBlock.consStatic (ExecStmt.assignStatic hvalue hassign
        (by simpa only [setStorage_executionEnv] using hperm))))

theorem transferOwnershipBody {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (value : UInt256)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (ho : solcSourceWord evm₀.executionEnv = ownerWordOf s)
    (hc : value.toNat < EVM.addressModulus) (hz : value ≠ ⟨0⟩)
    (hperm : evm₀.executionEnv.perm = true) :
    ExecTransitionBody auctionConfig auctionContract (evm₀.setStorage s)
      ((∅ : Store).insert "newOwner" (.address (AccountAddress.ofNat value.toNat)))
      transferOwnershipTransition.body
      (.returned
        { contract := auctionContract
          locals := (∅ : Store).insert "newOwner" (.address (AccountAddress.ofNat value.toNat)) }
        (evm₀.setStorage (ownerSlots s value)) none) :=
  (transferOwnershipBodySplit hex s value hwv ho hc hz).1 hperm

theorem transferOwnershipZeroBodyReverts (evm : EVM.State) (value : UInt256)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (ho : solcSourceWord evm.executionEnv = ownerWordOf evm.storage)
    (hz : value = ⟨0⟩) :
    ExecTransitionBody auctionConfig auctionContract evm
      ((∅ : Store).insert "newOwner" (.address (AccountAddress.ofNat value.toNat)))
      transferOwnershipTransition.body .reverted := by
  apply ExecFuncBody.execBlockRevert
  exact ((ABlock.start.requireStep (evalCallvalueEq_true hwv)).requireStep
    (evalOwnerEq_true evm _ (by simp) ho)).requireRevert
    (evalAddressNeZero_false (value := AccountAddress.ofNat value.toNat)
      (by simp [evalExpr?, EvalResult.ofOption]) (by rw [hz]; rfl))

theorem transferOwnershipNonzeroXSplit {I g s0 value ret R rdata σ k C}
    (h : RD auctionBytecode I g s0 ⟨2740⟩ (value :: ret :: R)
      solcFreePtrMem (UInt256.ofNat 3) rdata σ k C)
    (hc : value.toNat < EVM.addressModulus) (hz : value ≠ ⟨0⟩)
    (hret : (D_J auctionBytecode 0).contains ret = true) (hov : R.length + 14 ≤ 1024) :
    (I.perm = true ∧
      ∃ k' C', RD auctionBytecode I g s0 ret R solcFreePtrMem (UInt256.ofNat 3)
        rdata (sstoreAccountMap I.codeOwner σ ⟨151⟩
          (setAddressOffset0Word (solcSlotWord σ I ⟨151⟩) value)) k' C') ∨
      (I.perm = false ∧ RDstatic auctionBytecode g s0) := by
  have rd2841 := evm_run h with [
    jumpdest, push1 ⟨1⟩, push1 ⟨1⟩, push1 ⟨160⟩, shl, sub, dup2, and,
    push2 ⟨2841⟩, jumpiT (by
      change UInt256.land value solcAddrMask ≠ ⟨0⟩
      rw [solcAddrMask_clean hc]
      exact hz) (by jump_dest) ]
  have rd3574 := evm_run rd2841 with [
    jumpdest, push2 ⟨2850⟩, dup2, push2 ⟨3574⟩, jump (by jump_dest) ]
  refine permSplit_bind (transferOwnerRoutineSplit rd3574 (by jump_dest) (by evm_ov)) ?_
  rintro _ ⟨_, _, rd2850⟩
  exact ⟨_, _, evm_run rd2850 with [jumpdest, pop, jump hret]⟩

theorem transferOwnershipNonzeroX {I g s0 value ret R rdata σ k C}
    (h : RD auctionBytecode I g s0 ⟨2740⟩ (value :: ret :: R)
      solcFreePtrMem (UInt256.ofNat 3) rdata σ k C)
    (hperm : I.perm = true) (hc : value.toNat < EVM.addressModulus) (hz : value ≠ ⟨0⟩)
    (hret : (D_J auctionBytecode 0).contains ret = true) (hov : R.length + 14 ≤ 1024) :
    ∃ k' C', RD auctionBytecode I g s0 ret R solcFreePtrMem (UInt256.ofNat 3)
      rdata (sstoreAccountMap I.codeOwner σ ⟨151⟩
        (setAddressOffset0Word (solcSlotWord σ I ⟨151⟩) value)) k' C' :=
  permSplit_true hperm (transferOwnershipNonzeroXSplit h hc hz hret hov)

def zeroOwnerErrorFirst : UInt256 :=
  ⟨0x4f776e61626c653a206e6577206f776e657220697320746865207a65726f2061⟩

def zeroOwnerErrorSecond : UInt256 := UInt256.shiftLeft ⟨0x646472657373⟩ ⟨208⟩

theorem transferOwnershipZeroX {I g s0 value R rdata acc k C}
    (h : RD auctionBytecode I g s0 ⟨2740⟩ (value :: R)
      solcFreePtrMem (UInt256.ofNat 3) rdata acc k C)
    (hz : value = ⟨0⟩) (hov : R.length + 7 ≤ 1024) : RDrev auctionBytecode g s0 := by
  have rd2755 := evm_run h with [
    jumpdest, push1 ⟨1⟩, push1 ⟨1⟩, push1 ⟨160⟩, shl, sub, dup2, and,
    push2 ⟨2841⟩, jumpiNT (by rw [hz]; decide) ]
  have rd2758 := evm_run rd2755 with [
    push1 ⟨64⟩,
    raw mload 0 ⟨128⟩ (UInt256.ofNat 3) (by native_decide) mem_cost
      solcFreePtrMem_mload64 (by decide) (by evm_ov) ]
  have rd2762 := rd2758.pushConst ⟨4594637⟩ (width := 3) (op := .PUSH3)
    (by decide) (by native_decide) (by evm_ov)
  have rd2781 := evm_run rd2762 with [
    push1 ⟨229⟩, shl, dup2,
    raw mstore 6 (solcErrorStringMem0 solcFreePtrMem) (UInt256.ofNat 5)
      (by native_decide) mem_cost (by rfl) (by decide) (by evm_ov),
    push1 ⟨32⟩, push1 ⟨4⟩, dup3, add,
    raw mstore 3 (solcErrorStringMem1 solcFreePtrMem) (UInt256.ofNat 6)
      (by native_decide) mem_cost (by rfl) (by decide) (by evm_ov),
    push1 ⟨38⟩, push1 ⟨36⟩, dup3, add,
    raw mstore 3 (solcErrorStringMem2 ⟨38⟩ solcFreePtrMem) (UInt256.ofNat 7)
      (by native_decide) mem_cost (by rfl) (by decide) (by evm_ov) ]
  have rd2814 := rd2781.pushConst zeroOwnerErrorFirst (width := 32) (op := .PUSH32)
    (by decide) (by native_decide) (by evm_ov)
  have rd2819 := evm_run rd2814 with [
    push1 ⟨68⟩, dup3, add,
    raw mstore 3 (solcErrorStringMem3 ⟨38⟩ zeroOwnerErrorFirst solcFreePtrMem)
      (UInt256.ofNat 8) (by native_decide) mem_cost (by rfl) (by decide) (by evm_ov) ]
  have rd2826 := rd2819.pushConst ⟨0x646472657373⟩ (width := 6) (op := .PUSH6)
    (by decide) (by native_decide) (by evm_ov)
  have rd994 := evm_run rd2826 with [
    push1 ⟨208⟩, shl, push1 ⟨100⟩, dup3, add,
    raw mstore 3 (errorStringMem4 ⟨38⟩ zeroOwnerErrorFirst zeroOwnerErrorSecond solcFreePtrMem)
      (UInt256.ofNat 9) (by native_decide) mem_cost (by rfl) (by decide) (by evm_ov),
    push1 ⟨132⟩, add, push2 ⟨994⟩, jump (by jump_dest) ]
  exact evm_run rd994 with [
    jumpdest, push1 ⟨64⟩,
    raw mload 0 ⟨128⟩ (UInt256.ofNat 9) (by native_decide) mem_cost
      (errorStringMem4_mload64 ⟨38⟩ zeroOwnerErrorFirst zeroOwnerErrorSecond
        solcFreePtrMem_size solcFreePtrMem_read64) (by decide) (by evm_ov),
    dup1, swap2, sub, swap1, raw rev 0 (by native_decide) mem_cost (by evm_ov) ]

theorem transferOwnershipBodyCore {σ σ₀ A I} {g : UInt256}
    (hcode : I.code = auctionBytecode) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I (entryBytes 19))
    (hreach : EntryReached 19 σ σ₀ A I g)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor auctionConfig auctionContract σ σ₀ g A I := by
  obtain ⟨acc, hacc⟩ := Option.ne_none_iff_exists'.1 hexists
  have hex := codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hself := setStorage_initState_self (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  by_cases hwv : I.weiValue = ⟨0⟩
  · have hd := dispatchEntry 19 hsel
    have hsz := calldata_size_ge_of_selIs I (entryBytes 19) (entryBytes_size 19) hsel
    obtain ⟨_, _, rd921⟩ := hreach
    obtain ⟨_, _, rd934⟩ := entryGuardZero 19 (by decide) rd921 hwv
    have rd5495 := evm_run rd934 with [
      push2 ⟨413⟩, push2 ⟨947⟩, calldatasize, push1 ⟨4⟩, push2 ⟨5495⟩, jump (by jump_dest) ]
    by_cases hlen : 36 ≤ I.calldata.size
    · by_cases hhi : I.calldata.size < 2 ^ 255 + 4
      · by_cases hc : (calldataWord I.calldata 4).toNat < EVM.addressModulus
        · have hdec : auctionConfig.externalABI.decodeCalldata?
              (transferOwnershipTransition.params.map Param.name)
              (transitionSignature transferOwnershipTransition).paramTypes I.calldata =
                some ((∅ : Store).insert "newOwner"
                  (.address (AccountAddress.ofNat (calldataWord I.calldata 4).toNat))) :=
            decodeCalldata_address_ok hlen hhi hc
          obtain ⟨_, _, rd947⟩ := decodeAddressOk rd5495 hlen hhi hsize hc
            (by jump_dest) (by evm_ov)
          have rd2698 := evm_run rd947 with [jumpdest, push2 ⟨2698⟩, jump (by jump_dest)]
          by_cases ho : solcSourceWord I = ownerWord σ I
          · have hoS : solcSourceWord I = ownerWordOf acc.storage := by
              rw [← ownerWord_of_get? hacc]; exact ho
            obtain ⟨_, _, rd2740⟩ := ownerAllowed 6 rd2698 ho (by evm_ov)
            by_cases hz : calldataWord I.calldata 4 = ⟨0⟩
            · have hbody := transferOwnershipZeroBodyReverts
                (initState σ σ₀ (Sat256.ofUInt256 g) A I)
                (calldataWord I.calldata 4) hwv
                (by rw [ownerWordOf_initState]; exact ho) hz
              exact (transferOwnershipZeroX rd2740 hz (by evm_ov)).reEquivExecutionRevert
                hcode hd hdec hbody
            · rcases transferOwnershipNonzeroXSplit rd2740 hc hz
                (by jump_dest) (by evm_ov) with
                ⟨_hperm, _, _, rd413⟩ | ⟨hperm, hstatic⟩
              swap
              · have hs := (transferOwnershipBodySplit hex acc.storage
                  (calldataWord I.calldata 4) hwv hoS hc hz).2 hperm
                rw [hself] at hs
                exact hstatic.reEquivStaticHalt hcode hd hdec hs
              have hbody := transferOwnershipBody (hperm := _hperm) hex acc.storage
                (calldataWord I.calldata 4) hwv hoS hc hz
              rw [hself] at hbody
              exact (auctionStop rd413 (by evm_ov)).reEquivExecutionGen
                hcode hd hdec hbody
                (by rw [sstoreAccountMap_of_get? hacc, setStorage_initState_accountMap hacc,
                  solcSlotWord_of_get? hacc]; rfl)
                (.fallthrough rfl rfl (by native_decide))
          · have hbody : ExecTransitionBody auctionConfig auctionContract
                (initState σ σ₀ (Sat256.ofUInt256 g) A I)
                ((∅ : Store).insert "newOwner"
                  (.address (AccountAddress.ofNat (calldataWord I.calldata 4).toNat)))
                transferOwnershipTransition.body .reverted := by
              apply ownerBodyReverts _ _ _ hwv
              · rw [ownerWordOf_initState]; exact ho
              · simp
            exact (ownerDenied 6 rd2698 ho (by evm_ov)).reEquivExecutionRevert
              hcode hd hdec hbody
        · have hdec : auctionConfig.externalABI.decodeCalldata?
              (transferOwnershipTransition.params.map Param.name)
              (transitionSignature transferOwnershipTransition).paramTypes I.calldata = none :=
            decodeCalldata_address_none_noncanon hlen hhi hc
          exact (decodeAddressFailNoncanonical rd5495 hlen hhi hsize hc
            (by evm_ov)).reEquivDecodingFailed hcode hd hdec
      · have hdec : auctionConfig.externalABI.decodeCalldata?
            (transferOwnershipTransition.params.map Param.name)
            (transitionSignature transferOwnershipTransition).paramTypes I.calldata = none :=
          decodeCalldata_address_none_huge (by omega)
        exact (calldataHeadFail rd5495 addressHeadWf
          (solcDecodeLenCheckHuge_4_32 (by omega) hsize) (by evm_ov)).reEquivDecodingFailed
          hcode hd hdec
    · have hdec : auctionConfig.externalABI.decodeCalldata?
          (transferOwnershipTransition.params.map Param.name)
          (transitionSignature transferOwnershipTransition).paramTypes I.calldata = none :=
        decodeCalldata_address_none_short hsz (by omega)
      exact (calldataHeadFail rd5495 addressHeadWf
        (solcDecodeLenCheckShort_4_32 hsz (by omega) hsize) (by evm_ov)).reEquivDecodingFailed
        hcode hd hdec
  · exact entryNonpayableRevert 19 (by decide) hcode hsel hreach hwv

end Auction
