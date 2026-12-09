import Benchmarks.Auction.SetterSource
import Benchmarks.Auction.Uint256Setter

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 100000

namespace Auction

theorem setReservePriceBodySplit {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (value : UInt256)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (ho : solcSourceWord evm₀.executionEnv = ownerWordOf s) :
    (evm₀.executionEnv.perm = true → ExecTransitionBody auctionConfig auctionContract
      (evm₀.setStorage s)
      ((∅ : Store).insert "_reservePrice" (.int (Int.ofNat value.toNat)))
      setReservePriceTransition.body
      (.returned
        { contract := auctionContract
          locals := (∅ : Store).insert "_reservePrice" (.int (Int.ofNat value.toNat)) }
        (evm₀.setStorage (s.store ⟨204⟩ value)) none)) ∧
      (evm₀.executionEnv.perm = false → ExecTransitionBody auctionConfig auctionContract
      (evm₀.setStorage s)
      ((∅ : Store).insert "_reservePrice" (.int (Int.ofNat value.toNat)))
      setReservePriceTransition.body .staticViolation) := by
  exact ownerSetUint256Split hex s _ "reservePrice" "_reservePrice" ⟨204⟩ value hwv ho
    (by simp) (by simp) (by simp) (by native_decide) rfl

theorem setReservePriceBody {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (value : UInt256)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (ho : solcSourceWord evm₀.executionEnv = ownerWordOf s)
    (hperm : evm₀.executionEnv.perm = true) :
    ExecTransitionBody auctionConfig auctionContract
      (evm₀.setStorage s)
      ((∅ : Store).insert "_reservePrice" (.int (Int.ofNat value.toNat)))
      setReservePriceTransition.body
      (.returned
        { contract := auctionContract
          locals := (∅ : Store).insert "_reservePrice" (.int (Int.ofNat value.toNat)) }
        (evm₀.setStorage (s.store ⟨204⟩ value)) none) :=
  (setReservePriceBodySplit hex s value hwv ho).1 hperm

theorem setReservePriceBodyCore {σ σ₀ A I} {g : UInt256}
    (hcode : I.code = auctionBytecode) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I (entryBytes 15))
    (hreach : EntryReached 15 σ σ₀ A I g)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor auctionConfig auctionContract
      σ σ₀ g A I := by
  obtain ⟨acc, hacc⟩ := Option.ne_none_iff_exists'.1 hexists
  have hex := codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hself := setStorage_initState_self (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  by_cases hwv : I.weiValue = ⟨0⟩
  · have hd := dispatchEntry 15 hsel
    have hsz := calldata_size_ge_of_selIs I (entryBytes 15) (entryBytes_size 7) hsel
    obtain ⟨_, _, rd828⟩ := hreach
    obtain ⟨_, _, rd841⟩ := entryGuardZero 15 (by decide) rd828 hwv
    obtain ⟨_, _, rd5357⟩ := setterToDecoder 1 rd841 (by evm_ov)
    by_cases hlen : 36 ≤ I.calldata.size
    · by_cases hhi : I.calldata.size < 2 ^ 255 + 4
      · have hdec : auctionConfig.externalABI.decodeCalldata?
            (setReservePriceTransition.params.map Param.name)
            (transitionSignature setReservePriceTransition).paramTypes I.calldata =
              some ((∅ : Store).insert "_reservePrice"
                (.int (Int.ofNat (calldataWord I.calldata 4).toNat))) :=
          decodeCalldata_uint256_ok hlen hhi
        obtain ⟨_, _, rd854⟩ := decodeUint256Ok rd5357 hlen hhi hsize
          (by native_decide) (by evm_ov)
        obtain ⟨_, _, rd2478⟩ := setterFromDecoder 1 rd854 (by evm_ov)
        by_cases ho : solcSourceWord I = ownerWord σ I
        · obtain ⟨_, _, rd2520⟩ := ownerAllowed 5 rd2478 ho (by evm_ov)
          have hoS : solcSourceWord I = ownerWordOf acc.storage := by
            rw [← ownerWord_of_get? hacc]; exact ho
          rcases setterStoreEventSplit 1 rd2520
            (by jump_dest) (by evm_ov) with
            ⟨hperm, _, _, rd413⟩ | ⟨hperm, hstatic⟩
          swap
          · have hs := (setReservePriceBodySplit hex acc.storage (calldataWord I.calldata 4) hwv hoS).2
              hperm
            rw [hself] at hs
            exact hstatic.reEquivStaticHalt hcode hd hdec hs
          have hbody := setReservePriceBody (hperm := hperm) hex acc.storage
            (calldataWord I.calldata 4) hwv hoS
          rw [hself] at hbody
          exact (auctionStop rd413 (by evm_ov)).reEquivExecutionGen
            hcode hd hdec hbody
            (by rw [sstoreAccountMap_of_get? hacc, setStorage_initState_accountMap hacc]; rfl)
            (.fallthrough rfl rfl (by native_decide))
        · have hbody : ExecTransitionBody auctionConfig auctionContract
              (initState σ σ₀ (Sat256.ofUInt256 g) A I)
              ((∅ : Store).insert "_reservePrice"
                (.int (Int.ofNat (calldataWord I.calldata 4).toNat)))
              setReservePriceTransition.body .reverted := by
            apply ownerBodyReverts _ _ _ hwv
            · rw [ownerWordOf_initState]; exact ho
            · simp
          exact (ownerDenied 5 rd2478 ho (by evm_ov)).reEquivExecutionRevert
            hcode hd hdec hbody
      · have hdec : auctionConfig.externalABI.decodeCalldata?
            (setReservePriceTransition.params.map Param.name)
            (transitionSignature setReservePriceTransition).paramTypes I.calldata = none :=
          decodeCalldata_uint256_none_huge (by omega)
        exact (decodeUint256Fail rd5357
          (solcDecodeLenCheckHuge_4_32 (by omega) hsize) (by evm_ov)).reEquivDecodingFailed
          hcode hd hdec
    · have hdec : auctionConfig.externalABI.decodeCalldata?
          (setReservePriceTransition.params.map Param.name)
          (transitionSignature setReservePriceTransition).paramTypes I.calldata = none :=
        decodeCalldata_uint256_none_short (by omega)
      exact (decodeUint256Fail rd5357
        (solcDecodeLenCheckShort_4_32 hsz (by omega) hsize) (by evm_ov)).reEquivDecodingFailed
        hcode hd hdec
  · exact entryNonpayableRevert 15 (by decide) hcode hsel hreach hwv

end Auction
