import Benchmarks.Auction.SetterSource
import Benchmarks.Auction.Uint256Setter

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 100000

namespace Auction

theorem setTimeBufferBodySplit {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (value : UInt256)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (ho : solcSourceWord evm₀.executionEnv = ownerWordOf s) :
    (evm₀.executionEnv.perm = true → ExecTransitionBody auctionConfig auctionContract
      (evm₀.setStorage s)
      ((∅ : Store).insert "_timeBuffer" (.int (Int.ofNat value.toNat)))
      setTimeBufferTransition.body
      (.returned
        { contract := auctionContract
          locals := (∅ : Store).insert "_timeBuffer" (.int (Int.ofNat value.toNat)) }
        (evm₀.setStorage (s.store ⟨203⟩ value)) none)) ∧
      (evm₀.executionEnv.perm = false → ExecTransitionBody auctionConfig auctionContract
      (evm₀.setStorage s)
      ((∅ : Store).insert "_timeBuffer" (.int (Int.ofNat value.toNat)))
      setTimeBufferTransition.body .staticViolation) := by
  exact ownerSetUint256Split hex s _ "timeBuffer" "_timeBuffer" ⟨203⟩ value hwv ho
    (by simp) (by simp) (by simp) (by native_decide) rfl

theorem setTimeBufferBody {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (value : UInt256)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (ho : solcSourceWord evm₀.executionEnv = ownerWordOf s)
    (hperm : evm₀.executionEnv.perm = true) :
    ExecTransitionBody auctionConfig auctionContract
      (evm₀.setStorage s)
      ((∅ : Store).insert "_timeBuffer" (.int (Int.ofNat value.toNat)))
      setTimeBufferTransition.body
      (.returned
        { contract := auctionContract
          locals := (∅ : Store).insert "_timeBuffer" (.int (Int.ofNat value.toNat)) }
        (evm₀.setStorage (s.store ⟨203⟩ value)) none) :=
  (setTimeBufferBodySplit hex s value hwv ho).1 hperm

theorem setTimeBufferBodyCore {σ σ₀ A I} {g : UInt256}
    (hcode : I.code = auctionBytecode) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I (entryBytes 7))
    (hreach : EntryReached 7 σ σ₀ A I g)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor auctionConfig auctionContract
      σ σ₀ g A I := by
  obtain ⟨acc, hacc⟩ := Option.ne_none_iff_exists'.1 hexists
  have hex := codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hself := setStorage_initState_self (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  by_cases hwv : I.weiValue = ⟨0⟩
  · have hd := dispatchEntry 7 hsel
    have hsz := calldata_size_ge_of_selIs I (entryBytes 7) (entryBytes_size 7) hsel
    obtain ⟨_, _, rd519⟩ := hreach
    obtain ⟨_, _, rd532⟩ := entryGuardZero 7 (by decide) rd519 hwv
    obtain ⟨_, _, rd5357⟩ := setterToDecoder 0 rd532 (by evm_ov)
    by_cases hlen : 36 ≤ I.calldata.size
    · by_cases hhi : I.calldata.size < 2 ^ 255 + 4
      · have hdec : auctionConfig.externalABI.decodeCalldata?
            (setTimeBufferTransition.params.map Param.name)
            (transitionSignature setTimeBufferTransition).paramTypes I.calldata =
              some ((∅ : Store).insert "_timeBuffer"
                (.int (Int.ofNat (calldataWord I.calldata 4).toNat))) :=
          decodeCalldata_uint256_ok hlen hhi
        obtain ⟨_, _, rd545⟩ := decodeUint256Ok rd5357 hlen hhi hsize
          (by native_decide) (by evm_ov)
        obtain ⟨_, _, rd1934⟩ := setterFromDecoder 0 rd545 (by evm_ov)
        by_cases ho : solcSourceWord I = ownerWord σ I
        · obtain ⟨_, _, rd1976⟩ := ownerAllowed 2 rd1934 ho (by evm_ov)
          have hoS : solcSourceWord I = ownerWordOf acc.storage := by
            rw [← ownerWord_of_get? hacc]; exact ho
          rcases setterStoreEventSplit 0 rd1976
            (by jump_dest) (by evm_ov) with
            ⟨hperm, _, _, rd413⟩ | ⟨hperm, hstatic⟩
          swap
          · have hs := (setTimeBufferBodySplit hex acc.storage (calldataWord I.calldata 4) hwv hoS).2
              hperm
            rw [hself] at hs
            exact hstatic.reEquivStaticHalt hcode hd hdec hs
          have hbody := setTimeBufferBody (hperm := hperm) hex acc.storage
            (calldataWord I.calldata 4) hwv hoS
          rw [hself] at hbody
          exact (auctionStop rd413 (by evm_ov)).reEquivExecutionGen
            hcode hd hdec hbody
            (by rw [sstoreAccountMap_of_get? hacc, setStorage_initState_accountMap hacc]; rfl)
            (.fallthrough rfl rfl (by native_decide))
        · have hbody : ExecTransitionBody auctionConfig auctionContract
              (initState σ σ₀ (Sat256.ofUInt256 g) A I)
              ((∅ : Store).insert "_timeBuffer"
                (.int (Int.ofNat (calldataWord I.calldata 4).toNat)))
              setTimeBufferTransition.body .reverted := by
            apply ownerBodyReverts _ _ _ hwv
            · rw [ownerWordOf_initState]; exact ho
            · simp
          exact (ownerDenied 2 rd1934 ho (by evm_ov)).reEquivExecutionRevert
            hcode hd hdec hbody
      · have hdec : auctionConfig.externalABI.decodeCalldata?
            (setTimeBufferTransition.params.map Param.name)
            (transitionSignature setTimeBufferTransition).paramTypes I.calldata = none :=
          decodeCalldata_uint256_none_huge (by omega)
        exact (decodeUint256Fail rd5357
          (solcDecodeLenCheckHuge_4_32 (by omega) hsize) (by evm_ov)).reEquivDecodingFailed
          hcode hd hdec
    · have hdec : auctionConfig.externalABI.decodeCalldata?
          (setTimeBufferTransition.params.map Param.name)
          (transitionSignature setTimeBufferTransition).paramTypes I.calldata = none :=
        decodeCalldata_uint256_none_short (by omega)
      exact (decodeUint256Fail rd5357
        (solcDecodeLenCheckShort_4_32 hsz (by omega) hsize) (by evm_ov)).reEquivDecodingFailed
        hcode hd hdec
  · exact entryNonpayableRevert 7 (by decide) hcode hsel hreach hwv

end Auction
