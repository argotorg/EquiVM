import Examples.StringStoreLite.SetLongOldShort
import Examples.StringStoreLite.SetLongOldLong

/-!
# StringStoreLite — valid set-branch, new long

This file proves the valid `set(string)` branch when the decoded new value is long.
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000
set_option maxHeartbeats 20000000

namespace StringStoreLite

theorem stringStoreLiteSetNewLongRuntime
    {σ σ₀ A I} {g : UInt256}
    (hcode : I.code = stringStoreLiteBytecode)
    (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I ⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩)
    (hsz36 : 36 ≤ I.calldata.size)
    (hhi : I.calldata.size < 2 ^ 255 + 4)
    (hoffMax : ¬ ABI.solcMaxU64 < (calldataWord I.calldata 4).toNat)
    (hlenWord : 4 + (calldataWord I.calldata 4).toNat + 32 ≤ I.calldata.size)
    (hsizeSign : I.calldata.size < 2 ^ 255)
    (hlenMax :
      ¬ ABI.solcMaxU64 <
        (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat)
    (hpayload :
      ((((I.calldata.toList.drop 4).drop ((calldataWord I.calldata 4).toNat + 32)).take
        (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat).length =
        (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat))
    (hnonzero :
      uInt256OfByteArray
        (I.calldata.readBytes
          ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4)).toNat) 32) ≠ ⟨0⟩)
    (hnewShort :
      ¬ (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat < 32)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor stringStoreLiteConfig stringStoreLiteContract
      σ σ₀ g A I := by
  have hsel' : ((⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩ : ByteArray) == I.calldata.extract 0 4) =
      true := by
    simpa [selIs] using hsel
  have hd := stringStoreLiteDispatch_set (cd := I.calldata) hsel'
  have hdec := decodeCalldata_set_some (I := I)
    hsz36 hhi hsizeSign hoffMax hlenWord hlenMax hpayload
  have hvalueNonempty : (setDecodedValueBytes I).size ≠ 0 :=
    setDecodedValueBytes_size_ne_zero hoffMax hpayload hnonzero
  have hvalueSizeLt : (setDecodedValueBytes I).size < UInt256.size := by
    rw [setDecodedValueBytes_size hpayload]
    have hle : (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat ≤
        ABI.solcMaxU64 := by
      exact Nat.le_of_not_gt hlenMax
    have hmax : ABI.solcMaxU64 < UInt256.size := by
      norm_num [ABI.solcMaxU64, UInt256.size]
    exact lt_of_le_of_lt hle hmax
  have htoNat :
      (UInt256.ofNat (setDecodedValueBytes I).size).toNat =
        (setDecodedValueBytes I).size :=
    ulit_toNat' _ hvalueSizeLt
  have henc :
      returnEquiv
        (UInt256.toByteArray (UInt256.ofNat (setDecodedValueBytes I).size))
        (some [(.int (setDecodedValueBytes I).size)])
        [(.elem (.int (.uint ⟨256, by decide⟩)))] := by
    simpa only [htoNat] using
      returnEquiv_of_encode (uint256ReturnEncoding
        (UInt256.ofNat (setDecodedValueBytes I).size))
  let evmStele0 := initState σ σ₀ (Sat256.ofUInt256 g) A I
  have hvalueSizeLong : ¬ (setDecodedValueBytes I).size < 32 := by
    rw [setDecodedValueBytes_size hpayload]
    exact hnewShort
  obtain ⟨acc, hacc⟩ := Option.ne_none_iff_exists'.1 hexists
  have hex : CodeOwnerExists evmStele0 := codeOwnerExists_initState hacc
  have hself : evmStele0.setStorage acc.storage = evmStele0 :=
    setStorage_initState_self hacc
  have hloadAcc : SlotMap.load acc.storage ⟨0⟩ = currentLengthHeaderWord σ I :=
    (solcSlotWord_of_get? hacc ⟨0⟩).symm
  have hload :
      evmStele0.storage.load ⟨0⟩ = currentLengthHeaderWord σ I :=
    currentLengthHeaderWord_load σ σ₀ _ A I
  let len : UInt256 :=
    uInt256OfByteArray
      (I.calldata.readBytes
        ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4)).toNat) 32)
  let payloadStart : UInt256 :=
    (((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨32⟩)
  have hlenAbi :
      len = calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat) := by
    simpa [len] using calldataLengthWord_eq_abi I.calldata hoffMax
  have hnz : len.toNat ≠ 0 := by
    intro hz
    apply hnonzero
    apply u256_inj
    simpa [len] using hz
  have hsrc : payloadStart.toNat + len.toNat ≤ I.calldata.size := by
    dsimp [payloadStart]
    rw [hlenAbi, calldataPayloadStart_toNat I.calldata hoffMax]
    have hle := calldataPayloadStartLen_le_of_payload I.calldata hlenWord hpayload
    omega
  have hlenMaxLen : len.toNat ≤ ABI.solcMaxU64 := by
    rw [hlenAbi]
    exact Nat.le_of_not_gt hlenMax
  have hstart :
      UInt256.slt ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨31⟩))
          (UInt256.ofNat I.calldata.size) = ⟨1⟩ :=
    calldataStart_slt_one I.calldata hoffMax hlenWord hsizeSign
  have hlenMaxWord :
      UInt256.gt
          (uInt256OfByteArray
            (I.calldata.readBytes
              ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4)).toNat) 32))
          ⟨18446744073709551615⟩ = ⟨0⟩ :=
    calldataLengthMaxWord_of_abi I.calldata hoffMax hlenMax
  have hpayloadWord :
      UInt256.gt
        (((((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨32⟩) +
          UInt256.mul
            (uInt256OfByteArray
              (I.calldata.readBytes
                ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4)).toNat) 32)) ⟨1⟩))
        (UInt256.ofNat I.calldata.size) = ⟨0⟩ :=
    calldataPayloadWord_zero_of_payload I.calldata hsize hoffMax hlenWord hlenMax hpayload
  obtain ⟨k175, C175, rd175₀⟩ := stringStoreLiteX_setDecoderOkCore
    (σ := σ) (σ₀ := σ₀) (A := A)
    (I := I) (g := Sat256.ofUInt256 g)
    hcode hwv hsz36 hhi hsize hsel hoffMax hstart hlenMaxWord hpayloadWord
  have rd175 : RD stringStoreLiteBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨175⟩
      [len, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k175 C175 := by
    simpa [len, payloadStart] using rd175₀
  obtain ⟨_, _, rd1350⟩ :=
    stringStoreLiteX_setReachStorageWriteMem (payloadStart := payloadStart) (len := len) rd175
  by_cases hflag :
      UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ = ⟨0⟩
  · by_cases hvalid :
      UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt
          (UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩)
          ⟨32⟩) ≠ ⟨0⟩
    · let oldLen : UInt256 :=
        UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩
      let evmStele1 : EVM.State :=
        evmStele0.setStorage
          ((writeSolidityBytesDataWordsFrom acc.storage ⟨0⟩ (setDecodedValueBytes I) 0
              (((setDecodedValueBytes I).size + 31) / 32)).store
            ⟨0⟩ (solidityBytesHeaderWord (setDecodedValueBytes I).size))
      have hsplit :=
        stringStoreLiteX_setLongValueShortValidPresentResidual hcode hsize hwv hsel
          hsz36 hhi hoffMax hlenWord hsizeSign hlenMax hpayload
          hvalueNonempty hnewShort hflag hvalid acc hacc
          evmStele1 rfl
      have hpacked : checkBytesPacked ⟨0⟩ acc.storage = true :=
        checkBytesPacked_of_load_land_one_zero hloadAcc hflag
      have hwrite :
          stringWriteEvm? stringStoreLiteConfig evmStele0 { base := "current", steps := [] }
            .string (.bytes (setDecodedValueBytes I)) = .ok evmStele1 := by
        have hwrite₀ := writeCurrentLongPacked hex acc.storage
          (header := currentLengthHeaderWord σ I) (len := oldLen)
          (value := setDecodedValueBytes I)
          hvalueSizeLong hloadAcc hpacked hflag rfl (by simpa [oldLen] using hvalid)
        rw [hself] at hwrite₀
        exact hwrite₀
      by_cases hperm : I.perm = true
      swap
      · have hpf : I.perm = false := by simpa using hperm
        exact setRuntimeStaticOfWrite hcode hwv hpf (permSplit_false hpf hsplit) hd hdec hwrite
      obtain ⟨evmEvm1, hState, hret⟩ := permSplit_true hperm hsplit
      exact setRuntimeOfWriteEVMStateEq (hperm := by assumption) hcode hwv hret hd hdec hwrite
        rfl hState.accountMap henc
    · have hbad :
          UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
            (UInt256.lt
              (UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩)
              ⟨32⟩) = ⟨0⟩ := by
        by_contra hne
        exact hvalid hne
      have hrev := stringStoreLiteX_setShortNonemptyWriteShortMalformed
        (payloadStart := payloadStart) (len := len) hnz hlenMaxLen hsrc rd1350 hflag hbad
      have hwrite :
          stringWriteEvm? stringStoreLiteConfig evmStele0 { base := "current", steps := [] } .string (.bytes (setDecodedValueBytes I)) = .revert :=
        writeCurrentMalformedShort (evm := evmStele0)
          (header := currentLengthHeaderWord σ I)
          (value := setDecodedValueBytes I) hload hflag hbad
      have hbody := setBodyRevertsOfWrite
        (evm := evmStele0) (value := setDecodedValueBytes I)
        (by simp [evmStele0, initState]; exact hwv) hwrite
      exact hrev.reEquivExecutionRevert hcode hd hdec hbody
  · by_cases hbadLong :
      UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨32⟩) =
        ⟨0⟩
    · have hrev := stringStoreLiteX_setShortNonemptyWriteLongMalformed
        (payloadStart := payloadStart) (len := len) hnz hlenMaxLen hsrc rd1350 hflag hbadLong
      have hwrite :
          stringWriteEvm? stringStoreLiteConfig evmStele0 { base := "current", steps := [] } .string (.bytes (setDecodedValueBytes I)) = .revert :=
        writeCurrentMalformedLong (evm := evmStele0)
          (header := currentLengthHeaderWord σ I)
          (value := setDecodedValueBytes I) hload hflag hbadLong
      have hbody := setBodyRevertsOfWrite
        (evm := evmStele0) (value := setDecodedValueBytes I)
        (by simp [evmStele0, initState]; exact hwv) hwrite
      exact hrev.reEquivExecutionRevert hcode hd hdec hbody
    · let oldLen : UInt256 := UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩
      let evmStele1 : EVM.State :=
        evmStele0.setStorage
          ((writeSolidityBytesDataWordsFrom
              (clearSolidityBytesDataWordsFrom acc.storage
                ⟨0⟩ (solidityBytesDataWordCount (setDecodedValueBytes I).size)
                (solidityBytesDataWordCount oldLen.toNat -
                  solidityBytesDataWordCount (setDecodedValueBytes I).size))
              ⟨0⟩ (setDecodedValueBytes I) 0
              (solidityBytesDataWordCount (setDecodedValueBytes I).size)).store
            ⟨0⟩ (solidityBytesHeaderWord (setDecodedValueBytes I).size))
      have hsplit :=
        stringStoreLiteX_setLongValueLongValidResidual hcode hsize hwv hsel
          hsz36 hhi hoffMax hlenWord hsizeSign hlenMax hpayload hvalueNonempty
          hnewShort hflag hbadLong acc hacc evmStele1 rfl
      have hwrite :
          stringWriteEvm? stringStoreLiteConfig evmStele0 { base := "current", steps := [] }
            .string (.bytes (setDecodedValueBytes I)) = .ok evmStele1 := by
        have hwrite₀ := writeCurrentLongFromLongPrepared hex acc.storage
          (header := currentLengthHeaderWord σ I) (len := oldLen)
          (value := setDecodedValueBytes I)
          hvalueSizeLong hloadAcc hflag rfl (by simpa [oldLen] using hbadLong)
        rw [hself] at hwrite₀
        exact hwrite₀
      by_cases hperm : I.perm = true
      swap
      · have hpf : I.perm = false := by simpa using hperm
        exact setRuntimeStaticOfWrite hcode hwv hpf (permSplit_false hpf hsplit) hd hdec hwrite
      obtain ⟨evmEvm1, hState, hret⟩ := permSplit_true hperm hsplit
      exact setRuntimeOfWriteEVMStateEq (hperm := by assumption) hcode hwv hret hd hdec hwrite
        rfl hState.accountMap henc


end StringStoreLite
