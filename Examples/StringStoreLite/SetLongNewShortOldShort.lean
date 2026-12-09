import Examples.StringStoreLite.SetLongOldShort

/-!
# StringStoreLite — valid set-branch, new short over old short

This file proves the valid `set(string)` branch when both the new decoded value and old stored value are short.
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000
set_option maxHeartbeats 20000000

namespace StringStoreLite

theorem stringStoreLiteSetNewShortOldShortValidRuntime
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
      (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat < 32)
    (hflag :
      UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ = ⟨0⟩)
    (hvalid :
      UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt
          (UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩)
          ⟨32⟩) ≠ ⟨0⟩)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor stringStoreLiteConfig stringStoreLiteContract
      σ σ₀ g A I := by
  have hsel' : ((⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩ : ByteArray) == I.calldata.extract 0 4) =
      true := by
    simpa [selIs] using hsel
  have hd := stringStoreLiteDispatch_set (cd := I.calldata) hsel'
  have hdec := decodeCalldata_set_some (I := I)
    hsz36 hhi hsizeSign hoffMax hlenWord hlenMax hpayload
  let len : UInt256 :=
    uInt256OfByteArray
      (I.calldata.readBytes
        ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4)).toNat) 32)
  let payloadStart : UInt256 :=
    (((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨32⟩)
  let oldLen : UInt256 :=
    UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩
  let evmStele0 := initState σ σ₀ (Sat256.ofUInt256 g) A I
  obtain ⟨acc, hacc⟩ := Option.ne_none_iff_exists'.1 hexists
  have hex : CodeOwnerExists evmStele0 := codeOwnerExists_initState hacc
  have hself : evmStele0.setStorage acc.storage = evmStele0 :=
    setStorage_initState_self hacc
  let evmStele1 := evmStele0.setStorage
    (SlotMap.store acc.storage ⟨0⟩ (solidityShortBytesWord (setDecodedValueBytes I)))
  have hlenAbi :
      len = calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat) := by
    simpa [len] using calldataLengthWord_eq_abi I.calldata hoffMax
  have hshort : len.toNat < 32 := by
    rw [hlenAbi]
    exact hnewShort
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
  have hsplit := permSplit_bind (stringStoreLiteX_setWriteShortNonemptyValid
    (oldLen := oldLen) hnz hshort hsrc rd1350 hflag rfl
    (by simpa [oldLen] using hvalid))
    fun _ hwriteReach => stringStoreLiteX_setShortNonemptyReturnFromWrite
      (payloadStart := payloadStart) (len := len) hnz hshort hsrc hwriteReach
  have hloadAcc : SlotMap.load acc.storage ⟨0⟩ = currentLengthHeaderWord σ I :=
    (solcSlotWord_of_get? hacc ⟨0⟩).symm
  have hpacked : checkBytesPacked ⟨0⟩ acc.storage = true :=
    checkBytesPacked_of_load_land_one_zero hloadAcc hflag
  have hvalueSizeShort : (setDecodedValueBytes I).size < 32 := by
    rw [setDecodedValueBytes_size hpayload]
    simpa [hlenAbi] using hshort
  have hwrite :
      stringWriteEvm? stringStoreLiteConfig evmStele0 { base := "current", steps := [] }
        .string (.bytes (setDecodedValueBytes I)) = .ok evmStele1 := by
    have hwrite₀ := writeCurrentShortPacked hex acc.storage
      (header := currentLengthHeaderWord σ I) (len := oldLen)
      (value := setDecodedValueBytes I)
      hvalueSizeShort hloadAcc hpacked hflag rfl (by simpa [oldLen] using hvalid)
    rwa [hself] at hwrite₀
  have hretEnc :
      returnEquiv (UInt256.toByteArray len) (some [.int (setDecodedValueBytes I).size])
        [(.elem (.int (.uint ⟨256, by decide⟩)))] := by
    have hlenSize : len.toNat = (setDecodedValueBytes I).size := by
      rw [setDecodedValueBytes_size hpayload, hlenAbi]
    simpa only [hlenSize] using returnEquiv_of_encode (uint256ReturnEncoding len)
  have hheaderEq :
      setShortPackedHeader (setHelperPayloadWord I.calldata len payloadStart) len =
        solidityShortBytesWord (setDecodedValueBytes I) :=
    setShortPackedHeader_eq_solidityShortBytesWord (I := I) (len := len)
      (payloadStart := payloadStart) hlenAbi rfl hoffMax hnz hshort hsrc hpayload
  by_cases hperm : I.perm = true
  swap
  · have hpf : I.perm = false := by simpa using hperm
    exact setRuntimeStaticOfWrite hcode hwv hpf (permSplit_false hpf hsplit) hd hdec hwrite
  exact setRuntimeOfWriteAccountMapEq (hperm := by assumption) hcode hwv (permSplit_true hperm hsplit) hd hdec hwrite
    (by
      simp only [evmStele1, evmStele0]
      rw [setStorage_initState_accountMap hacc, sstoreAccountMap_of_get? hacc, hheaderEq])
    hretEnc


end StringStoreLite
