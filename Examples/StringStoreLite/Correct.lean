import Examples.StringStoreLite.SetLong

/-!
# StringStoreLite — top-level runtime assembly

This file assembles the proved per-branch facts into a `runtimeRefinement` entry point.
Dispatch, revert, getter, malformed calldata/header, zero-header empty-string, valid empty
old-long, and short non-empty old-short execution branches are proved in imported modules.
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000
set_option maxHeartbeats 20000000

namespace StringStoreLite

theorem stringStoreLiteClearCurrentLongValid
    {σ σ₀ A I} {g : UInt256}
    (hcode : I.code = stringStoreLiteBytecode)
    (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I ⟨#[0xa6, 0xdf, 0xa2, 0x62]⟩)
    (hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ ≠ ⟨0⟩)
    (hvalid : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨32⟩) ≠ ⟨0⟩)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor stringStoreLiteConfig stringStoreLiteContract
      σ σ₀ g A I := by
  let len := UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩
  have hlen : len = UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩ := rfl
  have hgt31 : UInt256.lt ⟨31⟩ len ≠ ⟨0⟩ :=
    solidityBytesLongValid_gt31
      (header := currentLengthHeaderWord σ I) (len := len) hflag (by simpa [len] using hvalid)
  have hnonzero : len ≠ ⟨0⟩ :=
    solidityBytesLongValid_nonzero
      (header := currentLengthHeaderWord σ I) (len := len) hflag (by simpa [len] using hvalid)
  have hlenLt : len.toNat < 2 ^ 255 :=
    u256_div2_toNat_lt_sign
      (header := currentLengthHeaderWord σ I) hlen
  have hcountNat :
      (UInt256.div ((⟨31⟩ : UInt256) + len) ⟨32⟩).toNat =
        (len.toNat + 31) / 32 := by
    have hadd : (((⟨31⟩ : UInt256) + len).toNat = 31 + len.toNat) := by
      rw [uadd_toNat, show (⟨31⟩ : UInt256).toNat = 31 from by decide]
      exact Nat.mod_eq_of_lt (by
        have hsize : (2 : Nat) ^ 255 + 31 < UInt256.size := by
          norm_num [UInt256.size]
        nlinarith)
    rw [udiv_toNat, hadd, show (⟨32⟩ : UInt256).toNat = 32 from by decide]
    rw [Nat.add_comm 31 len.toNat]
  have hsel' : ((⟨#[0xa6, 0xdf, 0xa2, 0x62]⟩ : ByteArray) == I.calldata.extract 0 4) =
      true := by
    simpa [selIs] using hsel
  have hsz := clearCurrentSelector_size hsel
  have hd := stringStoreLiteDispatch_clearCurrent (cd := I.calldata) hsel'
  have hdec := stringStoreLiteDecode_clearCurrent (I := I) hsz
  have hreach := stringStoreLiteReachClearCurrent
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := Sat256.ofUInt256 g)
    hcode hwv hsz hsize hsel
  have hsplit := stringStoreLiteX_clearCurrentLongValidGenerated
    (g := Sat256.ofUInt256 g) (len := len)
    hreach hflag (by simpa [len] using hvalid) hlen hnonzero hgt31
  let evmStele0 := initState σ σ₀ (Sat256.ofUInt256 g) A I
  obtain ⟨acc, hacc⟩ := Option.ne_none_iff_exists'.1 hexists
  have hex : CodeOwnerExists evmStele0 := codeOwnerExists_initState hacc
  have hself : evmStele0.setStorage acc.storage = evmStele0 :=
    setStorage_initState_self hacc
  let evmStele1 := evmStele0.setStorage
    (clearSolidityBytesDataWordsFrom (SlotMap.store acc.storage ⟨0⟩ ⟨0⟩) ⟨0⟩ 0
      ((len.toNat + 31) / 32))
  have hloadAcc : SlotMap.load acc.storage ⟨0⟩ = currentLengthHeaderWord σ I :=
    (solcSlotWord_of_get? hacc ⟨0⟩).symm
  have hloadBytes :
      evmStele0.storage.load ⟨0⟩ = currentLengthHeaderWord σ I := by
    rw [storage_initState hacc]
    exact hloadAcc
  obtain ⟨copy, hread, hcopySize⟩ :=
    readCurrentLongExists (evm := evmStele0)
      (header := currentLengthHeaderWord σ I) (len := len)
      hloadBytes hflag hlen (by simpa [len] using hvalid)
  have hdel :
      deleteStorage? stringStoreLiteConfig
        { contract := stringStoreLiteContract,
          locals := (∅ : Store).insert "copy" (.bytes copy) }
        evmStele0 currentRef = .ok evmStele1 := by
    have h := deleteCurrentLongPrepared hex acc.storage (copy := copy)
      (header := currentLengthHeaderWord σ I) (len := len) hloadAcc hflag hlen
      (by simpa [len] using hvalid)
    rwa [hself] at h
  by_cases hperm : I.perm = true
  swap
  · have hpf : I.perm = false := by simpa using hperm
    exact (permSplit_false hpf hsplit).reEquivStaticHalt hcode hd hdec
      (clearCurrentBodyStatic (evm := evmStele0) (by simp [evmStele0, initState]; exact hwv)
        hread hdel (by simp [evmStele0, initState]; exact hpf))
  have hbodyBytes := clearCurrentBodyReturnsBytes (hperm := by assumption) (evm := evmStele0) (evm' := evmStele1)
    (copy := copy) (by simp [evmStele0, initState]; exact hwv) hread hdel
  have hbody :
      ExecTransitionBody stringStoreLiteConfig stringStoreLiteContract evmStele0 ∅
        clearCurrentTransition.body
        (.returned
          { contract := stringStoreLiteContract,
            locals := (∅ : Store).insert "copy" (.bytes copy) }
          evmStele1 (some [(.int len.toNat)])) := by
    simpa [hcopySize] using hbodyBytes
  exact (permSplit_true hperm hsplit).reEquivExecutionGen hcode hd hdec hbody
    (by
      simp only [evmStele1, evmStele0]
      rw [setStorage_initState_accountMap hacc, sstoreAccountMap_of_get? hacc, hcountNat,
        clearCurrentBaseWord_eq_solidityBytesDataBaseSlot]
      exact clearDataWordsForwardFrom_insert_storage I.codeOwner σ acc ⟨0⟩ _ 0 _)
    (returnEquiv_of_encode (uint256ReturnEncoding len))

/-! ## Branch routers -/

theorem stringStoreLiteSetRuntime
    {σ σ₀ A I} {g : UInt256}
    (hcode : I.code = stringStoreLiteBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I ⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩)
    (hsz : 4 ≤ I.calldata.size)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor stringStoreLiteConfig stringStoreLiteContract
      σ σ₀ g A I := by
  by_cases hheadShort : I.calldata.size < 36
  · exact stringStoreLiteSetHeadShortRuntime hcode hsize hwv hsel hsz hheadShort
  · by_cases hheadHuge : 2 ^ 255 + 4 ≤ I.calldata.size
    · exact stringStoreLiteSetHeadHugeRuntime hcode hsize hwv hsel hsz hheadHuge
    · have hsz36 : 36 ≤ I.calldata.size := by omega
      have hhi : I.calldata.size < 2 ^ 255 + 4 := Nat.lt_of_not_ge hheadHuge
      by_cases hoff : ABI.solcMaxU64 < (calldataWord I.calldata 4).toNat
      · exact stringStoreLiteSetOffsetHugeRuntime hcode hsize hwv hsel
          hsz36 hhi hoff
      · by_cases hlenShort : I.calldata.size < 4 + (calldataWord I.calldata 4).toNat + 32
        · exact stringStoreLiteSetLengthShortRuntime hcode hsize hwv hsel
            hsz36 hhi hoff hlenShort
        · have hlenWord : 4 + (calldataWord I.calldata 4).toNat + 32 ≤ I.calldata.size :=
            Nat.le_of_not_gt hlenShort
          by_cases hsizeSign : I.calldata.size < 2 ^ 255
          · by_cases hlenHuge :
              ABI.solcMaxU64 <
                (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat
            · exact stringStoreLiteSetLengthHugeRuntime hcode hsize hwv hsel
                hsz36 hhi hoff hlenWord hsizeSign hlenHuge
            · by_cases hlenZero :
                uInt256OfByteArray
                  (I.calldata.readBytes
                    ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4)).toNat) 32) = ⟨0⟩
              · by_cases hheader : currentLengthHeaderWord σ I = ⟨0⟩
                · exact stringStoreLiteSetShortEmptyRuntime hcode hsize hwv hsel
                    hsz36 hhi hoff hlenWord hsizeSign hlenZero hheader hexists
                · have hlenZeroAbi :
                      calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat) = ⟨0⟩ := by
                    rw [← calldataLengthWord_eq_abi I.calldata hoff]
                    exact hlenZero
                  have hpayload :
                      ((((I.calldata.toList.drop 4).drop
                        ((calldataWord I.calldata 4).toNat + 32)).take
                        (calldataWord I.calldata
                          (4 + (calldataWord I.calldata 4).toNat)).toNat).length =
                        (calldataWord I.calldata
                          (4 + (calldataWord I.calldata 4).toNat)).toNat) := by
                    rw [hlenZeroAbi]
                    rfl
                  have hlenMax :
                      ¬ ABI.solcMaxU64 <
                        (calldataWord I.calldata
                          (4 + (calldataWord I.calldata 4).toNat)).toNat := by
                    rw [hlenZeroAbi]
                    norm_num [ABI.solcMaxU64]
                  by_cases hflagShort :
                      UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ = ⟨0⟩
                  · by_cases hvalidShort :
                      UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
                        (UInt256.lt
                          (UInt256.land
                            (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩)
                            ⟨127⟩)
                          ⟨32⟩) ≠ ⟨0⟩
                    · exact stringStoreLiteSetEmptyShortValidRuntime hcode hsize hwv
                        hsel hsz36 hhi hoff hlenWord hsizeSign hlenZero
                        hflagShort hvalidShort hexists
                    · exact stringStoreLiteSetEmptyShortMalformedRuntime hcode hsize
                        hwv hsel hsz36 hhi hoff hlenWord hsizeSign hlenZero
                        hflagShort (not_ne_iff.mp hvalidShort)
                  · by_cases hvalidLong :
                      UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
                        (UInt256.lt
                          (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨32⟩) ≠
                        ⟨0⟩
                    · exact stringStoreLiteSetEmptyLongValidRuntime hcode hsize hwv
                        hsel hsz36 hhi hoff hlenWord hsizeSign hlenZero
                        hflagShort hvalidLong hexists
                    · exact stringStoreLiteSetEmptyLongMalformedRuntime hcode hsize
                        hwv hsel hsz36 hhi hoff hlenWord hsizeSign hlenZero
                        hflagShort (not_ne_iff.mp hvalidLong)
              · by_cases hpayloadList :
                  ((((I.calldata.toList.drop 4).drop ((calldataWord I.calldata 4).toNat + 32)).take
                    (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat).length ≠
                    (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat)
                · by_cases hpayloadWord :
                    UInt256.gt
                      (((((⟨4⟩ : UInt256) + calldataWord I.calldata 4) + ⟨32⟩) +
                        UInt256.mul
                          (uInt256OfByteArray
                            (I.calldata.readBytes
                              ((((⟨4⟩ : UInt256) + calldataWord I.calldata 4)).toNat) 32)) ⟨1⟩))
                      (UInt256.ofNat I.calldata.size) = ⟨1⟩
                  · exact stringStoreLiteSetPayloadShortRuntime hcode hsize hwv hsel
                      hsz36 hhi hoff hlenWord hsizeSign hlenHuge hpayloadList hpayloadWord
                  · have hpwOne :=
                      calldataPayloadWord_one_of_payload_short I.calldata hsize hoff hlenWord
                        hlenHuge hpayloadList
                    exact False.elim (hpayloadWord hpwOne)
                · have hpayload :
                      ((((I.calldata.toList.drop 4).drop
                        ((calldataWord I.calldata 4).toNat + 32)).take
                        (calldataWord I.calldata
                          (4 + (calldataWord I.calldata 4).toNat)).toNat).length =
                        (calldataWord I.calldata
                          (4 + (calldataWord I.calldata 4).toNat)).toNat) :=
                    not_ne_iff.mp hpayloadList
                  exact stringStoreLiteSetValidRuntime hcode hsize hwv hsel
                    hsz36 hhi hoff hlenWord hsizeSign hlenHuge hpayload hlenZero hexists
          · have hrev := stringStoreLiteX_setDecoderSignedStartHigh
                (σ := σ) (σ₀ := σ₀)
                (A := A) (I := I) (g := Sat256.ofUInt256 g)
                hcode hwv hsz36 hhi hsize hsel hoff hsizeSign
            have hsel' : ((⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩ : ByteArray) ==
                I.calldata.extract 0 4) = true := by
              simpa [selIs] using hsel
            have hd := stringStoreLiteDispatch_set (cd := I.calldata) hsel'
            have hdec := decodeCalldata_set_none_totalHigh (I := I)
              (Nat.le_of_not_gt hsizeSign)
            exact hrev.reEquivElim hcode fun _ _ hrun => by
              exact reEquiv_decodingFailed hd hdec hrun

theorem stringStoreLiteClearCurrentRuntime
    {σ σ₀ A I} {g : UInt256}
    (hcode : I.code = stringStoreLiteBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I ⟨#[0xa6, 0xdf, 0xa2, 0x62]⟩)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor stringStoreLiteConfig stringStoreLiteContract
      σ σ₀ g A I := by
  by_cases hflag : UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩ = ⟨0⟩
  · by_cases hvalid : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt
          (UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩) ⟨32⟩) ≠ ⟨0⟩
    · let len :=
        UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩
      by_cases hzero : len = ⟨0⟩
      · exact stringStoreLiteClearCurrentShortDecodedZeroRuntime hcode hsize hwv hsel
          hflag (by simpa [len] using hvalid) (by simpa [len] using hzero) hexists
      · exact stringStoreLiteClearCurrentShortNonzeroRuntime (len := len) hcode hsize
          hwv hsel hflag (by rfl) (by simpa [len] using hvalid) hzero hexists
    · have hbad : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
          (UInt256.lt
            (UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩) ⟨32⟩) = ⟨0⟩ :=
        not_ne_iff.mp hvalid
      exact stringStoreLiteClearCurrentShortMalformedRuntime hcode hsize hwv hsel
        hflag hbad
  · by_cases hvalid : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
        (UInt256.lt (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨32⟩) ≠ ⟨0⟩
    · exact stringStoreLiteClearCurrentLongValid hcode hsize hwv hsel
        hflag hvalid hexists
    · have hbad : UInt256.sub (UInt256.land (currentLengthHeaderWord σ I) ⟨1⟩)
          (UInt256.lt (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨32⟩) = ⟨0⟩ :=
        not_ne_iff.mp hvalid
      exact stringStoreLiteClearCurrentLongMalformedRuntime hcode hsize hwv hsel
        hflag hbad

/-! ## Top-level theorem -/

set_option maxHeartbeats 1200000 in
theorem stringStoreLiteCorrect :
    runtimeRefinement stringStoreLiteConfig stringStoreLiteBytecode
      stringStoreLiteContract := by
  refine runtimeRefinement.intro ?_
  intro σ σ₀ g A I hcode hsize hexists
  by_cases hwv : I.weiValue = ⟨0⟩
  · by_cases hsz : 4 ≤ I.calldata.size
    · by_cases hselSet : selIs I ⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩
      · exact stringStoreLiteSetRuntime hcode hsize hwv hselSet hsz hexists
      · by_cases hselClear : selIs I ⟨#[0xa6, 0xdf, 0xa2, 0x62]⟩
        · exact stringStoreLiteClearCurrentRuntime hcode hsize hwv hselClear hexists
        · by_cases hselCurrent : selIs I ⟨#[0xa3, 0xd3, 0x5f, 0x36]⟩
          · exact stringStoreLiteCurrentLengthRuntime hcode hsize hwv hselCurrent
          · refine stringStoreLiteNoDispatch hcode hsize hwv ?_
            intro i hi
            interval_cases i
            · have h0 : ((⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩ : ByteArray) ==
                  I.calldata.extract 0 4) = false :=
                Bool.eq_false_of_not_eq_true (by simpa [selIs] using hselSet)
              simpa [stringStoreLiteSelBytes] using h0
            · have h1 : ((⟨#[0xa6, 0xdf, 0xa2, 0x62]⟩ : ByteArray) ==
                  I.calldata.extract 0 4) = false :=
                Bool.eq_false_of_not_eq_true (by simpa [selIs] using hselClear)
              simpa [stringStoreLiteSelBytes] using h1
            · have h2 : ((⟨#[0xa3, 0xd3, 0x5f, 0x36]⟩ : ByteArray) ==
                  I.calldata.extract 0 4) = false :=
                Bool.eq_false_of_not_eq_true (by simpa [selIs] using hselCurrent)
              simpa [stringStoreLiteSelBytes] using h2
    · have hshort : I.calldata.size < 4 := by omega
      exact stringStoreLiteShortRevert hcode hsize hwv hshort
  · exact stringStoreLiteNonPayable hcode hsize hwv

end StringStoreLite
