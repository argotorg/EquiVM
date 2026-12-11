import Examples.StringStoreLite.SetLongOldShort
import Examples.StringStoreLite.SetLongOldLong

variable {fork : Ethereum.Fork}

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
      ¬ (calldataWord I.calldata (4 + (calldataWord I.calldata 4).toNat)).toNat < 32) :
    runtimeRefinementFor fork stringStoreLiteConfig stringStoreLiteContract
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
    simpa only [htoNat] using!
      returnEquiv_of_encode (uint256ReturnEncoding
        (UInt256.ofNat (setDecodedValueBytes I).size))
  let evmStele0 := initState σ σ₀ (Sat256.ofUInt256 g) A I
  have hvalueSizeLong : ¬ (setDecodedValueBytes I).size < 32 := by
    rw [setDecodedValueBytes_size hpayload]
    exact hnewShort
  have hload :
      Stele.EVM.storageLoad evmStele0 evmStele0.executionEnv.codeOwner ⟨0⟩ =
        currentLengthHeaderWord σ I := by
    simp [evmStele0, Stele.EVM.storageLoad, initState, State.lookupAccount,
      Account.lookupStorage, currentLengthHeaderWord]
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
  have rd175 : RD fork stringStoreLiteBytecode I (Sat256.ofUInt256 g)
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
    · by_cases haccStele0 :
          ∃ acc, evmStele0.accountMap.get? evmStele0.executionEnv.codeOwner = some acc
      · obtain ⟨accStele0, haccStele0⟩ := haccStele0
        let evmStele1 : EVM.State :=
          Stele.EVM.storageStore
            (writeSolidityBytesDataWordsFrom evmStele0
              ⟨0⟩ (setDecodedValueBytes I) 0 (((setDecodedValueBytes I).size + 31) / 32))
            (writeSolidityBytesDataWordsFrom evmStele0
              ⟨0⟩ (setDecodedValueBytes I) 0
              (((setDecodedValueBytes I).size + 31) / 32)).executionEnv.codeOwner
            ⟨0⟩ (solidityBytesHeaderWord (setDecodedValueBytes I).size)
        have hdataWrite :
            Stele.EVM.storageStore
              (writeSolidityBytesDataWordsFrom
                (initState σ σ₀ (Sat256.ofUInt256 g) A I)
                ⟨0⟩ (setDecodedValueBytes I) 0 (((setDecodedValueBytes I).size + 31) / 32))
              (writeSolidityBytesDataWordsFrom
                (initState σ σ₀ (Sat256.ofUInt256 g) A I)
                ⟨0⟩ (setDecodedValueBytes I) 0
                (((setDecodedValueBytes I).size + 31) / 32)).executionEnv.codeOwner
              ⟨0⟩ (solidityBytesHeaderWord (setDecodedValueBytes I).size) =
                evmStele1 := by
          simp [evmStele1, evmStele0, initState]
        have hsplit :=
          stringStoreLiteX_setLongValueShortValidPresentResidual (fork := fork) hcode hsize hwv hsel
            hsz36 hhi hoffMax hlenWord hsizeSign hlenMax hpayload
            hvalueNonempty hnewShort hflag hvalid accStele0 haccStele0
            evmStele1 hdataWrite
        let oldLen : UInt256 :=
          UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩
        have hpacked : checkBytesPacked ⟨0⟩ evmStele0 = true :=
          checkBytesPacked_of_storageLoad_land_one_zero hload hflag
        have hwrite₀ :=
          writeCurrentLongPacked (evm := evmStele0)
            (header := currentLengthHeaderWord σ I) (len := oldLen)
            (value := setDecodedValueBytes I)
            hvalueSizeLong hload hpacked hflag rfl (by simpa [oldLen] using hvalid)
        have hwrite :
            stringStoreLiteConfig.storageBackend.write { base := "current", steps := [] } .string (.bytes (setDecodedValueBytes I)) evmStele0 = .ok evmStele1 := by
          simpa [evmStele1, evmStele0, initState] using! hwrite₀
        by_cases hperm : I.perm = true
        swap
        · have hpf : I.perm = false := by simpa using hperm
          exact setRuntimeStaticOfWrite hcode hwv hpf (permSplit_false hpf hsplit) hd hdec hwrite
        obtain ⟨evmEvm1, hState, hret⟩ := permSplit_true hperm hsplit
        exact setRuntimeOfWriteEVMStateEq (hperm := by assumption) hcode hwv hret hd hdec hwrite
          rfl hState.accountMap henc
      · have hmissingStele0 :
            evmStele0.accountMap.get? evmStele0.executionEnv.codeOwner = none := by
          cases hfind : evmStele0.accountMap.get? evmStele0.executionEnv.codeOwner with
          | none => rfl
          | some acc => exact False.elim (haccStele0 ⟨acc, hfind⟩)
        have hmissingSteleI : σ.get? I.codeOwner = none := by
          simpa [evmStele0, initState] using hmissingStele0
        have hmissingEvmI : σ.get? I.codeOwner = none :=
          hmissingSteleI
        have hmissingEvm0 :
            (initState σ σ₀ (Sat256.ofUInt256 g) A I).accountMap.get?
                (initState σ σ₀ (Sat256.ofUInt256 g) A I).executionEnv.codeOwner =
              none := by
          simpa [initState] using hmissingEvmI
        let oldLen : UInt256 :=
          UInt256.land (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩) ⟨127⟩
        have hpacked : checkBytesPacked ⟨0⟩ evmStele0 = true :=
          checkBytesPacked_of_storageLoad_land_one_zero hload hflag
        have hwrite :
            stringStoreLiteConfig.storageBackend.write { base := "current", steps := [] } .string (.bytes (setDecodedValueBytes I)) evmStele0 = .ok evmStele0 :=
          writeCurrentLongPackedAbsent (evm := evmStele0)
            (header := currentLengthHeaderWord σ I) (len := oldLen)
            (value := setDecodedValueBytes I)
            hvalueSizeLong hload hpacked hflag rfl (by simpa [oldLen] using hvalid)
            hmissingStele0
        have hsizeDecoded : (setDecodedValueBytes I).size = len.toNat := by
          rw [setDecodedValueBytes_size hpayload, hlenAbi]
        have hretWord :
            UInt256.ofNat (setDecodedValueBytes I).size = len := by
          rw [hsizeDecoded]
          exact u256_ofNat_toNat len
        have hlong : ¬ len.toNat < 32 := by
          simpa [hlenAbi] using hnewShort
        obtain ⟨_, _, rd1405⟩ :=
          stringStoreLiteX_setShortValidWriteLongReach1405
            (payloadStart := payloadStart) (len := len) (oldLen := oldLen)
            hnz hlenMaxLen hsrc rd1350 hflag rfl (by simpa [oldLen] using hvalid)
        by_cases hmod : len.toNat % 32 = 0
        · have hsplit :=
            stringStoreLiteX_setWriteLongFrom1405NoTail
              (payloadStart := payloadStart) (len := len) (oldLen := oldLen)
              (aw := setHelperEntryAw len) (mem := setPaddedMem I.calldata len payloadStart)
              (rdata := ByteArray.empty)
              hlong hmod rd1405
              (longDataWordsLoopMloadCost_setHelper_zero (len := len) hlenMaxLen)
          by_cases hperm : I.perm = true
          swap
          · have hpf : I.perm = false := by simpa using hperm
            exact setRuntimeStaticOfWrite hcode hwv hpf (permSplit_false hpf hsplit) hd hdec hwrite
          obtain ⟨k261, C261, rd261₀⟩ := permSplit_true hperm hsplit
          have hawLoop :
              longDataWordsLoopAw (clearCurrentHashAw (setHelperEntryAw len)) ⟨128⟩ ⟨32⟩
                (len.toNat / 32) =
              clearCurrentHashAw (setHelperEntryAw len) :=
            longDataWordsLoopAw_setHelper_eq (len := len) hlenMaxLen (len.toNat / 32) (by omega)
          have hreach261 :
              ∃ k C, RD fork stringStoreLiteBytecode I (Sat256.ofUInt256 g)
                (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨261⟩
                [⟨0⟩, ⟨128⟩, ⟨0⟩, len, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
                (clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart))
                (clearCurrentHashAw (setHelperEntryAw len)) ByteArray.empty
                (sstoreAccountMap I.codeOwner
                  (longDataWordsForwardFrom I.codeOwner σ clearCurrentBaseWord ⟨32⟩ ⟨128⟩
                    (clearCurrentHashAw (setHelperEntryAw len))
                    (clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart))
                    (len.toNat / 32))
                  ⟨0⟩ (len * (⟨2⟩ : UInt256) + ⟨1⟩)) k C := by
            refine ⟨k261, C261, ?_⟩
            simpa [hawLoop] using rd261₀
          have hret := stringStoreLiteX_setLongReturnFromWriteAfterClearBase
            (σ := σ) (σ₀ := σ₀) (A := A)
            (I := I) (g := Sat256.ofUInt256 g) (len := len) (payloadStart := payloadStart)
            hnz hlong hlenMaxLen hsrc hreach261
          let evmPostMap :=
            sstoreAccountMap I.codeOwner
              (longDataWordsForwardFrom I.codeOwner σ clearCurrentBaseWord ⟨32⟩ ⟨128⟩
                (clearCurrentHashAw (setHelperEntryAw len))
                (clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart))
                (len.toNat / 32))
              ⟨0⟩ (len * (⟨2⟩ : UInt256) + ⟨1⟩)
          have hforwardEvm :
              longDataWordsForwardFrom I.codeOwner σ clearCurrentBaseWord ⟨32⟩ ⟨128⟩
                (clearCurrentHashAw (setHelperEntryAw len))
                (clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart))
                (len.toNat / 32) = σ :=
            longDataWordsForwardFrom_absent_same
              (owner := I.codeOwner) (τ := σ) (slot := clearCurrentBaseWord)
              (stride := (⟨32⟩ : UInt256)) (ptr := (⟨128⟩ : UInt256))
              (aw := clearCurrentHashAw (setHelperEntryAw len))
              (mem := clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart))
              (fuel := len.toNat / 32) hmissingEvmI
          have hpostMap : evmPostMap = σ := by
            dsimp [evmPostMap]
            rw [hforwardEvm]
            exact sstoreAccountMap_absent_same hmissingEvmI
          let evmEvm1 : EVM.State := { evmStele0 with accountMap := evmPostMap }
          have hState : EVMStateEquiv evmEvm1 evmStele0 := by
            refine ⟨?_, ?_⟩
            · simp [evmEvm1]
            · simpa [evmEvm1, evmStele0, initState, hpostMap]
          have hret' :
              RDret fork stringStoreLiteBytecode (Sat256.ofUInt256 g)
                (initState σ σ₀ (Sat256.ofUInt256 g) A I)
                evmEvm1.accountMap
                (UInt256.toByteArray (UInt256.ofNat (setDecodedValueBytes I).size)) := by
            simpa [evmEvm1, evmPostMap, hpostMap, hretWord] using hret
          exact setRuntimeOfWriteEVMStateEq (hperm := by assumption) hcode hwv hret' hd hdec hwrite
            rfl hState.accountMap henc
        · let wordTail : UInt256 :=
            UInt256.ofNat (fromBytesBigEndian
              (((setDecodedValueBytes I).toList.drop (32 * (len.toNat / 32))) ++
                List.replicate
                  (32 - ((setDecodedValueBytes I).toList.drop (32 * (len.toNat / 32))).length)
                  0))
          have hwordTail :
              longDataWordsLoopWord
                (clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart))
                ⟨128⟩
                (UInt256.ofNat (32 * (len.toNat / 32 + 1))) 0 = wordTail := by
            dsimp [wordTail]
            exact longDataWordsLoopWord_setHelper_decoded_tail_word
              (I := I) (len := len) (payloadStart := payloadStart)
              hnz hlenMaxLen hsrc hmod hlenAbi rfl hoffMax
          have hmloadTail :
              (if (⟨128⟩ + longDataWordsLoopStride ⟨32⟩ (len.toNat / 32)).toNat ≥
                    (clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart)).size then
                  ⟨0⟩
               else UInt256.ofNat (fromByteArrayBigEndian
                ((clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart)).readWithPadding
                  (⟨128⟩ + longDataWordsLoopStride ⟨32⟩ (len.toNat / 32)).toNat 32))) = wordTail := by
            dsimp [wordTail]
            exact longDataWordsLoopMload_setHelper_decoded_tail_word
              (I := I) (len := len) (payloadStart := payloadStart)
              hnz hlenMaxLen hsrc hmod hlenAbi rfl hoffMax
          have hsplit :=
            stringStoreLiteX_setWriteLongFrom1405Tail
              (payloadStart := payloadStart) (len := len) (oldLen := oldLen)
              (wordTail := wordTail) (awTail := clearCurrentHashAw (setHelperEntryAw len))
              (aw := setHelperEntryAw len) (mem := setPaddedMem I.calldata len payloadStart)
              (rdata := ByteArray.empty)
              hlong hmod rd1405
              (longDataWordsLoopMloadCost_setHelper_zero (len := len) hlenMaxLen)
              (longDataWordsLoopTailMloadCost_setHelper_zero (len := len) hlenMaxLen hmod)
              hmloadTail
              (longDataWordsLoopAw_setHelper_tail_mload_eq (len := len) hlenMaxLen hmod)
          by_cases hperm : I.perm = true
          swap
          · have hpf : I.perm = false := by simpa using hperm
            exact setRuntimeStaticOfWrite hcode hwv hpf (permSplit_false hpf hsplit) hd hdec hwrite
          obtain ⟨k261, C261, rd261₀⟩ := permSplit_true hperm hsplit
          have hreach261 :
              ∃ k C, RD fork stringStoreLiteBytecode I (Sat256.ofUInt256 g)
                (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨261⟩
                [⟨0⟩, ⟨128⟩, ⟨0⟩, len, payloadStart, ⟨93⟩, stringStoreLiteSelWord I]
                (clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart))
                (clearCurrentHashAw (setHelperEntryAw len)) ByteArray.empty
                (sstoreAccountMap I.codeOwner
                  (sstoreAccountMap I.codeOwner
                    (longDataWordsForwardFrom I.codeOwner σ clearCurrentBaseWord ⟨32⟩ ⟨128⟩
                      (clearCurrentHashAw (setHelperEntryAw len))
                      (clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart))
                      (len.toNat / 32))
                  (longDataWordsLoopSlot clearCurrentBaseWord (len.toNat / 32))
                  (longDataTailMaskedWord wordTail len))
                  ⟨0⟩ (len * (⟨2⟩ : UInt256) + ⟨1⟩)) k C := by
            exact ⟨k261, C261, rd261₀⟩
          have hret := stringStoreLiteX_setLongReturnFromWriteAfterClearBase
            (σ := σ) (σ₀ := σ₀) (A := A)
            (I := I) (g := Sat256.ofUInt256 g) (len := len) (payloadStart := payloadStart)
            hnz hlong hlenMaxLen hsrc hreach261
          let evmPostMap :=
            sstoreAccountMap I.codeOwner
              (sstoreAccountMap I.codeOwner
                (longDataWordsForwardFrom I.codeOwner σ clearCurrentBaseWord ⟨32⟩ ⟨128⟩
                  (clearCurrentHashAw (setHelperEntryAw len))
                  (clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart))
                  (len.toNat / 32))
                (longDataWordsLoopSlot clearCurrentBaseWord (len.toNat / 32))
                (longDataTailMaskedWord wordTail len))
              ⟨0⟩ (len * (⟨2⟩ : UInt256) + ⟨1⟩)
          have hforwardEvm :
              longDataWordsForwardFrom I.codeOwner σ clearCurrentBaseWord ⟨32⟩ ⟨128⟩
                (clearCurrentHashAw (setHelperEntryAw len))
                (clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart))
                (len.toNat / 32) = σ :=
            longDataWordsForwardFrom_absent_same
              (owner := I.codeOwner) (τ := σ) (slot := clearCurrentBaseWord)
              (stride := (⟨32⟩ : UInt256)) (ptr := (⟨128⟩ : UInt256))
              (aw := clearCurrentHashAw (setHelperEntryAw len))
              (mem := clearCurrentBaseMemFrom (setPaddedMem I.calldata len payloadStart))
              (fuel := len.toNat / 32) hmissingEvmI
          have hpostMap : evmPostMap = σ := by
            dsimp [evmPostMap]
            rw [hforwardEvm]
            rw [sstoreAccountMap_absent_same hmissingEvmI]
            exact sstoreAccountMap_absent_same hmissingEvmI
          let evmEvm1 : EVM.State := { evmStele0 with accountMap := evmPostMap }
          have hState : EVMStateEquiv evmEvm1 evmStele0 := by
            refine ⟨?_, ?_⟩
            · simp [evmEvm1]
            · simpa [evmEvm1, evmStele0, initState, hpostMap]
          have hret' :
              RDret fork stringStoreLiteBytecode (Sat256.ofUInt256 g)
                (initState σ σ₀ (Sat256.ofUInt256 g) A I)
                evmEvm1.accountMap
                (UInt256.toByteArray (UInt256.ofNat (setDecodedValueBytes I).size)) := by
            simpa [evmEvm1, evmPostMap, hpostMap, hretWord] using hret
          exact setRuntimeOfWriteEVMStateEq (hperm := by assumption) hcode hwv hret' hd hdec hwrite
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
          stringStoreLiteConfig.storageBackend.write { base := "current", steps := [] } .string (.bytes (setDecodedValueBytes I)) evmStele0 = .revert :=
        writeCurrentMalformedShort (evm := evmStele0)
          (header := currentLengthHeaderWord σ I)
          (value := setDecodedValueBytes I) hload hflag hbad
      have hbody := setBodyRevertsOfWrite (fork := fork)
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
          stringStoreLiteConfig.storageBackend.write { base := "current", steps := [] } .string (.bytes (setDecodedValueBytes I)) evmStele0 = .revert :=
        writeCurrentMalformedLong (evm := evmStele0)
          (header := currentLengthHeaderWord σ I)
          (value := setDecodedValueBytes I) hload hflag hbadLong
      have hbody := setBodyRevertsOfWrite (fork := fork)
        (evm := evmStele0) (value := setDecodedValueBytes I)
        (by simp [evmStele0, initState]; exact hwv) hwrite
      exact hrev.reEquivExecutionRevert hcode hd hdec hbody
    · let oldLen : UInt256 := UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩
      have haccStele0 :
          ∃ acc, evmStele0.accountMap.get? evmStele0.executionEnv.codeOwner = some acc := by
        cases hacc : evmStele0.accountMap.get? evmStele0.executionEnv.codeOwner with
        | some acc => exact ⟨acc, rfl⟩
        | none =>
            have hloadZero :
                Stele.EVM.storageLoad evmStele0 evmStele0.executionEnv.codeOwner ⟨0⟩ =
                  ⟨0⟩ := by
              simp [-Std.ExtTreeMap.get?_eq_getElem?, Stele.EVM.storageLoad,
                State.lookupAccount, Option.option, hacc]
            have hheaderZero : currentLengthHeaderWord σ I = ⟨0⟩ := by
              exact hload.symm.trans hloadZero
            exact False.elim (hflag (by rw [hheaderZero]; native_decide))
      obtain ⟨accStele0, haccStele0⟩ := haccStele0
      let evmStele1 : EVM.State :=
        Stele.EVM.storageStore
          (writeSolidityBytesDataWordsFrom
            (clearSolidityBytesDataWordsFrom evmStele0
              ⟨0⟩ (solidityBytesDataWordCount (setDecodedValueBytes I).size)
              (solidityBytesDataWordCount oldLen.toNat -
                solidityBytesDataWordCount (setDecodedValueBytes I).size))
            ⟨0⟩ (setDecodedValueBytes I) 0
            (solidityBytesDataWordCount (setDecodedValueBytes I).size))
          (writeSolidityBytesDataWordsFrom
            (clearSolidityBytesDataWordsFrom evmStele0
              ⟨0⟩ (solidityBytesDataWordCount (setDecodedValueBytes I).size)
              (solidityBytesDataWordCount oldLen.toNat -
                solidityBytesDataWordCount (setDecodedValueBytes I).size))
            ⟨0⟩ (setDecodedValueBytes I) 0
            (solidityBytesDataWordCount (setDecodedValueBytes I).size)).executionEnv.codeOwner
          ⟨0⟩ (solidityBytesHeaderWord (setDecodedValueBytes I).size)
      have hdataWrite :
          Stele.EVM.storageStore
            (writeSolidityBytesDataWordsFrom
              (clearSolidityBytesDataWordsFrom
                (initState σ σ₀ (Sat256.ofUInt256 g) A I)
                ⟨0⟩ (solidityBytesDataWordCount (setDecodedValueBytes I).size)
                (solidityBytesDataWordCount
                  (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩).toNat -
                  solidityBytesDataWordCount (setDecodedValueBytes I).size))
              ⟨0⟩ (setDecodedValueBytes I) 0
              (solidityBytesDataWordCount (setDecodedValueBytes I).size))
            (writeSolidityBytesDataWordsFrom
              (clearSolidityBytesDataWordsFrom
                (initState σ σ₀ (Sat256.ofUInt256 g) A I)
                ⟨0⟩ (solidityBytesDataWordCount (setDecodedValueBytes I).size)
                (solidityBytesDataWordCount
                  (UInt256.div (currentLengthHeaderWord σ I) ⟨2⟩).toNat -
                  solidityBytesDataWordCount (setDecodedValueBytes I).size))
              ⟨0⟩ (setDecodedValueBytes I) 0
              (solidityBytesDataWordCount (setDecodedValueBytes I).size)).executionEnv.codeOwner
            ⟨0⟩ (solidityBytesHeaderWord (setDecodedValueBytes I).size) =
              evmStele1 := by
        simp [evmStele1, evmStele0, oldLen, initState]
      have hsplit :=
        stringStoreLiteX_setLongValueLongValidResidual (fork := fork) hcode hsize hwv hsel
          hsz36 hhi hoffMax hlenWord hsizeSign hlenMax hpayload hvalueNonempty
          hnewShort hflag hbadLong accStele0 haccStele0 evmStele1
          (by simpa [oldLen] using hdataWrite)
      have hwrite₀ :=
        writeCurrentLongFromLongPrepared (evm := evmStele0)
          (header := currentLengthHeaderWord σ I) (len := oldLen)
          (value := setDecodedValueBytes I)
          hvalueSizeLong hload hflag rfl (by simpa [oldLen] using hbadLong)
      have hwrite :
          stringStoreLiteConfig.storageBackend.write { base := "current", steps := [] } .string (.bytes (setDecodedValueBytes I)) evmStele0 = .ok evmStele1 := by
        simpa [evmStele1, evmStele0, oldLen, initState] using hwrite₀
      by_cases hperm : I.perm = true
      swap
      · have hpf : I.perm = false := by simpa using hperm
        exact setRuntimeStaticOfWrite hcode hwv hpf (permSplit_false hpf hsplit) hd hdec hwrite
      obtain ⟨evmEvm1, hState, hret⟩ := permSplit_true hperm hsplit
      exact setRuntimeOfWriteEVMStateEq (hperm := by assumption) hcode hwv hret hd hdec hwrite
        rfl hState.accountMap henc


end StringStoreLite
