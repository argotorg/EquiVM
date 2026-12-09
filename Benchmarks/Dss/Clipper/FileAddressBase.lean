import Benchmarks.Dss.Clipper.Rely
import Benchmarks.Dss.Clipper.FileDecode
import Reasoning.ABIComposite

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
open Benchmarks.Dss.Clipper.Immutables

namespace Benchmarks.Dss.Clipper

set_option linter.unusedTactic false

/-! ## `file(bytes32,address)` -/

abbrev clipperFileAddressWhat (I : ExecutionEnv) : List UInt8 :=
  (I.calldata.toList.drop 4).take 32

abbrev clipperFileAddressDataWord (I : ExecutionEnv) : UInt256 :=
  calldataWord I.calldata 36

abbrev clipperFileAddressDataMaskedWord (I : ExecutionEnv) : UInt256 :=
  UInt256.land solcAddrMask (clipperFileAddressDataWord I)

abbrev clipperFileAddressData (I : ExecutionEnv) : AccountAddress :=
  AccountAddress.ofNat (clipperFileAddressDataWord I).toNat

abbrev clipperFileAddressSpotterBytes : List UInt8 :=
  [115, 112, 111, 116, 116, 101, 114] ++ zeroPad25

abbrev clipperFileAddressDogBytes : List UInt8 :=
  [100, 111, 103] ++ zeroPad29

abbrev clipperFileAddressVowBytes : List UInt8 :=
  [118, 111, 119] ++ zeroPad29

abbrev clipperFileAddressCalcBytes : List UInt8 :=
  [99, 97, 108, 99] ++ zeroPad28

abbrev clipperFileAddressLocals (I : ExecutionEnv) : Store :=
  ((∅ : Store).insert "what" (.fixedBytes bytes32Width (clipperFileAddressWhat I))).insert
    "data" (.address (clipperFileAddressData I))

/-- The storage map after `locked = 1`. -/
def clipperFileAddressLockedSlots (s : SlotMap) : SlotMap :=
  s.store ⟨13⟩ ⟨1⟩

/-- The storage map after `file(what, data)` wrote the address `data` at `slot`. -/
def clipperFileAddressSlots (s : SlotMap) (slot data : UInt256) : SlotMap :=
  ((clipperFileAddressLockedSlots s).store slot
      (setAddressOffset0Word ((clipperFileAddressLockedSlots s).load slot) data)).store
    ⟨13⟩ ⟨0⟩

theorem clipperFileAddressWhat_length {I : ExecutionEnv} (hsz36 : 36 ≤ I.calldata.size) :
    (clipperFileAddressWhat I).length = 32 := by
  simp [clipperFileAddressWhat, List.length_take, List.length_drop, byteArray_toList_eq]
  omega

theorem clipperFileAddressWhatWord_eq {I : ExecutionEnv} (hsz36 : 36 ≤ I.calldata.size) :
    ABI.bytesToWord (clipperFileAddressWhat I) = calldataWord I.calldata 4 := by
  simpa [clipperFileAddressWhat] using decode_word_at_eq I.calldata 4 (by omega) (by norm_num)

theorem clipperFileAddressWhat_eq_of_word_eq {I : ExecutionEnv} {bs : List UInt8}
    (hsz36 : 36 ≤ I.calldata.size) (hword : calldataWord I.calldata 4 = ABI.bytesToWord bs)
    (hbsLen : bs.length = 32) :
    clipperFileAddressWhat I = bs := by
  have hto := toBytesBE_bytesToWord_of_length (bs := clipperFileAddressWhat I)
    (clipperFileAddressWhat_length (I := I) hsz36)
  rw [clipperFileAddressWhatWord_eq (I := I) hsz36, hword] at hto
  exact hto.symm.trans (toBytesBE_bytesToWord_of_length (bs := bs) hbsLen)

theorem clipperFileAddressWhatWord_ne_of_bytes_ne {I : ExecutionEnv} {bs : List UInt8}
    (hsz36 : 36 ≤ I.calldata.size) (hneq : clipperFileAddressWhat I ≠ bs)
    (hbsLen : bs.length = 32) :
    calldataWord I.calldata 4 ≠ ABI.bytesToWord bs := by
  intro hword
  exact hneq (clipperFileAddressWhat_eq_of_word_eq hsz36 hword hbsLen)

theorem clipperFileAddressDataMaskedWord_canonical (I : ExecutionEnv) :
    (clipperFileAddressDataMaskedWord I).toNat < EVM.addressModulus := by
  unfold clipperFileAddressDataMaskedWord
  rw [u256_land_comm solcAddrMask (clipperFileAddressDataWord I)]
  exact solcAddrMask_result_canonical (clipperFileAddressDataWord I)

theorem clipperFileAddressData_value_masked (I : ExecutionEnv) :
    (.address (clipperFileAddressData I) : Value) =
      .address (AccountAddress.ofNat (clipperFileAddressDataMaskedWord I).toNat) := by
  simpa [clipperFileAddressData, clipperFileAddressDataMaskedWord,
    clipperFileAddressDataWord] using
    (solcAddressValue_masked (calldataWord I.calldata 36))

theorem clipperDecode_fileAddress_ok {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size) :
    config.externalABI.decodeCalldata? (fileAddressTransition.params.map Param.name)
      (transitionSignature fileAddressTransition).paramTypes I.calldata =
        some (clipperFileAddressLocals I) := by
  simpa [config, fileAddressTransition, bytes32, bytes32Width, addr,
    clipperFileAddressLocals, clipperFileAddressWhat, clipperFileAddressData, abiBytes32,
    abiBytes32Width, abiAddress] using
    (decodeCalldata_legacyBytes32_address_ok (cd := I.calldata) (x := "what")
      (y := "data") hsz68)

theorem clipperDecode_fileAddress_none_short {I : ExecutionEnv}
    (hsz4 : 4 ≤ I.calldata.size) (hshort : I.calldata.size < 68) :
    config.externalABI.decodeCalldata? (fileAddressTransition.params.map Param.name)
      (transitionSignature fileAddressTransition).paramTypes I.calldata = none := by
  simpa [config, fileAddressTransition, bytes32, bytes32Width, addr, abiBytes32,
    abiBytes32Width, abiAddress] using
    (decodeCalldata_legacyBytes32_address_none_short (cd := I.calldata) (x := "what")
      (y := "data") hsz4 hshort)

theorem clipperFileAddressSelectorWord {I : ExecutionEnv} (hsz : 4 ≤ I.calldata.size)
    (hsel : selIs I (clipperSelBytes 10)) :
    clipperSelWord I = clipperSelNat 10 := by
  simpa [clipperSelWord, solcSelectorWord, clipperSelNat] using
    solcSelectorWord_eq_of_beq I hsz 0xd4 0xe8 0xbe 0x83 (clipperSelNat 10)
      (by native_decide) (by simpa [clipperSelBytes, selIs] using hsel)

theorem clipperDispatch_fileAddress {I : ExecutionEnv}
    (hsel : selIs I (clipperSelBytes 10)) :
    dispatchMsg contract I.calldata = some fileAddressTransition := by
  refine dispatchMsg_eq_some_of_split (contract := contract)
    (pre :=
      [activeTransition, bufTransition, calcTransition, chipTransition, chostTransition,
        countTransition, cuspTransition, denyTransition, dogTransition, fileUintTransition])
    (post :=
      [getStatusTransition, ilkTransition, kickTransition, kicksTransition, listTransition,
        redoTransition, relyTransition, salesTransition, spotterTransition, stoppedTransition,
        tailTransition, takeTransition, tipTransition, upchostTransition, vatTransition,
        vowTransition, wardsTransition, yankTransition])
    (ti := fileAddressTransition) (cd := I.calldata) (by rfl) ?_ ?_ ?_ (by rfl)
  · rfl
  · intro t ht
    simp only [List.mem_cons, List.mem_nil_iff] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hfalse
    · rw [selectorOf, activeSelectorBytes, ← byteArray_eq_of_beq hsel]
      native_decide
    · rw [selectorOf, bufSelectorBytes, ← byteArray_eq_of_beq hsel]
      native_decide
    · rw [selectorOf, calcSelectorBytes, ← byteArray_eq_of_beq hsel]
      native_decide
    · rw [selectorOf, chipSelectorBytes, ← byteArray_eq_of_beq hsel]
      native_decide
    · rw [selectorOf, chostSelectorBytes, ← byteArray_eq_of_beq hsel]
      native_decide
    · rw [selectorOf, countSelectorBytes, ← byteArray_eq_of_beq hsel]
      native_decide
    · rw [selectorOf, cuspSelectorBytes, ← byteArray_eq_of_beq hsel]
      native_decide
    · rw [selectorOf, denySelectorBytes, ← byteArray_eq_of_beq hsel]
      native_decide
    · rw [selectorOf, dogSelectorBytes, ← byteArray_eq_of_beq hsel]
      native_decide
    · rw [selectorOf, fileUintSelectorBytes, ← byteArray_eq_of_beq hsel]
      native_decide
    · cases hfalse
  · rw [selectorOf, fileAddressSelectorBytes]
    simpa [clipperSelBytes] using hsel

set_option maxHeartbeats 1000000 in
theorem clipperReachFileAddressBody {σ σ₀ A I} {g : Sat256}
    (v : ClipperImmutables) {code : ByteArray}
    (hpatch : patchRuntime clipperBytecode (patches v) = some code)
    (hcode : I.code = code) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I (clipperSelBytes 10)) :
    ∃ k C, RD code I g (initState σ σ₀ g A I) (⟨1365⟩ : UInt256)
      [clipperSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, h32⟩ := clipperReachRoot
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g) v hpatch hcode hwv hsz hsize
  have hword := clipperFileAddressSelectorWord hsz hsel
  have h43 := RD.selectorSplitNotTakenPush2 (pc := (⟨32⟩ : UInt256))
    (next := (⟨43⟩ : UInt256)) (pivot := clipperSelNat 20)
    (tgt := (⟨260⟩ : UInt256)) h32
    (by change decode code (⟨32⟩ : UInt256) = some (.DUP1, .none); clipper_decode)
    (by
      change decode code (selArmPush4Pc (⟨32⟩ : UInt256)) =
        some (.Push .PUSH4, some (clipperSelNat 20, 4))
      clipper_decode)
    (by change decode code (selArmEqPc (⟨32⟩ : UInt256)) = some (.GT, .none); clipper_decode)
    (by decide)
    (by
      change decode code (selArmPushTgtPc (⟨32⟩ : UInt256)) =
        some (.Push .PUSH2, some (⟨260⟩, 2))
      clipper_decode)
    (by
      change decode code (selArmJumpiPc (⟨32⟩ : UInt256) 2) = some (.JUMPI, .none)
      clipper_decode)
    (by rw [hword]; native_decide)
    (by native_decide)
    (by simp)
  have h54 := RD.selectorSplitNotTakenPush2 (pc := (⟨43⟩ : UInt256))
    (next := (⟨54⟩ : UInt256)) (pivot := clipperSelNat 3)
    (tgt := (⟨162⟩ : UInt256)) h43
    (by change decode code (⟨43⟩ : UInt256) = some (.DUP1, .none); clipper_decode)
    (by
      change decode code (selArmPush4Pc (⟨43⟩ : UInt256)) =
        some (.Push .PUSH4, some (clipperSelNat 3, 4))
      clipper_decode)
    (by change decode code (selArmEqPc (⟨43⟩ : UInt256)) = some (.GT, .none); clipper_decode)
    (by decide)
    (by
      change decode code (selArmPushTgtPc (⟨43⟩ : UInt256)) =
        some (.Push .PUSH2, some (⟨162⟩, 2))
      clipper_decode)
    (by
      change decode code (selArmJumpiPc (⟨43⟩ : UInt256) 2) = some (.JUMPI, .none)
      clipper_decode)
    (by rw [hword]; native_decide)
    (by native_decide)
    (by simp)
  have h65 := RD.selectorSplitNotTakenPush2 (pc := (⟨54⟩ : UInt256))
    (next := (⟨65⟩ : UInt256)) (pivot := clipperSelNat 12)
    (tgt := (⟨113⟩ : UInt256)) h54
    (by change decode code (⟨54⟩ : UInt256) = some (.DUP1, .none); clipper_decode)
    (by
      change decode code (selArmPush4Pc (⟨54⟩ : UInt256)) =
        some (.Push .PUSH4, some (clipperSelNat 12, 4))
      clipper_decode)
    (by change decode code (selArmEqPc (⟨54⟩ : UInt256)) = some (.GT, .none); clipper_decode)
    (by decide)
    (by
      change decode code (selArmPushTgtPc (⟨54⟩ : UInt256)) =
        some (.Push .PUSH2, some (⟨113⟩, 2))
      clipper_decode)
    (by
      change decode code (selArmJumpiPc (⟨54⟩ : UInt256) 2) = some (.JUMPI, .none)
      clipper_decode)
    (by rw [hword]; native_decide)
    (by native_decide)
    (by simp)
  have h76 := RD.selectorArmNotTakenPush2 (pc := (⟨65⟩ : UInt256)) (next := (⟨76⟩ : UInt256))
    (sel := clipperSelNat 12) (tgt := (⟨1349⟩ : UInt256)) h65
    (by change decode code (⟨65⟩ : UInt256) = some (.DUP1, .none); clipper_decode)
    (by
      change decode code (selArmPush4Pc (⟨65⟩ : UInt256)) =
        some (.Push .PUSH4, some (clipperSelNat 12, 4))
      clipper_decode)
    (by change decode code (selArmEqPc (⟨65⟩ : UInt256)) = some (.EQ, .none); clipper_decode)
    (by decide)
    (by
      change decode code (selArmPushTgtPc (⟨65⟩ : UInt256)) =
        some (.Push .PUSH2, some (⟨1349⟩, 2))
      clipper_decode)
    (by
      change decode code (selArmJumpiPc (⟨65⟩ : UInt256) 2) = some (.JUMPI, .none)
      clipper_decode)
    (by rw [hword]; native_decide)
    (by native_decide)
    (by simp)
  have h87 := RD.selectorArmNotTakenPush2 (pc := (⟨76⟩ : UInt256)) (next := (⟨87⟩ : UInt256))
    (sel := clipperSelNat 14) (tgt := (⟨1357⟩ : UInt256)) h76
    (by change decode code (⟨76⟩ : UInt256) = some (.DUP1, .none); clipper_decode)
    (by
      change decode code (selArmPush4Pc (⟨76⟩ : UInt256)) =
        some (.Push .PUSH4, some (clipperSelNat 14, 4))
      clipper_decode)
    (by change decode code (selArmEqPc (⟨76⟩ : UInt256)) = some (.EQ, .none); clipper_decode)
    (by decide)
    (by
      change decode code (selArmPushTgtPc (⟨76⟩ : UInt256)) =
        some (.Push .PUSH2, some (⟨1357⟩, 2))
      clipper_decode)
    (by
      change decode code (selArmJumpiPc (⟨76⟩ : UInt256) 2) = some (.JUMPI, .none)
      clipper_decode)
    (by rw [hword]; native_decide)
    (by native_decide)
    (by simp)
  have h1365 := RD.selectorArmTakenPush2 (pc := (⟨87⟩ : UInt256)) (sel := clipperSelNat 10)
    (tgt := (⟨1365⟩ : UInt256)) h87
    (by change decode code (⟨87⟩ : UInt256) = some (.DUP1, .none); clipper_decode)
    (by
      change decode code (selArmPush4Pc (⟨87⟩ : UInt256)) =
        some (.Push .PUSH4, some (clipperSelNat 10, 4))
      clipper_decode)
    (by change decode code (selArmEqPc (⟨87⟩ : UInt256)) = some (.EQ, .none); clipper_decode)
    (by decide)
    (by
      change decode code (selArmPushTgtPc (⟨87⟩ : UInt256)) =
        some (.Push .PUSH2, some (⟨1365⟩, 2))
      clipper_decode)
    (by
      change decode code (selArmJumpiPc (⟨87⟩ : UInt256) 2) = some (.JUMPI, .none)
      clipper_decode)
    (by rw [hword]; native_decide)
    (clipperJumpDestBeforeFirstPatch v hpatch (⟨1365⟩ : UInt256) (by native_decide))
    (by simp)
  exact ⟨_, _, h1365⟩

theorem clipperFileAddressLocals_get_what (I : ExecutionEnv) :
    (clipperFileAddressLocals I).get? "what" =
      some (.fixedBytes bytes32Width (clipperFileAddressWhat I)) := by
  rw [clipperFileAddressLocals, store_get_ne _ _ (by decide), store_get_self]

theorem clipperFileAddressLocals_get_data (I : ExecutionEnv) :
    (clipperFileAddressLocals I).get? "data" =
      some (.address (clipperFileAddressData I)) := by
  rw [clipperFileAddressLocals, store_get_self]

theorem clipperFileAddressLocals_get_base_none (I : ExecutionEnv)
    {name : Ident} (hwhat : name ≠ "what") (hdata : name ≠ "data") :
    (clipperFileAddressLocals I).get? name = none := by
  have hdataBeq : ("data" == name) = false := by
    exact beq_eq_false_iff_ne.mpr (by intro h; exact hdata h.symm)
  have hwhatBeq : ("what" == name) = false := by
    exact beq_eq_false_iff_ne.mpr (by intro h; exact hwhat h.symm)
  unfold clipperFileAddressLocals
  rw [store_get_ne _ _ hdataBeq, store_get_ne _ _ hwhatBeq]
  simp

theorem evalExpr_clipperFileAddress_data {v : ClipperImmutables} {evm : EVM.State}
    {I : ExecutionEnv} {locals : Store}
    (h : locals.get? "data" = some (.address (clipperFileAddressData I))) :
    evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evm (.var "data") =
      .ok (.address (clipperFileAddressData I)) := by
  rw [evalExpr?]
  change EvalResult.ofOption EvalError.unboundVariable (locals.get? "data") =
    .ok (.address (clipperFileAddressData I))
  rw [h]
  rfl

theorem evalExpr_clipperFileAddress_what_eq_true {v : ClipperImmutables}
    {evm : EVM.State} {I : ExecutionEnv} {locals : Store} {bs : List UInt8}
    (hget : locals.get? "what" = some (.fixedBytes bytes32Width (clipperFileAddressWhat I)))
    (hwhat : clipperFileAddressWhat I = bs) :
    evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evm
      (.binary .eq (.var "what") (.fixedBytesLit bytes32Width bs)) = .ok (.bool true) := by
  have hvar :
      evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evm (.var "what") =
        .ok (.fixedBytes bytes32Width (clipperFileAddressWhat I)) := by
    rw [evalExpr?]
    change EvalResult.ofOption EvalError.unboundVariable (locals.get? "what") =
      .ok (.fixedBytes bytes32Width (clipperFileAddressWhat I))
    rw [hget]
    rfl
  rw [evalExpr?]
  simp only [hvar, EvalResult.bind, bind]
  simp [evalExpr?, evalBinaryOp?, hwhat]
  all_goals decide

theorem evalExpr_clipperFileAddress_what_eq_false {v : ClipperImmutables}
    {evm : EVM.State} {I : ExecutionEnv} {locals : Store} {bs : List UInt8}
    (hget : locals.get? "what" = some (.fixedBytes bytes32Width (clipperFileAddressWhat I)))
    (hwhat : clipperFileAddressWhat I ≠ bs) :
    evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evm
      (.binary .eq (.var "what") (.fixedBytesLit bytes32Width bs)) = .ok (.bool false) := by
  have hvar :
      evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evm (.var "what") =
        .ok (.fixedBytes bytes32Width (clipperFileAddressWhat I)) := by
    rw [evalExpr?]
    change EvalResult.ofOption EvalError.unboundVariable (locals.get? "what") =
      .ok (.fixedBytes bytes32Width (clipperFileAddressWhat I))
    rw [hget]
    rfl
  rw [evalExpr?]
  simp only [hvar, EvalResult.bind, bind]
  simp [evalExpr?, evalBinaryOp?, hwhat]
  all_goals decide

theorem evalStorageRef_clipperFileAddress_auth (v : ClipperImmutables) (evm : EVM.State)
    (I : ExecutionEnv) (hsrc : evm.executionEnv.source = I.source) :
    evalStorageRef config { contract := contract, locals := clipperFileAddressLocals I, immutables := immStore v }
      evm (wardsRef sender) = .ok (clipperRelyAuthEvaledRef I) := by
  simp [evalStorageRef, evalStorageRefStep, wardsRef, sender, envValue,
    clipperRelyAuthEvaledRef, clipperRelyAuthKey, hsrc, valueToKey?, EvalResult.bind,
    EvalResult.ofOption, bind, pure, evalExpr?]

section Stele

variable {evm₀ : EVM.State}

theorem evalExpr_clipperFileAddress_wards_sender (v : ClipperImmutables)
    (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv)
    (hsrc : evm₀.executionEnv.source = I.source) :
    evalExpr? config { contract := contract, locals := clipperFileAddressLocals I, immutables := immStore v }
      (evm₀.setStorage s) (.storage (wardsRef sender)) =
        .ok (.int (Int.ofNat (s.load (clipperRelyAuthStorageSlot I)).toNat)) := by
  exact evalExpr_storage_scalar_value (hbackend := rfl)
    (cfg := config)
    (stele := { contract := contract, locals := clipperFileAddressLocals I, immutables := immStore v })
    (slot := wardsRef sender)
    (er := clipperRelyAuthEvaledRef I)
    (t := .int uint256Int)
    (loc := wordLoc (clipperRelyAuthStorageSlot I))
    (hbase := by
      exact clipperFileAddressLocals_get_base_none I (by native_decide) (by native_decide))
    (her := evalStorageRef_clipperFileAddress_auth v _ I (by simpa using hsrc))
    (hty := by simp [storageTypeAt?, storageTypeStep?, contract, storageDecls, uint256St])
    (hloc := by rfl)
    (hload := by
      rw [storage_setStorage hex]
      exact storageLocLoad_uint256 s (clipperRelyAuthStorageSlot I))

theorem evalExpr_clipperFileAddress_auth_true (v : ClipperImmutables)
    (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv)
    (hsrc : evm₀.executionEnv.source = I.source)
    (hload : s.load (clipperRelyAuthStorageSlot I) = ⟨1⟩) :
    evalExpr? config { contract := contract, locals := clipperFileAddressLocals I, immutables := immStore v }
      (evm₀.setStorage s)
      (.binary .eq (.storage (wardsRef sender)) (.intLit 1)) = .ok (.bool true) := by
  have hstorage := evalExpr_clipperFileAddress_wards_sender v hex s I hsrc
  rw [hload] at hstorage
  simp only [evalExpr?, hstorage, EvalResult.bind, bind, pure]
  rfl

theorem evalExpr_clipperFileAddress_auth_false (v : ClipperImmutables)
    (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv)
    (hsrc : evm₀.executionEnv.source = I.source)
    (hload : s.load (clipperRelyAuthStorageSlot I) ≠ ⟨1⟩) :
    evalExpr? config { contract := contract, locals := clipperFileAddressLocals I, immutables := immStore v }
      (evm₀.setStorage s)
      (.binary .eq (.storage (wardsRef sender)) (.intLit 1)) = .ok (.bool false) := by
  have hstorage := evalExpr_clipperFileAddress_wards_sender v hex s I hsrc
  have hne :
      Value.int (Int.ofNat (s.load (clipperRelyAuthStorageSlot I)).toNat) ≠
        Value.int 1 := by
    intro hbad
    rw [Value.int.injEq] at hbad
    apply hload
    exact uInt256_toNat_eq_one (Int.ofNat.inj hbad)
  have hbeq :
      (Value.int (Int.ofNat (s.load (clipperRelyAuthStorageSlot I)).toNat) ==
        Value.int 1) = false := by
    exact beq_eq_false_iff_ne.mpr hne
  simp only [evalExpr?, hstorage, EvalResult.bind, bind, pure]
  change evalBinaryOp? BinaryOp.eq
      (Value.int (Int.ofNat (s.load (clipperRelyAuthStorageSlot I)).toNat))
      (Value.int 1) = .ok (.bool false)
  simp only [evalBinaryOp?]
  rw [hbeq]

theorem evalStorageRef_clipperFileAddress_locked (v : ClipperImmutables) (evm : EVM.State)
    (I : ExecutionEnv) :
    evalStorageRef config { contract := contract, locals := clipperFileAddressLocals I, immutables := immStore v }
      evm lockedRef = .ok { base := "locked", steps := [] } := by
  simp [lockedRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind]

theorem evalExpr_clipperFileAddress_locked (v : ClipperImmutables)
    (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv) :
    evalExpr? config { contract := contract, locals := clipperFileAddressLocals I, immutables := immStore v }
      (evm₀.setStorage s) (.storage lockedRef) =
        .ok (.int (Int.ofNat (s.load ⟨13⟩).toNat)) := by
  exact evalExpr_storage_scalar_value (hbackend := rfl)
    (cfg := config)
    (stele := { contract := contract, locals := clipperFileAddressLocals I, immutables := immStore v })
    (slot := lockedRef)
    (er := { base := "locked", steps := [] })
    (t := .int uint256Int)
    (loc := wordLoc ⟨13⟩)
    (hbase := by
      exact clipperFileAddressLocals_get_base_none I (by native_decide) (by native_decide))
    (her := evalStorageRef_clipperFileAddress_locked v _ I)
    (hty := by simp [storageTypeAt?, contract, storageDecls, uint256St])
    (hloc := by rfl)
    (hload := by
      rw [storage_setStorage hex]
      exact storageLocLoad_uint256 s ⟨13⟩)

theorem evalExpr_clipperFileAddress_locked_zero_true (v : ClipperImmutables)
    (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv)
    (hload : s.load ⟨13⟩ = ⟨0⟩) :
    evalExpr? config { contract := contract, locals := clipperFileAddressLocals I, immutables := immStore v }
      (evm₀.setStorage s)
      (.binary .eq (.storage lockedRef) (.intLit 0)) = .ok (.bool true) := by
  have hstorage := evalExpr_clipperFileAddress_locked v hex s I
  rw [hload] at hstorage
  simp only [evalExpr?, hstorage, EvalResult.bind, bind, pure]
  rfl

theorem evalExpr_clipperFileAddress_locked_zero_false (v : ClipperImmutables)
    (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv)
    (hload : s.load ⟨13⟩ ≠ ⟨0⟩) :
    evalExpr? config { contract := contract, locals := clipperFileAddressLocals I, immutables := immStore v }
      (evm₀.setStorage s)
      (.binary .eq (.storage lockedRef) (.intLit 0)) = .ok (.bool false) := by
  have hstorage := evalExpr_clipperFileAddress_locked v hex s I
  have hne :
      Value.int (Int.ofNat (s.load ⟨13⟩).toNat) ≠ Value.int 0 := by
    intro hbad
    rw [Value.int.injEq] at hbad
    apply hload
    exact uint256_toNat_eq_zero (Int.ofNat.inj hbad)
  have hbeq :
      (Value.int (Int.ofNat (s.load ⟨13⟩).toNat) == Value.int 0) = false := by
    exact beq_eq_false_iff_ne.mpr hne
  simp only [evalExpr?, hstorage, EvalResult.bind, bind, pure]
  change evalBinaryOp? BinaryOp.eq
      (Value.int (Int.ofNat (s.load ⟨13⟩).toNat)) (Value.int 0) = .ok (.bool false)
  simp only [evalBinaryOp?]
  rw [hbeq]

theorem assign_clipperFileAddress_locked (v : ClipperImmutables)
    (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv) (value : UInt256) :
    assignStorageRef? config { contract := contract, locals := clipperFileAddressLocals I, immutables := immStore v }
      (evm₀.setStorage s) .storage lockedRef (.int (Int.ofNat value.toNat)) =
        .ok ({ contract := contract, locals := clipperFileAddressLocals I, immutables := immStore v },
          evm₀.setStorage (s.store ⟨13⟩ value)) := by
  apply assignStorageRef_storage_scalar (hbackend := rfl)
      (ty := uint256St)
      (loc := wordLoc ⟨13⟩) (hleaf := by first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
      (hbase := by
        exact clipperFileAddressLocals_get_base_none I (by native_decide) (by native_decide))
      (her := evalStorageRef_clipperFileAddress_locked v _ I)
      (hty := by simp [storageTypeAt?, contract, storageDecls, uint256St])
      (hloc := by rfl)
  exact storageLocStore_threaded hex (storageLocStore_uint256 s ⟨13⟩ value)

theorem assign_clipperFileAddress_spotter (v : ClipperImmutables)
    (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv) :
    assignStorageRef? config { contract := contract, locals := clipperFileAddressLocals I, immutables := immStore v }
      (evm₀.setStorage s) .storage spotterRef (.address (clipperFileAddressData I)) =
        .ok ({ contract := contract, locals := clipperFileAddressLocals I, immutables := immStore v },
          evm₀.setStorage
            (s.store ⟨3⟩
              (setAddressOffset0Word (s.load ⟨3⟩) (clipperFileAddressDataMaskedWord I)))) := by
  rw [clipperFileAddressData_value_masked I]
  apply assignStorageRef_storage_scalar_value (hbackend := rfl)
      (ty := addrSt)
      (er := ({ base := "spotter", steps := [] } : EvaledStorageRef))
      (loc := addrLoc ⟨3⟩) (hleaf := by exact Or.inl ⟨_, rfl⟩)
      (hbase := clipperFileAddressLocals_get_base_none I
        (by native_decide) (by native_decide))
      (her := by simp [spotterRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
      (hty := by simp [storageTypeAt?, contract, storageDecls, addrSt])
      (hloc := by rfl)
  exact storageLocStore_threaded hex
    (storageLocStore_address_offset0 s ⟨3⟩ (clipperFileAddressDataMaskedWord I)
      (clipperFileAddressDataMaskedWord_canonical I))

theorem assign_clipperFileAddress_dog (v : ClipperImmutables)
    (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv) :
    assignStorageRef? config { contract := contract, locals := clipperFileAddressLocals I, immutables := immStore v }
      (evm₀.setStorage s) .storage dogRef (.address (clipperFileAddressData I)) =
        .ok ({ contract := contract, locals := clipperFileAddressLocals I, immutables := immStore v },
          evm₀.setStorage
            (s.store ⟨1⟩
              (setAddressOffset0Word (s.load ⟨1⟩) (clipperFileAddressDataMaskedWord I)))) := by
  rw [clipperFileAddressData_value_masked I]
  apply assignStorageRef_storage_scalar_value (hbackend := rfl)
      (ty := addrSt)
      (er := ({ base := "dog", steps := [] } : EvaledStorageRef))
      (loc := addrLoc ⟨1⟩) (hleaf := by exact Or.inl ⟨_, rfl⟩)
      (hbase := clipperFileAddressLocals_get_base_none I
        (by native_decide) (by native_decide))
      (her := by simp [dogRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
      (hty := by simp [storageTypeAt?, contract, storageDecls, addrSt])
      (hloc := by rfl)
  exact storageLocStore_threaded hex
    (storageLocStore_address_offset0 s ⟨1⟩ (clipperFileAddressDataMaskedWord I)
      (clipperFileAddressDataMaskedWord_canonical I))

theorem assign_clipperFileAddress_vow (v : ClipperImmutables)
    (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv) :
    assignStorageRef? config { contract := contract, locals := clipperFileAddressLocals I, immutables := immStore v }
      (evm₀.setStorage s) .storage vowRef (.address (clipperFileAddressData I)) =
        .ok ({ contract := contract, locals := clipperFileAddressLocals I, immutables := immStore v },
          evm₀.setStorage
            (s.store ⟨2⟩
              (setAddressOffset0Word (s.load ⟨2⟩) (clipperFileAddressDataMaskedWord I)))) := by
  rw [clipperFileAddressData_value_masked I]
  apply assignStorageRef_storage_scalar_value (hbackend := rfl)
      (ty := addrSt)
      (er := ({ base := "vow", steps := [] } : EvaledStorageRef))
      (loc := addrLoc ⟨2⟩) (hleaf := by exact Or.inl ⟨_, rfl⟩)
      (hbase := clipperFileAddressLocals_get_base_none I
        (by native_decide) (by native_decide))
      (her := by simp [vowRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
      (hty := by simp [storageTypeAt?, contract, storageDecls, addrSt])
      (hloc := by rfl)
  exact storageLocStore_threaded hex
    (storageLocStore_address_offset0 s ⟨2⟩ (clipperFileAddressDataMaskedWord I)
      (clipperFileAddressDataMaskedWord_canonical I))

theorem assign_clipperFileAddress_calc (v : ClipperImmutables)
    (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv) :
    assignStorageRef? config { contract := contract, locals := clipperFileAddressLocals I, immutables := immStore v }
      (evm₀.setStorage s) .storage calcRef (.address (clipperFileAddressData I)) =
        .ok ({ contract := contract, locals := clipperFileAddressLocals I, immutables := immStore v },
          evm₀.setStorage
            (s.store ⟨4⟩
              (setAddressOffset0Word (s.load ⟨4⟩) (clipperFileAddressDataMaskedWord I)))) := by
  rw [clipperFileAddressData_value_masked I]
  apply assignStorageRef_storage_scalar_value (hbackend := rfl)
      (ty := addrSt)
      (er := ({ base := "calc", steps := [] } : EvaledStorageRef))
      (loc := addrLoc ⟨4⟩) (hleaf := by exact Or.inl ⟨_, rfl⟩)
      (hbase := clipperFileAddressLocals_get_base_none I
        (by native_decide) (by native_decide))
      (her := by simp [calcRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
      (hty := by simp [storageTypeAt?, contract, storageDecls, addrSt])
      (hloc := by rfl)
  exact storageLocStore_threaded hex
    (storageLocStore_address_offset0 s ⟨4⟩ (clipperFileAddressDataMaskedWord I)
      (clipperFileAddressDataMaskedWord_canonical I))

end Stele

end Benchmarks.Dss.Clipper
