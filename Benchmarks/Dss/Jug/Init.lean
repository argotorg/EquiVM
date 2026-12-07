import Benchmarks.Dss.Jug.FileDuty

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Benchmarks.Dss.Jug

/-! ## `init(bytes32)` -/

abbrev initLocals (I : ExecutionEnv) : Store :=
  (∅ : Store).insert "ilk" (.fixedBytes bytes32Width (fileDutyIlkBytes I))

abbrev initOne : UInt256 :=
  ⟨1000000000000000000000000000⟩

abbrev initTimestampWord (I : ExecutionEnv) : UInt256 :=
  UInt256.ofNat I.header.timestamp

theorem jugDecode_init_ok {I : ExecutionEnv} (hsz36 : 36 ≤ I.calldata.size) :
    config.externalABI.decodeCalldata? (initTransition.params.map Param.name)
      (transitionSignature initTransition).paramTypes I.calldata =
        some (initLocals I) := by
  simpa [config, initTransition, initLocals, fileDutyIlkBytes, bytes32, bytes32Width] using
    (decodeCalldataWithMode_legacyBytes32_ok (cd := I.calldata) (x := "ilk") hsz36)

theorem jugDecode_init_none_short {I : ExecutionEnv}
    (hsz4 : 4 ≤ I.calldata.size) (hshort : I.calldata.size < 36) :
    config.externalABI.decodeCalldata? (initTransition.params.map Param.name)
      (transitionSignature initTransition).paramTypes I.calldata = none := by
  simpa [config, initTransition, bytes32, bytes32Width] using
    (decodeCalldataWithMode_legacyBytes32_none_short (cd := I.calldata) (x := "ilk")
      hsz4 hshort)

theorem initLocals_get_ilk (I : ExecutionEnv) :
    (initLocals I).get? "ilk" =
      some (.fixedBytes bytes32Width (fileDutyIlkBytes I)) := by
  rw [initLocals, store_get_self]

theorem initLocals_get_wards (I : ExecutionEnv) :
    (initLocals I).get? "wards" = none := by
  rw [initLocals, store_get_ne _ _ (by decide)]
  simp

theorem initLocals_get_ilks (I : ExecutionEnv) :
    (initLocals I).get? "ilks" = none := by
  rw [initLocals, store_get_ne _ _ (by decide)]
  simp

theorem evalExpr_initTimestamp (evm : EVM.State) :
    evalExpr? config { contract := contract, locals := initLocals evm.executionEnv } evm
      (.env .timestamp) =
        .ok (.int (Int.ofNat (UInt256.ofNat evm.executionEnv.header.timestamp).toNat)) := by
  simp [evalExpr?, envValue, pure]

/-! ### Stele-side source execution

The body runs on the threaded state `setStorage evm₀ s`; `henv` pins its environment to `I`. -/

/-- The storage map after `ilks[ilk].duty = ONE`. -/
def initDutySlots (s : SlotMap) (I : ExecutionEnv) : SlotMap :=
  SlotMap.store s (fileDutyDutySlotFor I) initOne

/-- The storage map after `ilks[ilk].duty = ONE; ilks[ilk].rho = now`. -/
def initSlots (s : SlotMap) (I : ExecutionEnv) : SlotMap :=
  SlotMap.store (initDutySlots s I) (fileDutyRhoSlotFor I) (initTimestampWord I)

section Stele

variable {evm₀ : EVM.State}

theorem evalExpr_initStorageDuty (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv)
    (hsz36 : 36 ≤ I.calldata.size) :
    evalExpr? config { contract := contract, locals := initLocals I }
      (Stele.EVM.setStorage evm₀ s) (.storage (ilksF (.var "ilk") "duty")) =
        .ok (.int (Int.ofNat (SlotMap.load s (fileDutyDutySlotFor I)).toNat)) := by
  exact evalExpr_storage_scalar_value (hbackend := rfl)
    (cfg := config) (stele := { contract := contract, locals := initLocals I })
    (slot := ilksF (.var "ilk") "duty") (er := fileDutyDutyEvaledRef I)
    (t := .int uint256Int) (loc := wordLoc (fileDutyDutySlotFor I))
    (initLocals_get_ilks I)
    (by
      have hkeyLen : (fileDutyIlkBytes I).length = ↑bytes32Width + 1 := by
        simpa [bytes32Width] using fileDutyIlkBytes_length (I := I) hsz36
      simp [fileDutyDutyEvaledRef, fileDutyIlkKey, evalStorageRef, evalStorageRefSteps,
        evalStorageRefStep, ilksF, evalExpr?, valueToKey?,
        ← Std.HashMap.get?_eq_getElem?, initLocals_get_ilk I, EvalResult.ofOption,
        EvalResult.bind, pure, bind, hkeyLen])
    (by
      simp [fileDutyIlkKey, storageTypeAt?, storageTypeStep?, contract, storageDecls,
        IlkStructTy, uint256St])
    (by rfl)
    (by
      rw [storage_setStorage hex]
      exact storageLocLoad_uint256 s (fileDutyDutySlotFor I))

theorem evalExpr_initDutyEqZero_true (hex : CodeOwnerExists evm₀) (s : SlotMap)
    {I : ExecutionEnv} (hsz36 : 36 ≤ I.calldata.size)
    (hduty : SlotMap.load s (fileDutyDutySlotFor I) = ⟨0⟩) :
    evalExpr? config { contract := contract, locals := initLocals I }
      (Stele.EVM.setStorage evm₀ s)
      (.binary .eq (.storage (ilksF (.var "ilk") "duty")) (.intLit 0)) =
        .ok (.bool true) := by
  have hd := evalExpr_initStorageDuty hex s I hsz36
  have hval :
      (Value.int (Int.ofNat (SlotMap.load s (fileDutyDutySlotFor I)).toNat) ==
        Value.int 0) = true := by
    rw [hduty]
    rfl
  simp only [evalExpr?, hd, EvalResult.bind, bind, pure, evalBinaryOp?, hval]

theorem evalExpr_initDutyEqZero_false (hex : CodeOwnerExists evm₀) (s : SlotMap)
    {I : ExecutionEnv} (hsz36 : 36 ≤ I.calldata.size)
    (hduty : SlotMap.load s (fileDutyDutySlotFor I) ≠ ⟨0⟩) :
    evalExpr? config { contract := contract, locals := initLocals I }
      (Stele.EVM.setStorage evm₀ s)
      (.binary .eq (.storage (ilksF (.var "ilk") "duty")) (.intLit 0)) =
        .ok (.bool false) := by
  have hd := evalExpr_initStorageDuty hex s I hsz36
  have hval :
      (Value.int (Int.ofNat (SlotMap.load s (fileDutyDutySlotFor I)).toNat) ==
        Value.int 0) = false := by
    rw [beq_eq_false_iff_ne]
    intro hbad
    rw [Value.int.injEq] at hbad
    exact hduty (uint256_toNat_eq_zero (Int.ofNat.inj hbad))
  simp only [evalExpr?, hd, EvalResult.bind, bind, pure, evalBinaryOp?, hval]

theorem assign_initDutyStorage (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv)
    (hsz36 : 36 ≤ I.calldata.size) :
    assignStorageRef? config { contract := contract, locals := initLocals I }
      (Stele.EVM.setStorage evm₀ s)
      .storage (ilksF (.var "ilk") "duty") (.int (Int.ofNat initOne.toNat)) =
        .ok ({ contract := contract, locals := initLocals I },
          Stele.EVM.setStorage evm₀ (initDutySlots s I)) := by
  apply assignStorageRef_storage_scalar (hbackend := rfl)
      (ty := uint256St)
      (er := fileDutyDutyEvaledRef I)
      (loc := wordLoc (fileDutyDutySlotFor I)) (hleaf := Or.inl ⟨_, rfl⟩)
      (hbase := initLocals_get_ilks I)
      (her := by
        have hkeyLen : (fileDutyIlkBytes I).length = ↑bytes32Width + 1 := by
          simpa [bytes32Width] using fileDutyIlkBytes_length (I := I) hsz36
        simp [fileDutyDutyEvaledRef, fileDutyIlkKey, evalStorageRef, evalStorageRefSteps,
          evalStorageRefStep, ilksF, evalExpr?, valueToKey?,
          ← Std.HashMap.get?_eq_getElem?, initLocals_get_ilk I, EvalResult.ofOption,
          EvalResult.bind, pure, bind, hkeyLen])
      (hty := by
        simp [fileDutyIlkKey, storageTypeAt?, storageTypeStep?, contract, storageDecls,
          IlkStructTy, uint256St])
      (hloc := by rfl)
  exact storageLocStore_threaded hex (storageLocStore_uint256 s (fileDutyDutySlotFor I) initOne)

theorem assign_initRhoStorage (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv)
    (hsz36 : 36 ≤ I.calldata.size) :
    assignStorageRef? config { contract := contract, locals := initLocals I }
      (Stele.EVM.setStorage evm₀ (initDutySlots s I))
      .storage (ilksF (.var "ilk") "rho") (.int (Int.ofNat (initTimestampWord I).toNat)) =
        .ok ({ contract := contract, locals := initLocals I },
          Stele.EVM.setStorage evm₀ (initSlots s I)) := by
  apply assignStorageRef_storage_scalar (hbackend := rfl)
      (ty := uint256St)
      (er := fileDutyRhoEvaledRef I)
      (loc := wordLoc (fileDutyRhoSlotFor I)) (hleaf := Or.inl ⟨_, rfl⟩)
      (hbase := initLocals_get_ilks I)
      (her := by
        have hkeyLen : (fileDutyIlkBytes I).length = ↑bytes32Width + 1 := by
          simpa [bytes32Width] using fileDutyIlkBytes_length (I := I) hsz36
        simp [fileDutyRhoEvaledRef, fileDutyIlkKey, evalStorageRef, evalStorageRefSteps,
          evalStorageRefStep, ilksF, evalExpr?, valueToKey?,
          ← Std.HashMap.get?_eq_getElem?, initLocals_get_ilk I, EvalResult.ofOption,
          EvalResult.bind, pure, bind, hkeyLen])
      (hty := by
        simp [fileDutyIlkKey, storageTypeAt?, storageTypeStep?, contract, storageDecls,
          IlkStructTy, uint256St])
      (hloc := by rfl)
  exact storageLocStore_threaded hex
    (storageLocStore_uint256 (initDutySlots s I) (fileDutyRhoSlotFor I) (initTimestampWord I))

theorem jugInitSourceBodySplit (hex : CodeOwnerExists evm₀) (s : SlotMap)
    {I : ExecutionEnv} (henv : evm₀.executionEnv = I)
    (hwv : I.weiValue = ⟨0⟩)
    (hsz36 : 36 ≤ I.calldata.size)
    (hauth : SlotMap.load s (relyAuthStorageSlot I) = ⟨1⟩)
    (hduty : SlotMap.load s (fileDutyDutySlotFor I) = ⟨0⟩) :
    let locals := initLocals I
    let evm0 := Stele.EVM.setStorage evm₀ s
    let evm1 := Stele.EVM.setStorage evm₀ (initDutySlots s I)
    let evm2 := Stele.EVM.setStorage evm₀ (initSlots s I)
    (I.perm = true → ExecTransitionBody config contract evm0 locals initTransition.body
      (.returned { contract := contract, locals := locals } evm2 none)) ∧
    (I.perm = false →
      ExecTransitionBody config contract evm0 locals initTransition.body .staticViolation) := by
  intro locals evm0 evm1 evm2
  have hguard :
      evalExpr? config { contract := contract, locals := locals } evm0
        (.binary .eq (.storage (wardsRef sender)) (.intLit 1)) = .ok (.bool true) :=
    evalExpr_auth_true_of_wards_none hex s I locals
      (by simpa [locals] using initLocals_get_wards I) (by rw [henv]) hauth
  have hdutyGuard :
      evalExpr? config { contract := contract, locals := locals } evm0
        (.binary .eq (.storage (ilksF (.var "ilk") "duty")) (.intLit 0)) =
          .ok (.bool true) :=
    evalExpr_initDutyEqZero_true hex s hsz36 hduty
  have hone :
      evalExpr? config { contract := contract, locals := locals } evm0 (.intLit one) =
        .ok (.int (Int.ofNat initOne.toNat)) := by
    have htoNat : initOne.toNat = 1000000000000000000000000000 := by
      change (UInt256.ofNat 1000000000000000000000000000).toNat =
        1000000000000000000000000000
      exact ulit_toNat' _ (by native_decide)
    simp [evalExpr?, one, initOne, pure, htoNat]
  have hassignDuty :
      assignStorageRef? config { contract := contract, locals := locals } evm0
        .storage (ilksF (.var "ilk") "duty") (.int (Int.ofNat initOne.toNat)) =
          .ok ({ contract := contract, locals := locals }, evm1) :=
    assign_initDutyStorage hex s I hsz36
  have htimestamp :
      evalExpr? config { contract := contract, locals := locals } evm1 (.env .timestamp) =
        .ok (.int (Int.ofNat (initTimestampWord I).toNat)) := by
    simp [evm1, evalExpr?, envValue, initTimestampWord, henv, pure]
  have hassignRho :
      assignStorageRef? config { contract := contract, locals := locals } evm1
        .storage (ilksF (.var "ilk") "rho")
          (.int (Int.ofNat (initTimestampWord I).toNat)) =
          .ok ({ contract := contract, locals := locals }, evm2) :=
    assign_initRhoStorage hex s I hsz36
  have hbody : ∀ r, ExecBlock config { contract := contract, locals := locals } evm0
      [ .assign .storage (ilksF (.var "ilk") "duty") (.intLit one),
        .assign .storage (ilksF (.var "ilk") "rho") (.env .timestamp) ] r →
      ExecBlock config { contract := contract, locals := locals } evm0 initTransition.body r := by
    intro r h
    refine ExecBlock.consNormal (ExecStmt.requireTrue ?_) ?_
    · exact evalCallvalueEq_true (by simpa [evm0, henv] using hwv)
    refine ExecBlock.consNormal (ExecStmt.requireTrue hguard) ?_
    exact ExecBlock.consNormal (ExecStmt.requireTrue hdutyGuard) h
  refine ⟨fun hperm => ?_, fun hpf => ?_⟩
  · simpa [ExecTransitionBody, locals, evm0, evm1, evm2] using ExecFuncBody.execBlockOK
      (hbody _ (ExecBlock.consNormal
        (ExecStmt.assign (hperm := Or.inr (by simpa [evm0, henv] using hperm)) hone hassignDuty)
        (ExecBlock.consNormal
          (ExecStmt.assign (hperm := Or.inr (by simpa [evm1, henv] using hperm))
            htimestamp hassignRho) ExecBlock.nil)))
  · simpa [ExecTransitionBody, locals, evm0] using ExecFuncBody.execBlockStatic
      (hbody _ (ExecBlock.consStatic (ExecStmt.assignStatic hone hassignDuty
        (by simpa [evm0, henv] using hpf))))

theorem jugInitSourceBodyAuthReverts (hex : CodeOwnerExists evm₀) (s : SlotMap)
    {I : ExecutionEnv} (henv : evm₀.executionEnv = I)
    (hwv : I.weiValue = ⟨0⟩)
    (hauth : SlotMap.load s (relyAuthStorageSlot I) ≠ ⟨1⟩) :
    ExecTransitionBody config contract (Stele.EVM.setStorage evm₀ s) (initLocals I)
      initTransition.body .reverted := by
  have hguard :
      evalExpr? config { contract := contract, locals := initLocals I }
        (Stele.EVM.setStorage evm₀ s)
        (.binary .eq (.storage (wardsRef sender)) (.intLit 1)) = .ok (.bool false) :=
    evalExpr_auth_false_of_wards_none hex s I (initLocals I)
      (initLocals_get_wards I) (by rw [henv]) hauth
  refine ExecFuncBody.execBlockRevert ?_
  simpa [initTransition, nonpayable, auth] using
    nonpayableSecondRequireReverts
      (cfg := config)
      (stele := { contract := contract, locals := initLocals I })
      (evm := Stele.EVM.setStorage evm₀ s)
      (guard := .binary .eq (.storage (wardsRef sender)) (.intLit 1))
      (rest := [.require (.binary .eq (.storage (ilksF (.var "ilk") "duty")) (.intLit 0)),
        .assign .storage (ilksF (.var "ilk") "duty") (.intLit one),
        .assign .storage (ilksF (.var "ilk") "rho") (.env .timestamp)])
      (by simpa [henv] using hwv)
      hguard

theorem jugInitSourceBodyAlreadyInit (hex : CodeOwnerExists evm₀) (s : SlotMap)
    {I : ExecutionEnv} (henv : evm₀.executionEnv = I)
    (hwv : I.weiValue = ⟨0⟩)
    (hsz36 : 36 ≤ I.calldata.size)
    (hauth : SlotMap.load s (relyAuthStorageSlot I) = ⟨1⟩)
    (hduty : SlotMap.load s (fileDutyDutySlotFor I) ≠ ⟨0⟩) :
    ExecTransitionBody config contract (Stele.EVM.setStorage evm₀ s) (initLocals I)
      initTransition.body .reverted := by
  let locals := initLocals I
  let evm0 := Stele.EVM.setStorage evm₀ s
  have hguard :
      evalExpr? config { contract := contract, locals := locals } evm0
        (.binary .eq (.storage (wardsRef sender)) (.intLit 1)) = .ok (.bool true) :=
    evalExpr_auth_true_of_wards_none hex s I locals
      (by simpa [locals] using initLocals_get_wards I) (by rw [henv]) hauth
  have hdutyGuard :
      evalExpr? config { contract := contract, locals := locals } evm0
        (.binary .eq (.storage (ilksF (.var "ilk") "duty")) (.intLit 0)) =
          .ok (.bool false) :=
    evalExpr_initDutyEqZero_false hex s hsz36 hduty
  have hblock :
      ExecBlock config { contract := contract, locals := locals } evm0 initTransition.body
        .reverted := by
    refine ExecBlock.consNormal (ExecStmt.requireTrue ?_) ?_
    · exact evalCallvalueEq_true (by simpa [evm0, henv] using hwv)
    refine ExecBlock.consNormal (ExecStmt.requireTrue hguard) ?_
    exact ExecBlock.consRevert (ExecStmt.requireFalse hdutyGuard)
  simpa [ExecTransitionBody, locals, evm0] using ExecFuncBody.execBlockRevert hblock

end Stele

theorem jugReachInitBody {σ σ₀ A I} {g : Sat256}
    (hcode : I.code = jugBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I (jugSelBytes 7)) :
    ∃ k C, RD jugBytecode I g (initState σ σ₀ g A I)
        ⟨299⟩ [jugSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
        σ k C := by
  have hword : jugSelWord I = ⟨0x3b663195⟩ :=
    jugSelWord_eq_of_beq I hsz 0x3b 0x66 0x31 0x95 ⟨0x3b663195⟩
      (by native_decide) (by simpa [jugSelBytes] using hsel)
  have hroot : UInt256.gt (armSelNat jugBytecode jugRootSplitPc) (jugSelWord I) ≠ ⟨0⟩ := by
    rw [hword]
    native_decide
  have heq0 : ∀ j, j < 3 →
      UInt256.eq (armSelNat jugBytecode (nthArmPc jugBytecode jugLowFirstArmPc j))
        (jugSelWord I) = ⟨0⟩ := by
    intro j hj
    interval_cases j <;> rw [hword] <;> native_decide
  have htake :
      UInt256.eq (armSelNat jugBytecode (nthArmPc jugBytecode jugLowFirstArmPc 3))
        (jugSelWord I) ≠ ⟨0⟩ := by
    rw [hword]
    native_decide
  exact jugReachLowBody 3 (by omega) ⟨299⟩ hcode hwv hsz hsize hroot heq0 htake
    (by jump_dest) (by native_decide)

theorem RD.jugInitDecodeToRoutine {code : ByteArray} {g : Sat256} {s0 : State}
    {ee : ExecutionEnv} {k C : ℕ} {ret de sel : UInt256} {R : List UInt256}
    {mem rdata : ByteArray} {aw : UInt256}
    {acc : AccountMap}
    (h : RD code ee g s0 ⟨321⟩ (de :: ⟨4⟩ :: ret :: sel :: R) mem aw rdata acc k C)
    (hwf : code = jugBytecode)
    (hroutine : (D_J code 0).contains ⟨1032⟩ = true)
    (hov : R.length + 6 ≤ 1024) :
    ∃ k' C', RD code ee g s0 ⟨1032⟩
      (calldataWord ee.calldata 4 :: ret :: sel :: R)
      mem aw rdata acc k' C' := by
  subst hwf
  have rd322 := h.jumpdest (by native_decide) (by evm_ov)
  have rd323 := rd322.pop (by native_decide) (by evm_ov)
  have rd324 := rd323.calldataload (by native_decide) (by evm_ov)
  have rd327 := rd324.push2 ⟨1032⟩ (by native_decide) (by evm_ov)
  exact ⟨_, _, by
    simpa [calldataWord, show (⟨4⟩ : UInt256).toNat = 4 from by decide]
      using rd327.jump (by native_decide) hroutine (by evm_ov)⟩

theorem jugInitX_decoded {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hreach : ∃ k C, RD jugBytecode I g
      (initState σ σ₀ g A I) ⟨299⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD jugBytecode I g (initState σ σ₀ g A I) ⟨1032⟩
        [fileDutyIlkWord I, ⟨226⟩, sel]
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, hdecoded⟩ := RD.solcExternalStaticArgsLenOk
    (code := jugBytecode) (sel := sel) (entry := ⟨299⟩) (ret := ⟨226⟩)
    (decoded := ⟨321⟩) (need := ⟨32⟩) hreach
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (by jump_dest)
    (by
      exact solcDecodeLenCheckOkUnsigned (by simpa using hsz36) hsize)
  obtain ⟨_, _, hroutine⟩ := RD.jugInitDecodeToRoutine
    (code := jugBytecode) (ret := ⟨226⟩) (sel := sel) (R := [])
    hdecoded rfl (by jump_dest) (by simp)
  exact ⟨_, _, by simpa [fileDutyIlkWord] using hroutine⟩

set_option maxHeartbeats 1000000 in
theorem jugInitX_authorized {σ I} {g : Sat256} {s0 : State} {k C : ℕ}
    {sel : UInt256} (hauth : relyAuthWord σ I = ⟨1⟩)
    (h : RD jugBytecode I g s0 ⟨1032⟩
      [fileDutyIlkWord I, ⟨226⟩, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k' C', RD jugBytecode I g s0 ⟨1121⟩
      [fileDutyIlkWord I, ⟨226⟩, sel]
      (relyAuthHashMem I) (UInt256.ofNat 3) ByteArray.empty σ k' C' := by
  have hauthSlot :
      UInt256.ofNat (fromByteArrayBigEndian
          (KEC ((relyAuthHashMem I).readWithPadding 0 64))) =
        mapSlot (relySourceWord I) ⟨0⟩ := by
    simpa [relyAuthHashMem, mapSlot, solcMappingSlot] using
      twoWordHashMem_solcMappingSlot (⟨0⟩ : UInt256) (relySourceWord I)
        solcFreePtrMem_size
  have rd1038pre := evm_run h with [
    raw jumpdest (by native_decide) (by evm_ov),
    raw caller (by native_decide) (by evm_ov),
    raw push1 ⟨0⟩ (by native_decide) (by evm_ov),
    raw swap1 (by native_decide) (by evm_ov),
    raw dup2 (by native_decide) (by evm_ov)]
  have rd1039 := rd1038pre.mstore 0 (wordAt0Mem (relySourceWord I) solcFreePtrMem)
    (UInt256.ofNat 3) (by native_decide) mem_cost (by rfl) (by native_decide) (by evm_ov)
  have rd1043pre := evm_run rd1039 with [
    raw push1 ⟨32⟩ (by native_decide) (by evm_ov),
    raw dup2 (by native_decide) (by evm_ov),
    raw swap1 (by native_decide) (by evm_ov)]
  have rd1044 := rd1043pre.mstore 0 (relyAuthHashMem I)
    (UInt256.ofNat 3) (by native_decide) mem_cost (by rfl) (by native_decide) (by evm_ov)
  have rd1047pre := evm_run rd1044 with [
    raw push1 ⟨64⟩ (by native_decide) (by evm_ov),
    raw swap1 (by native_decide) (by evm_ov)]
  have rd1048 := rd1047pre.keccak256 0 (mapSlot (relySourceWord I) ⟨0⟩)
    (UInt256.ofNat 3) (by native_decide) mem_cost hauthSlot (by native_decide)
    (by evm_ov)
  obtain ⟨k1049, C1049, rd1049raw⟩ := rd1048.sload (by native_decide) (by evm_ov)
  have rd1049 : RD jugBytecode I g s0 ⟨1049⟩
      (relyAuthWord σ I :: fileDutyIlkWord I :: ⟨226⟩ :: [sel])
      (relyAuthHashMem I) (UInt256.ofNat 3) ByteArray.empty σ k1049 C1049 := by
    simpa [relyAuthWord, solcSlotWordAt, relyAuthStorageSlot_eq_mapSlot_source I] using rd1049raw
  have rd1052pre := evm_run rd1049 with [
    raw push1 ⟨1⟩ (by native_decide) (by evm_ov),
    raw eq (by native_decide) (by evm_ov)]
  rw [hauth, u256_eq_refl] at rd1052pre
  have rd1055 := rd1052pre.pushConst (⟨1121⟩ : UInt256)
    (width := 2) (op := .PUSH2) (by decide) (by native_decide) (by evm_ov)
  exact ⟨_, _, rd1055.jumpiT (by native_decide) one_ne_zero_uint
    (by jump_dest) (by evm_ov)⟩

set_option maxHeartbeats 1000000 in
theorem jugInitX_unauthorized {σ I} {g : Sat256} {s0 : State} {k C : ℕ}
    {sel : UInt256} (hauth : relyAuthWord σ I ≠ ⟨1⟩)
    (h : RD jugBytecode I g s0 ⟨1032⟩
      [fileDutyIlkWord I, ⟨226⟩, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev jugBytecode g s0 := by
  have hauthSlot :
      UInt256.ofNat (fromByteArrayBigEndian
          (KEC ((relyAuthHashMem I).readWithPadding 0 64))) =
        mapSlot (relySourceWord I) ⟨0⟩ := by
    simpa [relyAuthHashMem, mapSlot, solcMappingSlot] using
      twoWordHashMem_solcMappingSlot (⟨0⟩ : UInt256) (relySourceWord I)
        solcFreePtrMem_size
  have rd1038pre := evm_run h with [
    raw jumpdest (by native_decide) (by evm_ov),
    raw caller (by native_decide) (by evm_ov),
    raw push1 ⟨0⟩ (by native_decide) (by evm_ov),
    raw swap1 (by native_decide) (by evm_ov),
    raw dup2 (by native_decide) (by evm_ov)]
  have rd1039 := rd1038pre.mstore 0 (wordAt0Mem (relySourceWord I) solcFreePtrMem)
    (UInt256.ofNat 3) (by native_decide) mem_cost (by rfl) (by native_decide) (by evm_ov)
  have rd1043pre := evm_run rd1039 with [
    raw push1 ⟨32⟩ (by native_decide) (by evm_ov),
    raw dup2 (by native_decide) (by evm_ov),
    raw swap1 (by native_decide) (by evm_ov)]
  have rd1044 := rd1043pre.mstore 0 (relyAuthHashMem I)
    (UInt256.ofNat 3) (by native_decide) mem_cost (by rfl) (by native_decide) (by evm_ov)
  have rd1047pre := evm_run rd1044 with [
    raw push1 ⟨64⟩ (by native_decide) (by evm_ov),
    raw swap1 (by native_decide) (by evm_ov)]
  have rd1048 := rd1047pre.keccak256 0 (mapSlot (relySourceWord I) ⟨0⟩)
    (UInt256.ofNat 3) (by native_decide) mem_cost hauthSlot (by native_decide)
    (by evm_ov)
  obtain ⟨k1049, C1049, rd1049raw⟩ := rd1048.sload (by native_decide) (by evm_ov)
  have rd1049 : RD jugBytecode I g s0 ⟨1049⟩
      (relyAuthWord σ I :: fileDutyIlkWord I :: ⟨226⟩ :: [sel])
      (relyAuthHashMem I) (UInt256.ofNat 3) ByteArray.empty σ k1049 C1049 := by
    simpa [relyAuthWord, solcSlotWordAt, relyAuthStorageSlot_eq_mapSlot_source I] using rd1049raw
  have rd1052pre := evm_run rd1049 with [
    raw push1 ⟨1⟩ (by native_decide) (by evm_ov),
    raw eq (by native_decide) (by evm_ov)]
  have heq : UInt256.eq (⟨1⟩ : UInt256) (relyAuthWord σ I) = ⟨0⟩ := by
    exact u256_eq_of_ne (by intro hbad; exact hauth hbad.symm)
  rw [heq] at rd1052pre
  have rd1055 := rd1052pre.pushConst (⟨1121⟩ : UInt256)
    (width := 2) (op := .PUSH2) (by decide) (by native_decide) (by evm_ov)
  have rd1056 := rd1055.jumpiNT (by native_decide) rfl (by evm_ov)
  exact RD.solcErrorStringRevertTail
    (pc := ⟨1056⟩)
    (len := ⟨18⟩)
    (rawWord := ⟨0x129d59cbdb9bdd0b585d5d1a1bdc9a5e9959⟩)
    (shift := ⟨114⟩)
    (word := ⟨0x4a75672f6e6f742d617574686f72697a65640000000000000000000000000000⟩)
    (op := .PUSH18)
    (width := 18)
    rd1056
    (by
      unfold solcErrorStringRevertTailWf
      repeat' first | apply And.intro | native_decide)
    (by decide)
    relyNotAuthorizedWord
    (relyAuthHashMem_size I)
    (relyAuthHashMem_read64 I)
    (by simp only [List.length_cons, List.length_nil]; omega)

theorem jugInitX_dutyZero {σ I} {g : Sat256} {s0 : State} {k C : ℕ}
    {sel : UInt256} (hsz36 : 36 ≤ I.calldata.size)
    (hduty : solcSlotWordAt (fileDutyDutySlotFor I) σ I = ⟨0⟩)
    (h : RD jugBytecode I g s0 ⟨1121⟩
      [fileDutyIlkWord I, ⟨226⟩, sel]
      (relyAuthHashMem I) (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k' C', RD jugBytecode I g s0 ⟨1210⟩
      [fileDutyDutySlotFor I, fileDutyIlkWord I, ⟨226⟩, sel]
      (fileDutyIlkHashMem I) (UInt256.ofNat 3) ByteArray.empty σ k' C' := by
  have hslot :
      UInt256.ofNat (fromByteArrayBigEndian
          (KEC ((fileDutyIlkHashMem I).readWithPadding 0 64))) =
        solcMappingSlot ⟨1⟩ (fileDutyIlkWord I) := by
    simpa [fileDutyIlkHashMem] using
      twoWordHashMem_solcMappingSlot (⟨1⟩ : UInt256) (fileDutyIlkWord I)
        (relyAuthHashMem_size I)
  have rd1122 := h.jumpdest (by native_decide) (by evm_ov)
  have rd1124 := rd1122.push1 ⟨0⟩ (by native_decide) (by evm_ov)
  have rd1125 := rd1124.dup2 (by native_decide) (by evm_ov)
  have rd1126pre := rd1125.dup2 (by native_decide) (by evm_ov)
  have rd1127 := rd1126pre.mstore 0 (wordAt0Mem (fileDutyIlkWord I) (relyAuthHashMem I))
    (UInt256.ofNat 3) (by native_decide) mem_cost (by rfl) (by native_decide) (by evm_ov)
  have rd1131pre := evm_run rd1127 with [
    raw push1 ⟨1⟩ (by native_decide) (by evm_ov),
    raw push1 ⟨32⟩ (by native_decide) (by evm_ov)]
  have rd1132 := rd1131pre.mstore 0 (fileDutyIlkHashMem I)
    (UInt256.ofNat 3) (by native_decide) mem_cost (by rfl) (by native_decide) (by evm_ov)
  have rd1135pre := evm_run rd1132 with [
    raw push1 ⟨64⟩ (by native_decide) (by evm_ov),
    raw swap1 (by native_decide) (by evm_ov)]
  have rd1136 := rd1135pre.keccak256 0 (solcMappingSlot ⟨1⟩ (fileDutyIlkWord I))
    (UInt256.ofNat 3) (by native_decide) mem_cost hslot (by native_decide) (by evm_ov)
  have rd1137 := rd1136.dup1 (by native_decide) (by evm_ov)
  obtain ⟨k1138, C1138, rd1138raw⟩ := rd1137.sload (by native_decide) (by evm_ov)
  have rd1138 : RD jugBytecode I g s0 ⟨1138⟩
      (solcSlotWordAt (fileDutyDutySlotFor I) σ I :: solcMappingSlot ⟨1⟩ (fileDutyIlkWord I) ::
        fileDutyIlkWord I :: ⟨226⟩ :: [sel])
      (fileDutyIlkHashMem I) (UInt256.ofNat 3) ByteArray.empty σ k1138 C1138 := by
    simpa [solcSlotWordAt, fileDutyDutySlotFor_eq hsz36] using rd1138raw
  have rd1139 := rd1138.iszero (by native_decide) (by evm_ov)
  rw [hduty, show UInt256.isZero (⟨0⟩ : UInt256) = ⟨1⟩ from by decide] at rd1139
  have rd1142 := rd1139.pushConst (⟨1210⟩ : UInt256)
    (width := 2) (op := .PUSH2) (by decide) (by native_decide) (by evm_ov)
  have rd1210 := rd1142.jumpiT (by native_decide) one_ne_zero_uint (by jump_dest)
    (by evm_ov)
  exact ⟨_, _, by simpa [fileDutyDutySlotFor_eq hsz36] using rd1210⟩

theorem jugInitX_alreadyInit {σ I} {g : Sat256} {s0 : State} {k C : ℕ}
    {sel : UInt256} (hsz36 : 36 ≤ I.calldata.size)
    (hduty : solcSlotWordAt (fileDutyDutySlotFor I) σ I ≠ ⟨0⟩)
    (h : RD jugBytecode I g s0 ⟨1121⟩
      [fileDutyIlkWord I, ⟨226⟩, sel]
      (relyAuthHashMem I) (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev jugBytecode g s0 := by
  have hslot :
      UInt256.ofNat (fromByteArrayBigEndian
          (KEC ((fileDutyIlkHashMem I).readWithPadding 0 64))) =
        solcMappingSlot ⟨1⟩ (fileDutyIlkWord I) := by
    simpa [fileDutyIlkHashMem] using
      twoWordHashMem_solcMappingSlot (⟨1⟩ : UInt256) (fileDutyIlkWord I)
        (relyAuthHashMem_size I)
  have rd1122 := h.jumpdest (by native_decide) (by evm_ov)
  have rd1124 := rd1122.push1 ⟨0⟩ (by native_decide) (by evm_ov)
  have rd1125 := rd1124.dup2 (by native_decide) (by evm_ov)
  have rd1126pre := rd1125.dup2 (by native_decide) (by evm_ov)
  have rd1127 := rd1126pre.mstore 0 (wordAt0Mem (fileDutyIlkWord I) (relyAuthHashMem I))
    (UInt256.ofNat 3) (by native_decide) mem_cost (by rfl) (by native_decide) (by evm_ov)
  have rd1131pre := evm_run rd1127 with [
    raw push1 ⟨1⟩ (by native_decide) (by evm_ov),
    raw push1 ⟨32⟩ (by native_decide) (by evm_ov)]
  have rd1132 := rd1131pre.mstore 0 (fileDutyIlkHashMem I)
    (UInt256.ofNat 3) (by native_decide) mem_cost (by rfl) (by native_decide) (by evm_ov)
  have rd1135pre := evm_run rd1132 with [
    raw push1 ⟨64⟩ (by native_decide) (by evm_ov),
    raw swap1 (by native_decide) (by evm_ov)]
  have rd1136 := rd1135pre.keccak256 0 (solcMappingSlot ⟨1⟩ (fileDutyIlkWord I))
    (UInt256.ofNat 3) (by native_decide) mem_cost hslot (by native_decide) (by evm_ov)
  have rd1137 := rd1136.dup1 (by native_decide) (by evm_ov)
  obtain ⟨k1138, C1138, rd1138raw⟩ := rd1137.sload (by native_decide) (by evm_ov)
  have rd1138 : RD jugBytecode I g s0 ⟨1138⟩
      (solcSlotWordAt (fileDutyDutySlotFor I) σ I :: solcMappingSlot ⟨1⟩ (fileDutyIlkWord I) ::
        fileDutyIlkWord I :: ⟨226⟩ :: [sel])
      (fileDutyIlkHashMem I) (UInt256.ofNat 3) ByteArray.empty σ k1138 C1138 := by
    simpa [solcSlotWordAt, fileDutyDutySlotFor_eq hsz36] using rd1138raw
  have rd1139 := rd1138.iszero (by native_decide) (by evm_ov)
  have hzero : UInt256.isZero (solcSlotWordAt (fileDutyDutySlotFor I) σ I) = ⟨0⟩ := by
    exact isZero_eq_zero_of_ne hduty
  rw [hzero] at rd1139
  have rd1142 := rd1139.pushConst (⟨1210⟩ : UInt256)
    (width := 2) (op := .PUSH2) (by decide) (by native_decide) (by evm_ov)
  have rd1143 := rd1142.jumpiNT (by native_decide) rfl (by evm_ov)
  exact RD.solcErrorStringRevertTail
    (pc := ⟨1143⟩)
    (len := ⟨20⟩)
    (rawWord := ⟨0x129d59cbda5b1acb585b1c9958591e4b5a5b9a5d⟩)
    (shift := ⟨98⟩)
    (word := ⟨0x4a75672f696c6b2d616c72656164792d696e6974000000000000000000000000⟩)
    (op := .PUSH20)
    (width := 20)
    rd1143
    (by
      unfold solcErrorStringRevertTailWf
      repeat' first | apply And.intro | native_decide)
    (by decide)
    (by native_decide)
    (fileDutyIlkHashMem_size I)
    (fileDutyIlkHashMem_read64 I)
    (by simp only [List.length_cons, List.length_nil]; omega)

theorem jugInitX_storeAuthorizedSplit {σ I} {g : Sat256} {s0 : State} {k C : ℕ}
    {sel : UInt256}
    (h : RD jugBytecode I g s0 ⟨1210⟩
      [fileDutyDutySlotFor I, fileDutyIlkWord I, ⟨226⟩, sel]
      (fileDutyIlkHashMem I) (UInt256.ofNat 3) ByteArray.empty σ k C) :
    (I.perm = true ∧
    RDret jugBytecode g s0
      (sstoreAccountMap I.codeOwner
        (sstoreAccountMap I.codeOwner σ (fileDutyDutySlotFor I) initOne)
        (fileDutyRhoSlotFor I) (initTimestampWord I))
      ByteArray.empty) ∨
      (I.perm = false ∧ RDstatic jugBytecode g s0) := by
  have rd1211 := h.jumpdest (by native_decide) (by evm_ov)
  have rd1224 := rd1211.pushConst initOne
    (width := 12) (op := .PUSH12) (by decide) (by native_decide) (by evm_ov)
  have rd1225 := rd1224.dup2 (by native_decide) (by evm_ov)
  by_cases hperm : I.perm = true
  swap
  · exact Or.inr ⟨by simpa using hperm,
      rd1225.sstoreStatic (by simpa using hperm) (by native_decide) (by evm_ov)⟩
  refine Or.inl ⟨hperm, ?_⟩
  obtain ⟨_, _, rd1226⟩ := rd1225.sstore hperm (by native_decide) (by evm_ov)
  have rd1227 := RD.timestamp rd1226 (by native_decide) (by evm_ov)
  have rd1229 := rd1227.push1 ⟨1⟩ (by native_decide) (by evm_ov)
  have rd1230 := rd1229.swap1 (by native_decide) (by evm_ov)
  have rd1231 := rd1230.swap2 (by native_decide) (by evm_ov)
  have rd1232 := rd1231.add (by native_decide) (by evm_ov)
  obtain ⟨_, _, rd1233⟩ := rd1232.sstore hperm (by native_decide) (by evm_ov)
  have rd1234 := rd1233.pop (by native_decide) (by evm_ov)
  have rd226 := rd1234.jump (by native_decide) (by jump_dest) (by evm_ov)
  have rd227 := rd226.jumpdest (by native_decide) (by evm_ov)
  simpa [fileDutyRhoSlotFor, initTimestampWord] using RD.stop rd227 (by native_decide) (by evm_ov)

theorem jugInitX_storeAuthorized {σ I} {g : Sat256} {s0 : State} {k C : ℕ}
    {sel : UInt256} (hperm : I.perm = true)
    (h : RD jugBytecode I g s0 ⟨1210⟩
      [fileDutyDutySlotFor I, fileDutyIlkWord I, ⟨226⟩, sel]
      (fileDutyIlkHashMem I) (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDret jugBytecode g s0
      (sstoreAccountMap I.codeOwner
        (sstoreAccountMap I.codeOwner σ (fileDutyDutySlotFor I) initOne)
        (fileDutyRhoSlotFor I) (initTimestampWord I))
      ByteArray.empty :=
  permSplit_true hperm (jugInitX_storeAuthorizedSplit h)

theorem jugInitX_shortarg {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hshort : I.calldata.size < 36)
    (hreach : ∃ k C, RD jugBytecode I g
      (initState σ σ₀ g A I) ⟨299⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev jugBytecode g (initState σ σ₀ g A I) := by
  have hlt :
      UInt256.lt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨32⟩ = ⟨1⟩ := by
    apply ult_one
    rw [usub_ofNat_word_toNat (by simpa using hsz4) hsize]
    change I.calldata.size - 4 < 32
    omega
  exact RD.solcExternalStaticArgsShortReverts
    (code := jugBytecode) (sel := sel) (entry := ⟨299⟩) (ret := ⟨226⟩)
    (decoded := ⟨321⟩) (need := ⟨32⟩) hreach
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide) hlt

theorem jugInitBodyCoreOk
    {σ σ₀ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = jugBytecode) (hsize : I.calldata.size < UInt256.size)
    (hperm : I.perm = true) (hwv : I.weiValue = ⟨0⟩)
    (hsz36 : 36 ≤ I.calldata.size)
    (hauth : relyAuthWord σ I = ⟨1⟩)
    (hduty : solcSlotWordAt (fileDutyDutySlotFor I) σ I = ⟨0⟩)
    (hdispatch : dispatchMsg contract I.calldata = some initTransition)
    (hdecode :
      config.externalABI.decodeCalldata? (initTransition.params.map Param.name)
        (transitionSignature initTransition).paramTypes I.calldata = some (initLocals I))
    (hreach : ∃ k C, RD jugBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨299⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor config contract σ σ₀ g A I := by
  obtain ⟨acc, hacc⟩ := Option.ne_none_iff_exists'.1 hexists
  have hex := codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hself := setStorage_initState_self (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hauthS := (solcSlotWord_of_get? hacc (relyAuthStorageSlot I)).symm.trans hauth
  have hdutyS := (solcSlotWord_of_get? hacc (fileDutyDutySlotFor I)).symm.trans hduty
  have hbody := (jugInitSourceBodySplit hex acc.storage (I := I) rfl hwv hsz36
    hauthS hdutyS).1 hperm
  rw [hself] at hbody
  obtain ⟨_, _, hdecoded⟩ := jugInitX_decoded (g := Sat256.ofUInt256 g)
    hsz36 hsize hreach
  obtain ⟨_, _, hauthz⟩ := jugInitX_authorized (I := I) hauth hdecoded
  obtain ⟨_, _, hdutyZero⟩ := jugInitX_dutyZero (I := I) hsz36 hduty hauthz
  have hret := jugInitX_storeAuthorized hperm hdutyZero
  have hAccounts2 :
      sstoreAccountMap I.codeOwner
        (sstoreAccountMap I.codeOwner σ (fileDutyDutySlotFor I) initOne)
          (fileDutyRhoSlotFor I) (initTimestampWord I) =
        (Stele.EVM.setStorage (initState σ σ₀ (Sat256.ofUInt256 g) A I)
          (initSlots acc.storage I)).accountMap := by
    rw [sstoreAccountMap_of_get? hacc, sstoreAccountMap_insert_storage,
      setStorage_initState_accountMap hacc]
    rfl
  exact hret.reEquivExecutionGen hcode hdispatch hdecode hbody
    hAccounts2
    (by
      simpa [initTransition] using
        (returnEquiv.fallthrough (o := ByteArray.empty) (r := none) (t := [])
          (dvs := []) rfl (by native_decide) (by native_decide)))

theorem jugInitBodyCoreStatic
    {σ σ₀ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = jugBytecode) (hsize : I.calldata.size < UInt256.size)
    (hperm : I.perm = false) (hwv : I.weiValue = ⟨0⟩)
    (hsz36 : 36 ≤ I.calldata.size)
    (hauth : relyAuthWord σ I = ⟨1⟩)
    (hduty : solcSlotWordAt (fileDutyDutySlotFor I) σ I = ⟨0⟩)
    (hdispatch : dispatchMsg contract I.calldata = some initTransition)
    (hdecode :
      config.externalABI.decodeCalldata? (initTransition.params.map Param.name)
        (transitionSignature initTransition).paramTypes I.calldata = some (initLocals I))
    (hreach : ∃ k C, RD jugBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨299⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor config contract σ σ₀ g A I := by
  obtain ⟨acc, hacc⟩ := Option.ne_none_iff_exists'.1 hexists
  have hex := codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hself := setStorage_initState_self (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hauthS := (solcSlotWord_of_get? hacc (relyAuthStorageSlot I)).symm.trans hauth
  have hdutyS := (solcSlotWord_of_get? hacc (fileDutyDutySlotFor I)).symm.trans hduty
  have hbody := (jugInitSourceBodySplit hex acc.storage (I := I) rfl hwv hsz36
    hauthS hdutyS).2 hperm
  rw [hself] at hbody
  obtain ⟨_, _, hdecoded⟩ := jugInitX_decoded (g := Sat256.ofUInt256 g)
    hsz36 hsize hreach
  obtain ⟨_, _, hauthz⟩ := jugInitX_authorized (I := I) hauth hdecoded
  obtain ⟨_, _, hdutyZero⟩ := jugInitX_dutyZero (I := I) hsz36 hduty hauthz
  exact (permSplit_false hperm (jugInitX_storeAuthorizedSplit hdutyZero))
    |>.reEquivStaticHalt hcode hdispatch hdecode hbody

theorem jugInitBodyCoreUnauthorized
    {σ σ₀ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = jugBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsz36 : 36 ≤ I.calldata.size)
    (hauth : relyAuthWord σ I ≠ ⟨1⟩)
    (hdispatch : dispatchMsg contract I.calldata = some initTransition)
    (hdecode :
      config.externalABI.decodeCalldata? (initTransition.params.map Param.name)
        (transitionSignature initTransition).paramTypes I.calldata = some (initLocals I))
    (hreach : ∃ k C, RD jugBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨299⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor config contract σ σ₀ g A I := by
  obtain ⟨acc, hacc⟩ := Option.ne_none_iff_exists'.1 hexists
  have hex := codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hself := setStorage_initState_self (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hauthS : SlotMap.load acc.storage (relyAuthStorageSlot I) ≠ ⟨1⟩ := by
    rw [← solcSlotWord_of_get? hacc]; exact hauth
  have hbody := jugInitSourceBodyAuthReverts hex acc.storage (I := I) rfl hwv hauthS
  rw [hself] at hbody
  obtain ⟨_, _, hdecoded⟩ := jugInitX_decoded (g := Sat256.ofUInt256 g)
    hsz36 hsize hreach
  exact (jugInitX_unauthorized (I := I) hauth hdecoded)
    |>.reEquivExecutionRevert hcode hdispatch hdecode hbody

theorem jugInitBodyCoreAlreadyInit
    {σ σ₀ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = jugBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsz36 : 36 ≤ I.calldata.size)
    (hauth : relyAuthWord σ I = ⟨1⟩)
    (hduty : solcSlotWordAt (fileDutyDutySlotFor I) σ I ≠ ⟨0⟩)
    (hdispatch : dispatchMsg contract I.calldata = some initTransition)
    (hdecode :
      config.externalABI.decodeCalldata? (initTransition.params.map Param.name)
        (transitionSignature initTransition).paramTypes I.calldata = some (initLocals I))
    (hreach : ∃ k C, RD jugBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨299⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor config contract σ σ₀ g A I := by
  obtain ⟨acc, hacc⟩ := Option.ne_none_iff_exists'.1 hexists
  have hex := codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hself := setStorage_initState_self (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hauthS := (solcSlotWord_of_get? hacc (relyAuthStorageSlot I)).symm.trans hauth
  have hdutyS : SlotMap.load acc.storage (fileDutyDutySlotFor I) ≠ ⟨0⟩ := by
    rw [← solcSlotWord_of_get? hacc]; exact hduty
  have hbody := jugInitSourceBodyAlreadyInit hex acc.storage (I := I) rfl hwv hsz36 hauthS hdutyS
  rw [hself] at hbody
  obtain ⟨_, _, hdecoded⟩ := jugInitX_decoded (g := Sat256.ofUInt256 g)
    hsz36 hsize hreach
  obtain ⟨_, _, hauthz⟩ := jugInitX_authorized (I := I) hauth hdecoded
  exact (jugInitX_alreadyInit (I := I) hsz36 hduty hauthz)
    |>.reEquivExecutionRevert hcode hdispatch hdecode hbody

theorem jugInitBodyCoreDecodeFailed_short
    {σ σ₀ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = jugBytecode) (hsize : I.calldata.size < UInt256.size)
    (hsz4 : 4 ≤ I.calldata.size) (hshort : I.calldata.size < 36)
    (hdispatch : dispatchMsg contract I.calldata = some initTransition)
    (hreach : ∃ k C, RD jugBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨299⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    runtimeRefinementFor config contract σ σ₀ g A I := by
  exact (jugInitX_shortarg (g := Sat256.ofUInt256 g) hsz4 hsize hshort hreach)
    |>.reEquivDecodingFailed hcode hdispatch (jugDecode_init_none_short hsz4 hshort)

theorem jugInitBody {σ σ₀ A I} {g : UInt256}
    (hcode : I.code = jugBytecode)
    (hsize : I.calldata.size < UInt256.size)
    (hperm : I.perm = true)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I (jugSelBytes 7))
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor config contract σ σ₀ g A I := by
  have hsz4 : 4 ≤ I.calldata.size :=
    calldata_size_ge_of_selIs I (jugSelBytes 7) rfl hsel
  have hdispatch : dispatchMsg contract I.calldata = some initTransition :=
    jugDispatchInit hsel
  have hreach := jugReachInitBody
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := Sat256.ofUInt256 g)
    hcode hwv hsz4 hsize hsel
  by_cases hsz36 : 36 ≤ I.calldata.size
  · by_cases hauth : relyAuthWord σ I = ⟨1⟩
    · by_cases hduty : solcSlotWordAt (fileDutyDutySlotFor I) σ I = ⟨0⟩
      · exact jugInitBodyCoreOk (hexists := hexists) hcode hsize hperm hwv hsz36 hauth hduty hdispatch
          (jugDecode_init_ok hsz36) hreach
      · exact jugInitBodyCoreAlreadyInit (hexists := hexists) hcode hsize hwv hsz36 hauth hduty hdispatch
          (jugDecode_init_ok hsz36) hreach
    · exact jugInitBodyCoreUnauthorized (hexists := hexists) hcode hsize hwv hsz36 hauth hdispatch
        (jugDecode_init_ok hsz36) hreach
  · exact jugInitBodyCoreDecodeFailed_short hcode hsize hsz4 (by omega) hdispatch hreach

/-- `init` with any call permission; a static call halts at the `duty`
    `SSTORE`. -/
theorem jugInitBodyAnyPerm {σ σ₀ A I} {g : UInt256}
    (hcode : I.code = jugBytecode)
    (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I (jugSelBytes 7))
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor config contract σ σ₀ g A I := by
  by_cases hperm : I.perm = true
  · exact jugInitBody (hexists := hexists) hcode hsize hperm hwv hsel
  replace hperm : I.perm = false := by simpa using hperm
  have hsz4 : 4 ≤ I.calldata.size :=
    calldata_size_ge_of_selIs I (jugSelBytes 7) rfl hsel
  have hdispatch : dispatchMsg contract I.calldata = some initTransition :=
    jugDispatchInit hsel
  have hreach := jugReachInitBody
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := Sat256.ofUInt256 g)
    hcode hwv hsz4 hsize hsel
  by_cases hsz36 : 36 ≤ I.calldata.size
  · by_cases hauth : relyAuthWord σ I = ⟨1⟩
    · by_cases hduty : solcSlotWordAt (fileDutyDutySlotFor I) σ I = ⟨0⟩
      · exact jugInitBodyCoreStatic (hexists := hexists) hcode hsize hperm hwv hsz36 hauth hduty hdispatch
          (jugDecode_init_ok hsz36) hreach
      · exact jugInitBodyCoreAlreadyInit (hexists := hexists) hcode hsize hwv hsz36 hauth hduty hdispatch
          (jugDecode_init_ok hsz36) hreach
    · exact jugInitBodyCoreUnauthorized (hexists := hexists) hcode hsize hwv hsz36 hauth hdispatch
        (jugDecode_init_ok hsz36) hreach
  · exact jugInitBodyCoreDecodeFailed_short hcode hsize hsz4 (by omega) hdispatch hreach

end Benchmarks.Dss.Jug
