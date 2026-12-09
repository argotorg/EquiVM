import Benchmarks.Dss.Flipper.Dispatch

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Benchmarks.Dss.Flipper

/-! ## `rely(address)` -/

theorem flipperDecode_rely_ok {I : ExecutionEnv} (hsz36 : 36 ≤ I.calldata.size) :
    config.externalABI.decodeCalldata? (relyTransition.params.map Param.name)
      (transitionSignature relyTransition).paramTypes I.calldata =
        some (flipperUsrStore I) := by
  simpa [config, relyTransition, flipperUsrStore, flipperUsrValue, flipperUsr] using
    (decodeCalldata_legacyAddress_ok (cd := I.calldata) (x := "usr") hsz36)

theorem flipperDecode_rely_none_short {I : ExecutionEnv}
    (hsz4 : 4 ≤ I.calldata.size) (hshort : I.calldata.size < 36) :
    config.externalABI.decodeCalldata? (relyTransition.params.map Param.name)
      (transitionSignature relyTransition).paramTypes I.calldata = none := by
  simpa [config, relyTransition] using
    (decodeCalldata_legacyAddress_none_short (cd := I.calldata) (x := "usr") hsz4 hshort)

theorem flipperReachRelyBody {σ σ₀ A I} {g : Sat256}
    (hcode : I.code = flipperBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I (flipperSelBytes 11)) :
    ∃ k C, RD flipperBytecode I g (initState σ σ₀ g A I)
        ⟨711⟩ [flipperSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
        σ k C := by
  have hword : flipperSelWord I = ⟨0x65fae35e⟩ :=
    flipperSelWord_eq_of_beq I hsz 0x65 0xfa 0xe3 0x5e ⟨0x65fae35e⟩
      (by native_decide) (by simpa [flipperSelBytes] using hsel)
  have hroot : UInt256.gt (armSelNat flipperBytecode flipperRootSplitPc)
      (flipperSelWord I) ≠ ⟨0⟩ := by
    rw [hword]
    native_decide
  have hhigh : UInt256.gt (armSelNat flipperBytecode flipperHighSplitPc)
      (flipperSelWord I) = ⟨0⟩ := by
    rw [hword]
    native_decide
  have heq0 : ∀ j, j < 4 →
      UInt256.eq (armSelNat flipperBytecode
        (nthArmPc flipperBytecode flipperHighHighFirstArmPc j))
        (flipperSelWord I) = ⟨0⟩ := by
    intro j hj
    interval_cases j <;> rw [hword] <;> native_decide
  have htake :
      UInt256.eq (armSelNat flipperBytecode
        (nthArmPc flipperBytecode flipperHighHighFirstArmPc 4))
        (flipperSelWord I) ≠ ⟨0⟩ := by
    rw [hword]
    native_decide
  exact flipperReachHighHighBody 4 (by omega) ⟨711⟩ hcode hwv hsz hsize hroot hhigh
    heq0 htake (by jump_dest) (by native_decide)

theorem flipperRelyBodyCoreOk
    {σ σ₀ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = flipperBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz36 : 36 ≤ I.calldata.size)
    (hsize : I.calldata.size < UInt256.size)
    (hdispatch : dispatchMsg contract I.calldata = some relyTransition)
    (hdecode :
      config.externalABI.decodeCalldata? (relyTransition.params.map Param.name)
        (transitionSignature relyTransition).paramTypes I.calldata = some (flipperUsrStore I))
    (hreach : ∃ k C, RD flipperBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨711⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor config contract σ σ₀ g A I := by
  obtain ⟨acc, hacc⟩ := Option.ne_none_iff_exists'.1 hexists
  have hex := codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hself := setStorage_initState_self (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  let key := flipperUsrKey I
  let slot := solcMappingSlot ⟨0⟩ key
  let callerSlot := flipperCallerWardsSlot I
  let locals : Store := flipperUsrStore I
  have hslot : flipperUsrSlotFor I = slot := by
    simp [slot, key, flipperUsrSlotFor_eq]
  obtain ⟨_, _, hdecoded⟩ := RD.solcOneAddressExternalLenOk
    (code := flipperBytecode) (sel := sel) (entry := ⟨711⟩) (ret := ⟨323⟩)
    (decoded := ⟨733⟩) hreach
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (by jump_dest) hsz36 hsize
  obtain ⟨_, _, hroutine⟩ := RD.solcOneAddressExternalMaskAndJumpMasked
    (code := flipperBytecode) (decoded := ⟨733⟩) (ret := ⟨323⟩) (routine := ⟨5116⟩)
    (R := [sel]) hdecoded
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide) (by jump_dest) (by simp)
  by_cases hauthEvm : solcSlotWordAt callerSlot σ I = ⟨1⟩
  · let evm0 := initState σ σ₀ (Sat256.ofUInt256 g) A I
    let evm1 := evm0.setStorage (SlotMap.store acc.storage slot ⟨1⟩)
    have hauthS : SlotMap.load acc.storage callerSlot = ⟨1⟩ :=
      (solcSlotWord_of_get? hacc callerSlot).symm.trans hauthEvm
    have hbodySplit :
        (I.perm = true → ExecTransitionBody config contract
          (evm0.setStorage acc.storage) locals relyTransition.body
          (.returned { contract := contract, locals := locals } evm1 none)) ∧
        (I.perm = false → ExecTransitionBody config contract
          (evm0.setStorage acc.storage) locals relyTransition.body
          .staticViolation) := by
      have hguard := flipperAuthGuardEval_true_threaded hex acc.storage
        (I := I) (locals := locals) (by simp [locals, flipperUsrStore])
        (by simp [evm0, initState]) hauthS
      have hassign :
          assignStorageRef? config { contract := contract, locals := locals }
            (evm0.setStorage acc.storage)
            .storage (wardsRef (.var "usr")) (.int 1) =
              .ok ({ contract := contract, locals := locals }, evm1) := by
        have her :
            evalStorageRef config { contract := contract, locals := locals }
              (evm0.setStorage acc.storage)
              (wardsRef (.var "usr")) = .ok (flipperUsrEvaledRef I) := by
          simp [evm0, flipperUsrEvaledRef, flipperUsr, flipperUsrStore, wardsRef,
            evalStorageRef, evalStorageRefSteps, evalStorageRefStep, evalExpr?,
            valueToKey?, EvalResult.ofOption, EvalResult.bind, pure, bind, locals]
        have hstore := storageLocStore_threaded (evm₀ := evm0) hex
          (storageLocStore_uint256 acc.storage (flipperUsrSlotFor I) ⟨1⟩)
        rw [hslot] at hstore
        exact assignStorageRef_storage_scalar (hbackend := rfl)
          (ty := .elem (.int uint256Int)) (loc := wordLoc slot) (hleaf := by first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
          (hbase := by simp [locals, flipperUsrStore, wardsRef])
          (her := her)
          (hty := by simp [storageTypeAt?, storageTypeStep?, contract, storageDecls, uint256St])
          (hloc := by
            simp [config, storageLayout, solidityStorageBackend, storageLayoutRaw,
              flipperUsrEvaledRef, hslot])
          (hstore := hstore)
      constructor
      · intro hperm
        have hblock := nonpayableRequireAssignStorageBlock (hperm := by simpa [evm0, initState] using hperm)
          (cfg := config) (stele := { contract := contract, locals := locals })
          (evm := evm0.setStorage acc.storage) (evm' := evm1)
          (guard := .binary .eq (.storage (wardsRef sender)) (.intLit 1))
          (rhs := .intLit 1) (ref := wardsRef (.var "usr")) (value := .int 1)
          (by simp [evm0, initState]; exact hwv)
          hguard (by simp [evalExpr?, pure]) hassign
        simpa [ExecTransitionBody, relyTransition, nonpayable, auth, evm0, locals,
          flipperUsrStore] using ExecFuncBody.execBlockOK hblock
      · intro hperm
        have hblock := nonpayableRequireAssignStorageBlockStatic
          (cfg := config) (stele := { contract := contract, locals := locals })
          (evm := evm0.setStorage acc.storage) (rest := [])
          (guard := .binary .eq (.storage (wardsRef sender)) (.intLit 1))
          (rhs := .intLit 1) (ref := wardsRef (.var "usr")) (value := .int 1)
          (by simp [evm0, initState]; exact hwv)
          hguard (by simp [evalExpr?, pure]) hassign
          (by simp only [evm0, initState]; simpa using hperm)
        simpa [ExecTransitionBody, relyTransition, nonpayable, auth, evm0, locals,
          flipperUsrStore] using ExecFuncBody.execBlockStatic hblock
    rw [hself] at hbodySplit
    have hauthSolc :
        solcSlotWord σ I (solcMappingSlot ⟨0⟩ (solcSourceWord I)) = ⟨1⟩ := by
      simpa [callerSlot, flipperCallerWardsSlot, solcSlotWordAt] using hauthEvm
    obtain ⟨_, _, hafterAuth⟩ := RD.flipperAuthCheckOk
      (code := flipperBytecode) (pc := ⟨5116⟩) (okPc := ⟨5198⟩) (key := key)
      (ret := ⟨323⟩) (R := [sel])
      (by simpa [key, flipperUsrKey] using hroutine)
      (by
        unfold flipperAuthCheckWf
        repeat' first | apply And.intro | native_decide)
      hauthSolc (by jump_dest) (by simp)
    have hmemAuth :
        (twoWordHashMem (solcSourceWord I) ⟨0⟩ solcFreePtrMem).size = 96 :=
      twoWordHashMem_size_96 (solcSourceWord I) ⟨0⟩ solcFreePtrMem_size
    have hcanonKey : key.toNat < EVM.addressModulus := by
      dsimp [key, flipperUsrKey]
      rw [u256_land_comm solcAddrMask (calldataWord I.calldata 4)]
      exact solcAddrMask_result_canonical (calldataWord I.calldata 4)
    rcases RD.flipperMappingStoreOneSplit
      (code := flipperBytecode) (pc := ⟨5198⟩) (key := key) (ret := ⟨323⟩) (R := [sel])
      hafterAuth
      (by
        unfold flipperMappingStoreOneWf
        repeat' first | apply And.intro | native_decide)
      (by jump_dest) hmemAuth hcanonKey (by simp) with
        ⟨hperm, _, _, hretPc⟩ | ⟨hperm, hstatic⟩
    swap
    · exact hstatic.reEquivStaticHalt hcode hdispatch hdecode (hbodySplit.2 hperm)
    have hretPc' := hretPc.jumpdest (by native_decide) (by evm_ov)
    have hret :
        RDret flipperBytecode (Sat256.ofUInt256 g)
          (initState σ σ₀ (Sat256.ofUInt256 g) A I)
          (sstoreAccountMap I.codeOwner σ slot ⟨1⟩) ByteArray.empty := by
      simpa [slot] using RD.stop hretPc' (by native_decide) (by simp)
    have haccounts :
        sstoreAccountMap I.codeOwner σ slot ⟨1⟩ = evm1.accountMap := by
      rw [sstoreAccountMap_of_get? hacc]
      exact (setStorage_initState_accountMap hacc _).symm
    have henc : returnEquiv ByteArray.empty none relyTransition.returnType := by
      rw [show relyTransition.returnType = [] by rfl]
      exact returnEquiv.fallthrough rfl (by rfl) (by native_decide)
    exact hret.reEquivExecutionGen hcode hdispatch hdecode (hbodySplit.1 hperm)
      haccounts henc
  · let evm0 := initState σ σ₀ (Sat256.ofUInt256 g) A I
    have hauthS : SlotMap.load acc.storage callerSlot ≠ ⟨1⟩ := by
      rw [← solcSlotWord_of_get? hacc]; exact hauthEvm
    have hbody : ExecTransitionBody config contract (evm0.setStorage acc.storage)
        locals relyTransition.body .reverted := by
      have hguard := flipperAuthGuardEval_false_threaded hex acc.storage
        (I := I) (locals := locals) (by simp [locals, flipperUsrStore])
        (by simp [evm0, initState]) hauthS
      have hblock := nonpayableSecondRequireReverts
        (cfg := config) (stele := { contract := contract, locals := locals })
        (evm := evm0.setStorage acc.storage)
        (guard := .binary .eq (.storage (wardsRef sender)) (.intLit 1))
        (rest := [.assign .storage (wardsRef (.var "usr")) (.intLit 1)])
        (by simp [evm0, initState]; exact hwv)
        hguard
      simpa [ExecTransitionBody, relyTransition, nonpayable, auth, evm0, locals,
        flipperUsrStore] using ExecFuncBody.execBlockRevert hblock
    rw [hself] at hbody
    have hauthSolc :
        solcSlotWord σ I (solcMappingSlot ⟨0⟩ (solcSourceWord I)) ≠ ⟨1⟩ := by
      simpa [callerSlot, flipperCallerWardsSlot, solcSlotWordAt] using hauthEvm
    have hrev := RD.flipperAuthCheckRevert
      (pc := ⟨5116⟩) (okPc := ⟨5198⟩) (key := key) (ret := ⟨323⟩) (R := [sel])
      (by simpa [key, flipperUsrKey] using hroutine)
      (by
        unfold flipperAuthCheckWf
        repeat' first | apply And.intro | native_decide)
      (by
        unfold flipperAuthCodecopyRevertTailWf flipperAuthTailPc
        repeat' first | apply And.intro | native_decide)
      hauthSolc (by simp)
    exact hrev.reEquivExecutionRevert hcode hdispatch hdecode hbody

theorem flipperRelyBodyCoreDecodeFailed_short
    {σ σ₀ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = flipperBytecode) (hsize : I.calldata.size < UInt256.size)
    (hsz4 : 4 ≤ I.calldata.size) (hshort : I.calldata.size < 36)
    (hdispatch : dispatchMsg contract I.calldata = some relyTransition)
    (hreach : ∃ k C, RD flipperBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨711⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    runtimeRefinementFor config contract σ σ₀ g A I := by
  have hlt :
      UInt256.lt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨32⟩ = ⟨1⟩ := by
    apply ult_one
    rw [usub_ofNat_word_toNat (by simpa using hsz4) hsize]
    change I.calldata.size - 4 < 32
    omega
  have hrev := RD.solcExternalStaticArgsShortReverts
    (code := flipperBytecode) (sel := sel) (entry := ⟨711⟩) (ret := ⟨323⟩)
    (decoded := ⟨733⟩) (need := ⟨32⟩) hreach
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide) hlt
  exact hrev.reEquivDecodingFailed hcode hdispatch
    (flipperDecode_rely_none_short hsz4 hshort)

theorem flipperRelyBodyCore {σ σ₀ A I} {g : UInt256}
    (hcode : I.code = flipperBytecode)
    (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I (flipperSelBytes 11))
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor config contract σ σ₀ g A I := by
  have hsz4 : 4 ≤ I.calldata.size :=
    calldata_size_ge_of_selIs I (flipperSelBytes 11) rfl hsel
  have hdispatch : dispatchMsg contract I.calldata = some relyTransition :=
    flipperDispatchRely hsel
  have hreach := flipperReachRelyBody
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := Sat256.ofUInt256 g)
    hcode hwv hsz4 hsize hsel
  by_cases hsz36 : 36 ≤ I.calldata.size
  · exact flipperRelyBodyCoreOk hcode hwv hsz36 hsize hdispatch
      (flipperDecode_rely_ok hsz36) hreach hexists
  · exact flipperRelyBodyCoreDecodeFailed_short hcode hsize hsz4 (by omega)
      hdispatch hreach

end Benchmarks.Dss.Flipper
