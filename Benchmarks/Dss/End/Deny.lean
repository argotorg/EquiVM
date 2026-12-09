import Benchmarks.Dss.End.Rely

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Benchmarks.Dss.End

/-! ## `deny(address)` -/

abbrev endDenyConcreteSelector : ByteArray := selectorBytes 0x9c 0x52 0xa7 0xf1

/-- The storage map after `wards[usr] = 0`. -/
def endDenySlots (s : SlotMap) (I : ExecutionEnv) : SlotMap :=
  s.store (endRelyUsrStorageSlot I) ⟨0⟩

theorem endDecode_deny_ok {I : ExecutionEnv} (hsz36 : 36 ≤ I.calldata.size) :
    config.externalABI.decodeCalldata? (denyTransition.params.map Param.name)
      (transitionSignature denyTransition).paramTypes I.calldata = some (endRelyStore I) := by
  simpa [config, denyTransition, endRelyStore, endRelyUsrValue, endRelyUsrWord,
    calldataWord] using
    decodeCalldata_legacyAddress_ok (cd := I.calldata) (x := "usr") hsz36

theorem endDecode_deny_none_short {I : ExecutionEnv}
    (hsz4 : 4 ≤ I.calldata.size) (hshort : I.calldata.size < 36) :
    config.externalABI.decodeCalldata? (denyTransition.params.map Param.name)
      (transitionSignature denyTransition).paramTypes I.calldata = none := by
  simpa [config, denyTransition] using
    decodeCalldata_legacyAddress_none_short (cd := I.calldata) (x := "usr") hsz4 hshort

section Stele

variable {evm₀ : EVM.State}

theorem denyAssign (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv) :
    assignStorageRef? config { contract := contract, locals := endRelyStore I }
      (evm₀.setStorage s) .storage (wardsRef (.var "usr")) (.int 0) =
        .ok ({ contract := contract, locals := endRelyStore I },
          evm₀.setStorage (endDenySlots s I)) := by
  apply assignStorageRef_storage_scalar (hbackend := rfl)
      (ty := uint256St)
      (loc := wordLoc (endRelyUsrStorageSlot I)) (hleaf := Or.inl ⟨_, rfl⟩)
      (hbase := endRelyStore_wards I)
      (her := evalStorageRef_endRely_usr _ I)
      (hty := by simp [storageTypeAt?, storageTypeStep?, contract, storageDecls, uint256St])
      (hloc := by rfl)
  exact storageLocStore_threaded hex (storageLocStore_uint256 s (endRelyUsrStorageSlot I) ⟨0⟩)

theorem endDenyBodyReturns (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (hsrc : evm₀.executionEnv.source = I.source)
    (hauth : s.load (endRelyAuthStorageSlot I) = ⟨1⟩)
    (hperm : evm₀.executionEnv.perm = true) :
    ExecTransitionBody config contract (evm₀.setStorage s) (endRelyStore I)
      denyTransition.body
      (.returned { contract := contract, locals := endRelyStore I }
        (evm₀.setStorage (endDenySlots s I)) none) := by
  refine ExecFuncBody.execBlockOK ?_
  simpa [denyTransition, nonpayable, auth] using
    nonpayableRequireAssignStorageBlock (hperm := by simpa using hperm)
      (cfg := config)
      (stele := { contract := contract, locals := endRelyStore I })
      (evm := evm₀.setStorage s)
      (evm' := evm₀.setStorage (endDenySlots s I))
      (guard := .binary .eq (.storage (wardsRef sender)) (.intLit 1))
      (rhs := .intLit 0)
      (ref := wardsRef (.var "usr"))
      (value := .int 0)
      (by simpa using hwv)
      (evalExpr_endRely_auth_true hex s I hsrc hauth)
      (by simp [evalExpr?, pure])
      (denyAssign hex s I)

theorem endDenyBodyStatic (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (hsrc : evm₀.executionEnv.source = I.source)
    (hauth : s.load (endRelyAuthStorageSlot I) = ⟨1⟩)
    (hperm : evm₀.executionEnv.perm = false) :
    ExecTransitionBody config contract (evm₀.setStorage s) (endRelyStore I)
      denyTransition.body .staticViolation := by
  refine ExecFuncBody.execBlockStatic ?_
  simpa [denyTransition, nonpayable, auth] using
    nonpayableRequireAssignStorageBlockStatic
      (cfg := config)
      (stele := { contract := contract, locals := endRelyStore I })
      (evm := evm₀.setStorage s)
      (guard := .binary .eq (.storage (wardsRef sender)) (.intLit 1))
      (rhs := .intLit 0)
      (ref := wardsRef (.var "usr"))
      (value := .int 0)
      (rest := [])
      (by simpa using hwv)
      (evalExpr_endRely_auth_true hex s I hsrc hauth)
      (by simp [evalExpr?, pure])
      (denyAssign hex s I)
      (by simpa using hperm)

theorem endDenyBodyReverts (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (hsrc : evm₀.executionEnv.source = I.source)
    (hauth : s.load (endRelyAuthStorageSlot I) ≠ ⟨1⟩) :
    ExecTransitionBody config contract (evm₀.setStorage s) (endRelyStore I)
      denyTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  simpa [denyTransition, nonpayable, auth] using
    nonpayableSecondRequireReverts
      (cfg := config)
      (stele := { contract := contract, locals := endRelyStore I })
      (evm := evm₀.setStorage s)
      (guard := .binary .eq (.storage (wardsRef sender)) (.intLit 1))
      (rest := [.assign .storage (wardsRef (.var "usr")) (.intLit 0)])
      (by simpa using hwv)
      (evalExpr_endRely_auth_false hex s I hsrc hauth)

end Stele

/-! ### Dispatch reachability -/

abbrev endDenyFirstArmPc : UInt256 := ⟨223⟩
abbrev endDenyEntryPc : UInt256 := ⟨941⟩
abbrev endDenyDecodedPc : UInt256 := ⟨963⟩
abbrev endDenyAuthPc : UInt256 := ⟨7500⟩
abbrev endDenyStorePc : UInt256 := ⟨7589⟩

set_option maxHeartbeats 1000000 in
theorem endDenyArmsWellFormed :
    ∀ j, j ≤ 3 → armWellFormed endBytecode (nthArmPc endBytecode endDenyFirstArmPc j) := by
  intro j hj
  interval_cases j <;>
    (dsimp [armWellFormed]
     repeat' first | apply And.intro | native_decide)

theorem endReachDenyBody {σ σ₀ A I} {g : Sat256}
    (hcode : I.code = endBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I endDenyConcreteSelector) :
    ∃ k C, RD endBytecode I g (initState σ σ₀ g A I)
        endDenyEntryPc [endSelWord I] solcFreePtrMem (UInt256.ofNat 3)
        ByteArray.empty σ k C := by
  have hword : endSelWord I = ⟨0x9c52a7f1⟩ :=
    endSelWord_eq_of_beq I hsz 0x9c 0x52 0xa7 0xf1 ⟨0x9c52a7f1⟩
      (by native_decide) (by simpa [selIs, endDenyConcreteSelector, selectorBytes] using hsel)
  obtain ⟨_, _, hfirst⟩ :=
    endReachGroup223FirstArm (σ := σ) (σ₀ := σ₀)
      (A := A) (I := I) (g := g) hcode hwv hsz hsize
      (by rw [hword]; native_decide)
      (by rw [hword]; native_decide)
      (by rw [hword]; native_decide)
  have heq0 : ∀ j, j < 3 →
      UInt256.eq (armSelNat endBytecode (nthArmPc endBytecode endDenyFirstArmPc j))
        (endSelWord I) = ⟨0⟩ := by
    intro j hj
    interval_cases j <;> rw [hword] <;> native_decide
  have htake :
      UInt256.eq (armSelNat endBytecode (nthArmPc endBytecode endDenyFirstArmPc 3))
        (endSelWord I) ≠ ⟨0⟩ := by
    rw [hword]
    native_decide
  exact RD.dispatchTo endDenyEntryPc 3 hfirst
    (fun j hj => endDenyArmsWellFormed j (le_trans hj (by omega)))
    heq0 htake (by jump_dest) (by native_decide) (by simp)

/-! ### Runtime trace -/

theorem endDenyX_decoded {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hreach : ∃ k C, RD endBytecode I g
      (initState σ σ₀ g A I) endDenyEntryPc [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD endBytecode I g
        (initState σ σ₀ g A I) endDenyAuthPc
        [endRelyUsrMaskedWord I, endRelyReturnPc, sel]
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, hdecoded⟩ := RD.solcOneAddressExternalLenOk
    (code := endBytecode) (sel := sel)
    (entry := endDenyEntryPc) (ret := endRelyReturnPc) (decoded := endDenyDecodedPc) hreach
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (by jump_dest) hsz36 hsize
  obtain ⟨_, _, hroutine⟩ := RD.solcOneAddressExternalMaskAndJumpMasked
    (code := endBytecode) (decoded := endDenyDecodedPc) (ret := endRelyReturnPc)
    (routine := endDenyAuthPc) (R := [sel]) hdecoded
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide) (by jump_dest) (by simp)
  exact ⟨_, _, by simpa [endRelyUsrMaskedWord, endRelyUsrWord, calldataWord] using hroutine⟩

theorem endDenyX_shortarg {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hshort : I.calldata.size < 36)
    (hreach : ∃ k C, RD endBytecode I g
      (initState σ σ₀ g A I) endDenyEntryPc [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev endBytecode g (initState σ σ₀ g A I) := by
  have hlt :
      UInt256.lt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨32⟩ = ⟨1⟩ := by
    apply ult_one
    rw [usub_ofNat_word_toNat (by simpa using hsz4) hsize]
    change I.calldata.size - 4 < 32
    omega
  exact RD.solcExternalStaticArgsShortReverts
    (code := endBytecode) (sel := sel)
    (entry := endDenyEntryPc) (ret := endRelyReturnPc) (decoded := endDenyDecodedPc)
    (need := ⟨32⟩) hreach
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide) hlt

theorem endDenyX_authorized {σ I} {g : Sat256} {s0 : State} {k C : ℕ}
    {sel : UInt256} (hauth : endRelyAuthWord σ I = ⟨1⟩)
    (h : RD endBytecode I g s0 endDenyAuthPc
      [endRelyUsrMaskedWord I, endRelyReturnPc, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k' C', RD endBytecode I g s0 endDenyStorePc
      [endRelyUsrMaskedWord I, endRelyReturnPc, sel]
      (endRelyAuthHashMem I) (UInt256.ofNat 3) ByteArray.empty σ k' C' := by
  have hauthSolc :
      solcSlotWord σ I (solcMappingSlot ⟨0⟩ (solcSourceWord I)) = ⟨1⟩ := by
    simpa [endRelyAuthWord, solcSlotWordAt, endRelyAuthStorageSlot_eq_mapSlot_source I,
      mapSlot] using hauth
  simpa [endRelyAuthHashMem] using
    RD.endAuthCheckOk
      (code := endBytecode) (pc := endDenyAuthPc) (okPc := endDenyStorePc)
      (key := endRelyUsrMaskedWord I) (ret := endRelyReturnPc) (R := [sel])
      h
      (by
        unfold endAuthCheckWf
        repeat' first | apply And.intro | native_decide)
      hauthSolc (by jump_dest) (by simp)

theorem endDenyX_unauthorized {σ I} {g : Sat256} {s0 : State} {k C : ℕ}
    {sel : UInt256} (hauth : endRelyAuthWord σ I ≠ ⟨1⟩)
    (h : RD endBytecode I g s0 endDenyAuthPc
      [endRelyUsrMaskedWord I, endRelyReturnPc, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev endBytecode g s0 := by
  have hauthSolc :
      solcSlotWord σ I (solcMappingSlot ⟨0⟩ (solcSourceWord I)) ≠ ⟨1⟩ := by
    simpa [endRelyAuthWord, solcSlotWordAt, endRelyAuthStorageSlot_eq_mapSlot_source I,
      mapSlot] using hauth
  exact RD.endAuthCheckRevert
    (code := endBytecode) (pc := endDenyAuthPc) (okPc := endDenyStorePc)
    (key := endRelyUsrMaskedWord I) (ret := endRelyReturnPc) (R := [sel])
    h
    (by
      unfold endAuthCheckWf
      repeat' first | apply And.intro | native_decide)
    (by
      unfold solcErrorStringRevertTailWf endAuthTailPc endNotAuthorizedRawWord
      repeat' first | apply And.intro | native_decide)
    hauthSolc (by simp)

theorem endDenyX_storeAuthorizedSplit {σ I} {g : Sat256} {s0 : State} {k C : ℕ}
    {sel : UInt256}
    (h : RD endBytecode I g s0 endDenyStorePc
      [endRelyUsrMaskedWord I, endRelyReturnPc, sel]
      (endRelyAuthHashMem I) (UInt256.ofNat 3) ByteArray.empty σ k C) :
    (I.perm = true ∧
      RDret endBytecode g s0
        (sstoreAccountMap I.codeOwner σ (endRelyUsrStorageSlot I) ⟨0⟩)
        ByteArray.empty) ∨
      (I.perm = false ∧ RDstatic endBytecode g s0) := by
  have hstoreSlot :
      UInt256.ofNat (fromByteArrayBigEndian
          (KEC ((endRelyStoreHashMem I).readWithPadding 0 64))) =
        mapSlot (endRelyUsrMaskedWord I) ⟨0⟩ := by
    simpa [endRelyStoreHashMem, mapSlot, solcMappingSlot] using
      twoWordHashMem_solcMappingSlot (⟨0⟩ : UInt256) (endRelyUsrMaskedWord I)
        (endRelyAuthHashMem_size I)
  have rdMasked := evm_run h with [
    raw jumpdest (by native_decide) (by evm_ov),
    raw push1 ⟨1⟩ (by native_decide) (by evm_ov),
    raw push1 ⟨1⟩ (by native_decide) (by evm_ov),
    raw push1 ⟨160⟩ (by native_decide) (by evm_ov),
    raw shl (by native_decide) (by evm_ov),
    raw sub (by native_decide) (by evm_ov),
    raw dup2 (by native_decide) (by evm_ov),
    raw and (by native_decide) (by evm_ov)]
  have hmask :
      UInt256.land
          (UInt256.sub (UInt256.shiftLeft (⟨1⟩ : UInt256) ⟨160⟩) ⟨1⟩)
          (endRelyUsrMaskedWord I)
        = endRelyUsrMaskedWord I := by
    rw [u256_land_comm]
    rw [show UInt256.sub (UInt256.shiftLeft (⟨1⟩ : UInt256) ⟨160⟩) ⟨1⟩ =
      solcAddrMask from by decide]
    exact solcAddrMask_clean (endRelyUsrMaskedWord_canonical I)
  have hmask' :
      UInt256.land (endRelyUsrMaskedWord I)
          (UInt256.sub (UInt256.shiftLeft (⟨1⟩ : UInt256) ⟨160⟩) ⟨1⟩)
        = endRelyUsrMaskedWord I := by
    rw [u256_land_comm]
    exact hmask
  rw [hmask'] at rdMasked
  have rdMstoreKeyPrefix := evm_run rdMasked with [
    raw push1 ⟨0⟩ (by native_decide) (by evm_ov),
    raw dup2 (by native_decide) (by evm_ov),
    raw dup2 (by native_decide) (by evm_ov)]
  have rdKeyMem := rdMstoreKeyPrefix.mstore 0
    (wordAt0Mem (endRelyUsrMaskedWord I) (endRelyAuthHashMem I))
    (UInt256.ofNat 3) (by native_decide) mem_cost (by rfl) (by native_decide)
    (by evm_ov)
  have rdMstoreSlotPrefix := evm_run rdKeyMem with [
    raw push1 ⟨32⟩ (by native_decide) (by evm_ov),
    raw dup2 (by native_decide) (by evm_ov),
    raw swap1 (by native_decide) (by evm_ov)]
  have rdHashMem := rdMstoreSlotPrefix.mstore 0 (endRelyStoreHashMem I)
    (UInt256.ofNat 3) (by native_decide) mem_cost (by rfl) (by native_decide)
    (by evm_ov)
  have rdKeccakPrefix := evm_run rdHashMem with [
    raw push1 ⟨64⟩ (by native_decide) (by evm_ov),
    raw dup1 (by native_decide) (by evm_ov),
    raw dup3 (by native_decide) (by evm_ov)]
  have rdSlot := rdKeccakPrefix.keccak256 0 (mapSlot (endRelyUsrMaskedWord I) ⟨0⟩)
    (UInt256.ofNat 3) (by native_decide) mem_cost hstoreSlot (by native_decide)
    (by evm_ov)
  have rdSstorePrefix := evm_run rdSlot with [
    raw dup3 (by native_decide) (by evm_ov),
    raw swap1 (by native_decide) (by evm_ov)]
  have hstoreDec : decode endBytecode ⟨7617⟩ = some (.SSTORE, none) := by native_decide
  by_cases hperm : I.perm = true
  swap
  · exact Or.inr ⟨by simpa using hperm,
      rdSstorePrefix.sstoreStatic (by simpa using hperm) hstoreDec (by evm_ov)⟩
  refine Or.inl ⟨hperm, ?_⟩
  obtain ⟨_, _, rdStoredRaw⟩ := rdSstorePrefix.sstore hperm hstoreDec
    (by simp only [List.length_cons, List.length_nil]; omega)
  have rdStored := by
    simpa [endRelyUsrStorageSlot_eq_mapSlot_masked I] using rdStoredRaw
  have rdMload := rdStored.mload 0 ⟨128⟩ (UInt256.ofNat 3) (by native_decide) mem_cost
    (mloadFreePtrValue (by rw [endRelyStoreHashMem_size I]; decide)
      (endRelyStoreHashMem_read64 I))
    (by native_decide) (by evm_ov)
  have rdTopic := rdMload.pushConst
    (⟨0x184450df2e323acec0ed3b5c7531b81f9b4cdef7914dfd4c0a4317416bb5251b⟩ :
      UInt256)
    (width := 32) (op := .PUSH32) (by decide) (by native_decide) (by evm_ov)
  have rdLogPrefix := evm_run rdTopic with [
    raw swap2 (by native_decide) (by evm_ov),
    raw swap1 (by native_decide) (by evm_ov)]
  have rdLog := RD.log2
    (a := ⟨128⟩) (b := ⟨0⟩)
    (c := ⟨0x184450df2e323acec0ed3b5c7531b81f9b4cdef7914dfd4c0a4317416bb5251b⟩)
    (d := endRelyUsrMaskedWord I)
    (t := [endRelyUsrMaskedWord I, endRelyReturnPc, sel])
    0
    (UInt256.ofNat
      (MachineState.M (UInt256.ofNat 3).toNat (⟨128⟩ : UInt256).toNat
        (⟨0⟩ : UInt256).toNat))
    rdLogPrefix (by native_decide) hperm mem_cost (by native_decide)
    (by simp only [List.length_cons, List.length_nil]; omega)
  have rdPop := RD.pop (a := endRelyUsrMaskedWord I) (t := [endRelyReturnPc, sel]) rdLog
    (by native_decide) (by evm_ov)
  have rdRet := RD.jump (a := endRelyReturnPc) (t := [sel]) rdPop
    (by native_decide) (by jump_dest) (by evm_ov)
  have rdStopPc := RD.jumpdest (pc := endRelyReturnPc) (stk := [sel]) rdRet
    (by native_decide) (by evm_ov)
  have hstop := RD.stop rdStopPc (by native_decide) (by evm_ov)
  simpa [endRelyUsrStorageSlot_eq_mapSlot_masked I] using hstop

theorem endX_deny_okSplit {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hauth : endRelyAuthWord σ I = ⟨1⟩)
    (hreach : ∃ k C, RD endBytecode I g
      (initState σ σ₀ g A I) endDenyEntryPc [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    (I.perm = true ∧
      RDret endBytecode g (initState σ σ₀ g A I)
        (sstoreAccountMap I.codeOwner σ (endRelyUsrStorageSlot I) ⟨0⟩)
        ByteArray.empty) ∨
      (I.perm = false ∧ RDstatic endBytecode g (initState σ σ₀ g A I)) := by
  obtain ⟨_, _, hdecoded⟩ := endDenyX_decoded (g := g) hsz36 hsize hreach
  obtain ⟨_, _, hokPc⟩ := endDenyX_authorized (I := I) hauth hdecoded
  exact endDenyX_storeAuthorizedSplit hokPc

theorem endX_deny_unauthorized {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hauth : endRelyAuthWord σ I ≠ ⟨1⟩)
    (hreach : ∃ k C, RD endBytecode I g
      (initState σ σ₀ g A I) endDenyEntryPc [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev endBytecode g (initState σ σ₀ g A I) := by
  obtain ⟨_, _, hdecoded⟩ := endDenyX_decoded (g := g) hsz36 hsize hreach
  exact endDenyX_unauthorized (I := I) hauth hdecoded

/-! ### Equivalence wrapper -/

theorem endDenyBodyCoreOk
    {σ σ₀ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = endBytecode)
    (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsz36 : 36 ≤ I.calldata.size)
    (hauth : endRelyAuthWord σ I = ⟨1⟩)
    (hdispatch : dispatchMsg contract I.calldata = some denyTransition)
    (hdecode :
      config.externalABI.decodeCalldata? (denyTransition.params.map Param.name)
        (transitionSignature denyTransition).paramTypes I.calldata = some (endRelyStore I))
    (hreach : ∃ k C, RD endBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) endDenyEntryPc [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor config contract σ σ₀ g A I := by
  obtain ⟨acc, hacc⟩ := Option.ne_none_iff_exists'.1 hexists
  have hex := codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hself := setStorage_initState_self (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hauthS := (solcSlotWord_of_get? hacc (endRelyAuthStorageSlot I)).symm.trans hauth
  rcases endX_deny_okSplit (g := Sat256.ofUInt256 g) hsz36 hsize hauth hreach with
    ⟨hperm, hret⟩ | ⟨hperm, hstatic⟩
  swap
  · have hbody := endDenyBodyStatic hex acc.storage I (by simp only [initState]; exact hwv)
      (by simp [initState]) hauthS (by simp only [initState]; exact hperm)
    rw [hself] at hbody
    exact hstatic.reEquivStaticHalt hcode hdispatch hdecode hbody
  have hbody := endDenyBodyReturns hex acc.storage I (by simp only [initState]; exact hwv)
    (by simp [initState]) hauthS (by simp only [initState]; exact hperm)
  rw [hself] at hbody
  exact hret.reEquivExecutionGen hcode hdispatch hdecode hbody
      (by rw [sstoreAccountMap_of_get? hacc, setStorage_initState_accountMap hacc]; rfl)
      (by
        simpa [denyTransition] using
          (returnEquiv.fallthrough (o := ByteArray.empty) (r := none) (t := [])
            (dvs := []) rfl (by native_decide) (by native_decide)))

theorem endDenyBodyCoreUnauthorized
    {σ σ₀ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = endBytecode)
    (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsz36 : 36 ≤ I.calldata.size)
    (hauth : endRelyAuthWord σ I ≠ ⟨1⟩)
    (hdispatch : dispatchMsg contract I.calldata = some denyTransition)
    (hdecode :
      config.externalABI.decodeCalldata? (denyTransition.params.map Param.name)
        (transitionSignature denyTransition).paramTypes I.calldata = some (endRelyStore I))
    (hreach : ∃ k C, RD endBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) endDenyEntryPc [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor config contract σ σ₀ g A I := by
  obtain ⟨acc, hacc⟩ := Option.ne_none_iff_exists'.1 hexists
  have hex := codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hself := setStorage_initState_self (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hauthS : SlotMap.load acc.storage (endRelyAuthStorageSlot I) ≠ ⟨1⟩ := by
    rw [← solcSlotWord_of_get? hacc]; exact hauth
  have hbody := endDenyBodyReverts hex acc.storage I (by simp only [initState]; exact hwv)
    (by simp [initState]) hauthS
  rw [hself] at hbody
  exact (endX_deny_unauthorized (g := Sat256.ofUInt256 g) hsz36 hsize hauth hreach)
    |>.reEquivExecutionRevert hcode hdispatch hdecode hbody

theorem endDenyBodyCoreDecodeFailed_short
    {σ σ₀ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = endBytecode)
    (hsize : I.calldata.size < UInt256.size)
    (hsz4 : 4 ≤ I.calldata.size) (hshort : I.calldata.size < 36)
    (hdispatch : dispatchMsg contract I.calldata = some denyTransition)
    (hreach : ∃ k C, RD endBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) endDenyEntryPc [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    runtimeRefinementFor config contract σ σ₀ g A I := by
  exact (endDenyX_shortarg (g := Sat256.ofUInt256 g) hsz4 hsize hshort hreach)
    |>.reEquivDecodingFailed hcode hdispatch (endDecode_deny_none_short hsz4 hshort)

theorem endDenyBody {σ σ₀ A I} {g : UInt256}
    (hcode : I.code = endBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I (selectorOf denyTransition))
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor config contract σ σ₀ g A I := by
  have hsel' : selIs I endDenyConcreteSelector := by
    simpa [endDenySelectorBytes, endDenyConcreteSelector] using hsel
  have hsz4 : 4 ≤ I.calldata.size :=
    calldata_size_ge_of_selIs I endDenyConcreteSelector (by rfl) hsel'
  have hdispatch : dispatchMsg contract I.calldata = some denyTransition :=
    endDispatchDeny hsel
  have hreach := endReachDenyBody
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := Sat256.ofUInt256 g)
    hcode hwv hsz4 hsize hsel'
  by_cases hsz36 : 36 ≤ I.calldata.size
  · by_cases hauth : endRelyAuthWord σ I = ⟨1⟩
    · exact endDenyBodyCoreOk (hexists := hexists) hcode hsize hwv hsz36 hauth hdispatch
        (endDecode_deny_ok hsz36) hreach
    · exact endDenyBodyCoreUnauthorized (hexists := hexists) hcode hsize hwv hsz36 hauth hdispatch
        (endDecode_deny_ok hsz36) hreach
  · exact endDenyBodyCoreDecodeFailed_short hcode hsize hsz4 (by omega)
      hdispatch hreach

end Benchmarks.Dss.End
