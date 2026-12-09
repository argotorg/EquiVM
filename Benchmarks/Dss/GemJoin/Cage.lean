import Benchmarks.Dss.GemJoin.Dispatch

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace Benchmarks.Dss.GemJoin

/-! ## `cage()` -/

/-- The storage map after `live = 0`. -/
def cageSlots (s : SlotMap) : SlotMap :=
  s.store ⟨5⟩ ⟨0⟩

theorem gemJoinDecode_cage {I : ExecutionEnv} (hsz : 4 ≤ I.calldata.size) :
    config.externalABI.decodeCalldata? (cageTransition.params.map Param.name)
      (transitionSignature cageTransition).paramTypes I.calldata = some ∅ := by
  show config.externalABI.decodeCalldata? [] [] I.calldata = some ∅
  exact decodeCalldata_empty_ok hsz

section Stele

variable {evm₀ : EVM.State}

theorem cageAssignLive (hex : CodeOwnerExists evm₀) (s : SlotMap) :
    assignStorageRef? config { contract := contract, locals := ∅ }
      (evm₀.setStorage s) .storage liveRef (.int 0) =
        .ok ({ contract := contract, locals := ∅ },
          evm₀.setStorage (cageSlots s)) := by
  apply assignStorageRef_storage_scalar (hbackend := rfl)
      (ty := uint256St)
      (er := ({ base := "live", steps := [] } : EvaledStorageRef))
      (loc := wordLoc ⟨5⟩) (hleaf := by first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
      (hbase := by simp [liveRef])
      (her := by simp [evalStorageRef, evalStorageRefSteps, liveRef, EvalResult.bind, pure, bind])
      (hty := by simp [storageTypeAt?, contract, storageDecls, uint256St])
      (hloc := by rfl)
  exact storageLocStore_threaded hex (storageLocStore_uint256 s ⟨5⟩ ⟨0⟩)

theorem gemJoinCageBodyReturns (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (hsrc : evm₀.executionEnv.source = I.source)
    (hauth : s.load (relyAuthStorageSlot I) = ⟨1⟩)
    (hperm : evm₀.executionEnv.perm = true) :
    ExecTransitionBody config contract (evm₀.setStorage s) ∅ cageTransition.body
      (.returned { contract := contract, locals := ∅ }
        (evm₀.setStorage (cageSlots s)) none) := by
  refine ExecFuncBody.execBlockOK ?_
  simpa [cageTransition, nonpayable, auth] using
    nonpayableRequireAssignStorageBlock (hperm := by simpa using hperm)
      (cfg := config)
      (stele := { contract := contract, locals := ∅ })
      (evm := evm₀.setStorage s)
      (evm' := evm₀.setStorage (cageSlots s))
      (guard := .binary .eq (.storage (wardsRef sender)) (.intLit 1))
      (rhs := .intLit 0)
      (ref := liveRef)
      (value := .int 0)
      (by simpa using hwv)
      (evalExpr_auth_true_of_wards_none hex s I ∅ (by simp) hsrc hauth)
      (by simp [evalExpr?, pure])
      (cageAssignLive hex s)

theorem gemJoinCageBodyStatic (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (hsrc : evm₀.executionEnv.source = I.source)
    (hauth : s.load (relyAuthStorageSlot I) = ⟨1⟩)
    (hperm : evm₀.executionEnv.perm = false) :
    ExecTransitionBody config contract (evm₀.setStorage s) ∅ cageTransition.body
      .staticViolation := by
  refine ExecFuncBody.execBlockStatic ?_
  simpa [cageTransition, nonpayable, auth] using
    nonpayableRequireAssignStorageBlockStatic
      (cfg := config)
      (stele := { contract := contract, locals := ∅ })
      (evm := evm₀.setStorage s)
      (guard := .binary .eq (.storage (wardsRef sender)) (.intLit 1))
      (rhs := .intLit 0)
      (ref := liveRef)
      (value := .int 0)
      (rest := [])
      (by simpa using hwv)
      (evalExpr_auth_true_of_wards_none hex s I ∅ (by simp) hsrc hauth)
      (by simp [evalExpr?, pure])
      (cageAssignLive hex s)
      (by simpa using hperm)

theorem gemJoinCageBodyReverts (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (hsrc : evm₀.executionEnv.source = I.source)
    (hauth : s.load (relyAuthStorageSlot I) ≠ ⟨1⟩) :
    ExecTransitionBody config contract (evm₀.setStorage s) ∅ cageTransition.body
      .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  simpa [cageTransition, nonpayable, auth] using
    nonpayableSecondRequireReverts
      (cfg := config)
      (stele := { contract := contract, locals := ∅ })
      (evm := evm₀.setStorage s)
      (guard := .binary .eq (.storage (wardsRef sender)) (.intLit 1))
      (rest := [.assign .storage liveRef (.intLit 0)])
      (by simpa using hwv)
      (evalExpr_auth_false_of_wards_none hex s I ∅ (by simp) hsrc hauth)

end Stele

theorem gemJoinReachCageBody {σ σ₀ A I} {g : Sat256}
    (hcode : I.code = gemJoinBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I (gemJoinSelBytes 0)) :
    ∃ k C, RD gemJoinBytecode I g (initState σ σ₀ g A I)
        ⟨294⟩ [gemJoinSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
        σ k C := by
  have hword : gemJoinSelWord I = ⟨0x69245009⟩ :=
    gemJoinSelWord_eq_of_beq I hsz 0x69 0x24 0x50 0x09 ⟨0x69245009⟩
      (by native_decide) (by simpa [gemJoinSelBytes] using hsel)
  have hroot :
      UInt256.gt (armSelNat gemJoinBytecode gemJoinRootSplitPc) (gemJoinSelWord I) ≠ ⟨0⟩ := by
    rw [hword]
    native_decide
  have heq0 : ∀ j, j < 3 →
      UInt256.eq (armSelNat gemJoinBytecode (nthArmPc gemJoinBytecode gemJoinLowFirstArmPc j))
        (gemJoinSelWord I) = ⟨0⟩ := by
    intro j hj
    interval_cases j
    all_goals
      rw [hword]
      native_decide
  have htake :
      UInt256.eq (armSelNat gemJoinBytecode (nthArmPc gemJoinBytecode gemJoinLowFirstArmPc 3))
        (gemJoinSelWord I) ≠ ⟨0⟩ := by
    rw [hword]
    native_decide
  exact gemJoinReachLowBody 3 (by omega) ⟨294⟩ hcode hwv hsz hsize hroot heq0 htake
    (by jump_dest) (by native_decide)

theorem gemJoinCageX_enter {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hreach : ∃ k C, RD gemJoinBytecode I g
      (initState σ σ₀ g A I) ⟨294⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD gemJoinBytecode I g (initState σ σ₀ g A I) ⟨1191⟩
        [⟨254⟩, sel]
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, h294⟩ := hreach
  have rd295 := h294.jumpdest (by native_decide) (by evm_ov)
  have rd298 := rd295.push2 ⟨254⟩ (by native_decide) (by evm_ov)
  have rd301 := rd298.push2 ⟨1191⟩ (by native_decide) (by evm_ov)
  exact ⟨_, _, rd301.jump (by native_decide) (by jump_dest) (by evm_ov)⟩

set_option maxHeartbeats 1000000 in
theorem gemJoinCageX_authorized {σ I} {g : Sat256} {s0 : State} {k C : ℕ}
    {sel : UInt256} (hauth : relyAuthWord σ I = ⟨1⟩)
    (h : RD gemJoinBytecode I g s0 ⟨1191⟩ [⟨254⟩, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k' C', RD gemJoinBytecode I g s0 ⟨1284⟩ [⟨254⟩, sel]
      (relyAuthHashMem I) (UInt256.ofNat 3) ByteArray.empty σ k' C' := by
  have hauthSlot :
      UInt256.ofNat (fromByteArrayBigEndian
          (KEC ((relyAuthHashMem I).readWithPadding 0 64))) =
        mapSlot (relySourceWord I) ⟨0⟩ := by
    simpa [relyAuthHashMem, mapSlot, solcMappingSlot] using
      twoWordHashMem_solcMappingSlot (⟨0⟩ : UInt256) (relySourceWord I)
        solcFreePtrMem_size
  have rd1197pre := evm_run h with [
    raw jumpdest (by native_decide) (by evm_ov),
    raw caller (by native_decide) (by evm_ov),
    raw push1 ⟨0⟩ (by native_decide) (by evm_ov),
    raw swap1 (by native_decide) (by evm_ov),
    raw dup2 (by native_decide) (by evm_ov)]
  have rd1198 := rd1197pre.mstore 0 (wordAt0Mem (relySourceWord I) solcFreePtrMem)
    (UInt256.ofNat 3) (by native_decide) mem_cost (by rfl) (by native_decide) (by evm_ov)
  have rd1202pre := evm_run rd1198 with [
    raw push1 ⟨32⟩ (by native_decide) (by evm_ov),
    raw dup2 (by native_decide) (by evm_ov),
    raw swap1 (by native_decide) (by evm_ov)]
  have rd1203 := rd1202pre.mstore 0 (relyAuthHashMem I)
    (UInt256.ofNat 3) (by native_decide) mem_cost (by rfl) (by native_decide) (by evm_ov)
  have rd1206pre := evm_run rd1203 with [
    raw push1 ⟨64⟩ (by native_decide) (by evm_ov),
    raw swap1 (by native_decide) (by evm_ov)]
  have rd1207 := rd1206pre.keccak256 0 (mapSlot (relySourceWord I) ⟨0⟩)
    (UInt256.ofNat 3) (by native_decide) mem_cost hauthSlot (by native_decide)
    (by evm_ov)
  obtain ⟨k1208, C1208, rd1208raw⟩ := rd1207.sload (by native_decide) (by evm_ov)
  have rd1208 : RD gemJoinBytecode I g s0 ⟨1208⟩
      (relyAuthWord σ I :: ⟨254⟩ :: [sel])
      (relyAuthHashMem I) (UInt256.ofNat 3) ByteArray.empty σ k1208 C1208 := by
    simpa [relyAuthWord, solcSlotWordAt, relyAuthStorageSlot_eq_mapSlot_source I] using rd1208raw
  have rd1211pre := evm_run rd1208 with [
    raw push1 ⟨1⟩ (by native_decide) (by evm_ov),
    raw eq (by native_decide) (by evm_ov)]
  rw [hauth, u256_eq_refl] at rd1211pre
  have rd1214 := rd1211pre.pushConst (⟨1284⟩ : UInt256)
    (width := 2) (op := .PUSH2) (by decide) (by native_decide) (by evm_ov)
  exact ⟨_, _, rd1214.jumpiT (by native_decide) one_ne_zero_uint
    (by jump_dest) (by evm_ov)⟩

theorem gemJoinNotAuthorizedWord :
    UInt256.shiftLeft
      (⟨0x47656d4a6f696e2f6e6f742d617574686f72697a6564⟩ : UInt256) ⟨80⟩ =
      ⟨0x47656d4a6f696e2f6e6f742d617574686f72697a656400000000000000000000⟩ := by
  native_decide

set_option maxHeartbeats 1000000 in
theorem gemJoinCageX_unauthorized {σ I} {g : Sat256} {s0 : State} {k C : ℕ}
    {sel : UInt256} (hauth : relyAuthWord σ I ≠ ⟨1⟩)
    (h : RD gemJoinBytecode I g s0 ⟨1191⟩ [⟨254⟩, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev gemJoinBytecode g s0 := by
  have hauthSlot :
      UInt256.ofNat (fromByteArrayBigEndian
          (KEC ((relyAuthHashMem I).readWithPadding 0 64))) =
        mapSlot (relySourceWord I) ⟨0⟩ := by
    simpa [relyAuthHashMem, mapSlot, solcMappingSlot] using
      twoWordHashMem_solcMappingSlot (⟨0⟩ : UInt256) (relySourceWord I)
        solcFreePtrMem_size
  have rd1197pre := evm_run h with [
    raw jumpdest (by native_decide) (by evm_ov),
    raw caller (by native_decide) (by evm_ov),
    raw push1 ⟨0⟩ (by native_decide) (by evm_ov),
    raw swap1 (by native_decide) (by evm_ov),
    raw dup2 (by native_decide) (by evm_ov)]
  have rd1198 := rd1197pre.mstore 0 (wordAt0Mem (relySourceWord I) solcFreePtrMem)
    (UInt256.ofNat 3) (by native_decide) mem_cost (by rfl) (by native_decide) (by evm_ov)
  have rd1202pre := evm_run rd1198 with [
    raw push1 ⟨32⟩ (by native_decide) (by evm_ov),
    raw dup2 (by native_decide) (by evm_ov),
    raw swap1 (by native_decide) (by evm_ov)]
  have rd1203 := rd1202pre.mstore 0 (relyAuthHashMem I)
    (UInt256.ofNat 3) (by native_decide) mem_cost (by rfl) (by native_decide) (by evm_ov)
  have rd1206pre := evm_run rd1203 with [
    raw push1 ⟨64⟩ (by native_decide) (by evm_ov),
    raw swap1 (by native_decide) (by evm_ov)]
  have rd1207 := rd1206pre.keccak256 0 (mapSlot (relySourceWord I) ⟨0⟩)
    (UInt256.ofNat 3) (by native_decide) mem_cost hauthSlot (by native_decide)
    (by evm_ov)
  obtain ⟨k1208, C1208, rd1208raw⟩ := rd1207.sload (by native_decide) (by evm_ov)
  have rd1208 : RD gemJoinBytecode I g s0 ⟨1208⟩
      (relyAuthWord σ I :: ⟨254⟩ :: [sel])
      (relyAuthHashMem I) (UInt256.ofNat 3) ByteArray.empty σ k1208 C1208 := by
    simpa [relyAuthWord, solcSlotWordAt, relyAuthStorageSlot_eq_mapSlot_source I] using rd1208raw
  have rd1211pre := evm_run rd1208 with [
    raw push1 ⟨1⟩ (by native_decide) (by evm_ov),
    raw eq (by native_decide) (by evm_ov)]
  have heq : UInt256.eq (⟨1⟩ : UInt256) (relyAuthWord σ I) = ⟨0⟩ := by
    exact u256_eq_of_ne (by intro hbad; exact hauth hbad.symm)
  rw [heq] at rd1211pre
  have rd1214 := rd1211pre.pushConst (⟨1284⟩ : UInt256)
    (width := 2) (op := .PUSH2) (by decide) (by native_decide) (by evm_ov)
  have rd1215 := rd1214.jumpiNT (by native_decide) rfl (by evm_ov)
  exact RD.solcErrorStringRevertTail
    (pc := ⟨1215⟩)
    (len := ⟨22⟩)
    (rawWord := ⟨0x11d95b529bda5b8bdb9bdd0b585d5d1a1bdc9a5e9959⟩)
    (shift := ⟨82⟩)
    (word := ⟨0x47656d4a6f696e2f6e6f742d617574686f72697a656400000000000000000000⟩)
    (op := .PUSH22)
    (width := 22)
    rd1215
    (by
      unfold solcErrorStringRevertTailWf
      repeat' apply And.intro
      all_goals native_decide)
    (by decide)
    (by native_decide)
    (relyAuthHashMem_size I)
    (relyAuthHashMem_read64 I)
    (by simp only [List.length_cons, List.length_nil]; omega)

set_option maxHeartbeats 1000000 in
theorem gemJoinCageX_storeAuthorizedSplit {σ I} {g : Sat256} {s0 : State} {k C : ℕ}
    {sel : UInt256}
    (h : RD gemJoinBytecode I g s0 ⟨1284⟩ [⟨254⟩, sel]
      (relyAuthHashMem I) (UInt256.ofNat 3) ByteArray.empty σ k C) :
    (I.perm = true ∧
      RDret gemJoinBytecode g s0
        (sstoreAccountMap I.codeOwner σ ⟨5⟩ ⟨0⟩)
        ByteArray.empty) ∨
      (I.perm = false ∧ RDstatic gemJoinBytecode g s0) := by
  have rd1285 := h.jumpdest (by native_decide) (by evm_ov)
  have rd1291pre := evm_run rd1285 with [
    raw push1 ⟨0⟩ (by native_decide) (by evm_ov),
    raw push1 ⟨5⟩ (by native_decide) (by evm_ov),
    raw dup2 (by native_decide) (by evm_ov),
    raw swap1 (by native_decide) (by evm_ov)]
  have hstoreDec : decode gemJoinBytecode ⟨1291⟩ = some (.SSTORE, none) := by
    native_decide
  by_cases hperm : I.perm = true
  swap
  · exact Or.inr ⟨by simpa using hperm,
      rd1291pre.sstoreStatic (by simpa using hperm) hstoreDec (by evm_ov)⟩
  refine Or.inl ⟨hperm, ?_⟩
  obtain ⟨_, _, rd1292raw⟩ := rd1291pre.sstore hperm hstoreDec (by evm_ov)
  have rd1295pre := evm_run rd1292raw with [
    raw push1 ⟨64⟩ (by native_decide) (by evm_ov),
    raw mload 0 ⟨128⟩ (UInt256.ofNat 3) (by native_decide)
      mem_cost
      (mloadFreePtrValue (by rw [relyAuthHashMem_size I]; decide)
        (relyAuthHashMem_read64 I))
      (by native_decide) (by evm_ov)]
  have rd1328 := rd1295pre.pushConst
    (⟨0x2308ed18a14e800c39b86eb6ea43270105955ca385b603b64eca89f98ae8fbda⟩ : UInt256)
    (width := 32) (op := .PUSH32) (by decide) (by native_decide) (by evm_ov)
  have rd1330pre := evm_run rd1328 with [
    raw swap2 (by native_decide) (by evm_ov),
    raw swap1 (by native_decide) (by evm_ov)]
  have rd1331 := rd1330pre.log1 0 (UInt256.ofNat 3) (by native_decide) hperm
    mem_cost (by native_decide) (by simp only [List.length_cons, List.length_nil]; omega)
  have rd254 := rd1331.jump (by native_decide) (by jump_dest) (by evm_ov)
  have rd255 := rd254.jumpdest (by native_decide) (by evm_ov)
  exact RD.stop rd255 (by native_decide) (by evm_ov)

theorem gemJoinX_cage_okSplit {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hauth : relyAuthWord σ I = ⟨1⟩)
    (hreach : ∃ k C, RD gemJoinBytecode I g
      (initState σ σ₀ g A I) ⟨294⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    (I.perm = true ∧
      RDret gemJoinBytecode g (initState σ σ₀ g A I)
        (sstoreAccountMap I.codeOwner σ ⟨5⟩ ⟨0⟩)
        ByteArray.empty) ∨
      (I.perm = false ∧ RDstatic gemJoinBytecode g (initState σ σ₀ g A I)) := by
  obtain ⟨_, _, rd1191⟩ := gemJoinCageX_enter (g := g) hreach
  obtain ⟨_, _, rd1284⟩ := gemJoinCageX_authorized (I := I) hauth rd1191
  exact gemJoinCageX_storeAuthorizedSplit rd1284

theorem gemJoinX_cage_ok {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hperm : I.perm = true) (hauth : relyAuthWord σ I = ⟨1⟩)
    (hreach : ∃ k C, RD gemJoinBytecode I g
      (initState σ σ₀ g A I) ⟨294⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDret gemJoinBytecode g (initState σ σ₀ g A I)
      (sstoreAccountMap I.codeOwner σ ⟨5⟩ ⟨0⟩)
      ByteArray.empty :=
  permSplit_true hperm (gemJoinX_cage_okSplit hauth hreach)

theorem gemJoinX_cage_unauthorized {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hauth : relyAuthWord σ I ≠ ⟨1⟩)
    (hreach : ∃ k C, RD gemJoinBytecode I g
      (initState σ σ₀ g A I) ⟨294⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev gemJoinBytecode g (initState σ σ₀ g A I) := by
  obtain ⟨_, _, rd1191⟩ := gemJoinCageX_enter (g := g) hreach
  exact gemJoinCageX_unauthorized (I := I) hauth rd1191

theorem gemJoinCageBodyCoreOk
    {σ σ₀ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = gemJoinBytecode) (hperm : I.perm = true) (hwv : I.weiValue = ⟨0⟩)
    (hauth : relyAuthWord σ I = ⟨1⟩)
    (hdispatch : dispatchMsg contract I.calldata = some cageTransition)
    (hdecode :
      config.externalABI.decodeCalldata? (cageTransition.params.map Param.name)
        (transitionSignature cageTransition).paramTypes I.calldata = some ∅)
    (hreach : ∃ k C, RD gemJoinBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨294⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor config contract σ σ₀ g A I := by
  obtain ⟨acc, hacc⟩ := Option.ne_none_iff_exists'.1 hexists
  have hex := codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hself := setStorage_initState_self (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hauthS := (solcSlotWord_of_get? hacc (relyAuthStorageSlot I)).symm.trans hauth
  have hbody := gemJoinCageBodyReturns hex acc.storage I (by simp only [initState]; exact hwv)
    (by simp [initState]) hauthS (by simp only [initState]; exact hperm)
  rw [hself] at hbody
  exact (gemJoinX_cage_ok (g := Sat256.ofUInt256 g) hperm hauth hreach)
    |>.reEquivExecutionGen hcode hdispatch hdecode hbody
      (by rw [sstoreAccountMap_of_get? hacc, setStorage_initState_accountMap hacc]; rfl)
      (by
        simpa [cageTransition] using
          (returnEquiv.fallthrough (o := ByteArray.empty) (r := none) (t := [])
            (dvs := []) rfl (by native_decide) (by native_decide)))

theorem gemJoinCageBodyCoreStatic
    {σ σ₀ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = gemJoinBytecode) (hperm : I.perm = false) (hwv : I.weiValue = ⟨0⟩)
    (hauth : relyAuthWord σ I = ⟨1⟩)
    (hdispatch : dispatchMsg contract I.calldata = some cageTransition)
    (hdecode :
      config.externalABI.decodeCalldata? (cageTransition.params.map Param.name)
        (transitionSignature cageTransition).paramTypes I.calldata = some ∅)
    (hreach : ∃ k C, RD gemJoinBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨294⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor config contract σ σ₀ g A I := by
  obtain ⟨acc, hacc⟩ := Option.ne_none_iff_exists'.1 hexists
  have hex := codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hself := setStorage_initState_self (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hauthS := (solcSlotWord_of_get? hacc (relyAuthStorageSlot I)).symm.trans hauth
  have hbody := gemJoinCageBodyStatic hex acc.storage I (by simp only [initState]; exact hwv)
    (by simp [initState]) hauthS (by simp only [initState]; exact hperm)
  rw [hself] at hbody
  exact (permSplit_false hperm (gemJoinX_cage_okSplit
      (g := Sat256.ofUInt256 g) hauth hreach))
    |>.reEquivStaticHalt hcode hdispatch hdecode hbody

theorem gemJoinCageBodyCoreUnauthorized
    {σ σ₀ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = gemJoinBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hauth : relyAuthWord σ I ≠ ⟨1⟩)
    (hdispatch : dispatchMsg contract I.calldata = some cageTransition)
    (hdecode :
      config.externalABI.decodeCalldata? (cageTransition.params.map Param.name)
        (transitionSignature cageTransition).paramTypes I.calldata = some ∅)
    (hreach : ∃ k C, RD gemJoinBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨294⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor config contract σ σ₀ g A I := by
  obtain ⟨acc, hacc⟩ := Option.ne_none_iff_exists'.1 hexists
  have hex := codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hself := setStorage_initState_self (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hauthS : SlotMap.load acc.storage (relyAuthStorageSlot I) ≠ ⟨1⟩ := by
    rw [← solcSlotWord_of_get? hacc]; exact hauth
  have hbody := gemJoinCageBodyReverts hex acc.storage I (by simp only [initState]; exact hwv)
    (by simp [initState]) hauthS
  rw [hself] at hbody
  exact (gemJoinX_cage_unauthorized (g := Sat256.ofUInt256 g) hauth hreach)
    |>.reEquivExecutionRevert hcode hdispatch hdecode hbody

theorem gemJoinCageBodyCore {σ σ₀ A I} {g : UInt256}
    (hcode : I.code = gemJoinBytecode)
    (hsize : I.calldata.size < UInt256.size)
    (hperm : I.perm = true)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I (gemJoinSelBytes 0))
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor config contract σ σ₀ g A I := by
  have hsz4 : 4 ≤ I.calldata.size :=
    calldata_size_ge_of_selIs I (gemJoinSelBytes 0) rfl hsel
  have hdispatch : dispatchMsg contract I.calldata = some cageTransition :=
    gemJoinDispatchCage hsel
  have hdecode :
      config.externalABI.decodeCalldata? (cageTransition.params.map Param.name)
        (transitionSignature cageTransition).paramTypes I.calldata = some ∅ :=
    gemJoinDecode_cage hsz4
  have hreach := gemJoinReachCageBody
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := Sat256.ofUInt256 g)
    hcode hwv hsz4 hsize hsel
  by_cases hauth : relyAuthWord σ I = ⟨1⟩
  · exact gemJoinCageBodyCoreOk (hexists := hexists) hcode hperm hwv hauth hdispatch hdecode hreach
  · exact gemJoinCageBodyCoreUnauthorized (hexists := hexists) hcode hwv hauth hdispatch hdecode hreach

theorem gemJoinCageBodyCoreAnyPerm {σ σ₀ A I} {g : UInt256}
    (hcode : I.code = gemJoinBytecode)
    (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I (gemJoinSelBytes 0))
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor config contract σ σ₀ g A I := by
  by_cases hperm : I.perm = true
  · exact gemJoinCageBodyCore (hexists := hexists) hcode hsize hperm hwv hsel
  have hstatic : I.perm = false := by simpa using hperm
  have hsz4 : 4 ≤ I.calldata.size :=
    calldata_size_ge_of_selIs I (gemJoinSelBytes 0) rfl hsel
  have hdispatch : dispatchMsg contract I.calldata = some cageTransition :=
    gemJoinDispatchCage hsel
  have hdecode :
      config.externalABI.decodeCalldata? (cageTransition.params.map Param.name)
        (transitionSignature cageTransition).paramTypes I.calldata = some ∅ :=
    gemJoinDecode_cage hsz4
  have hreach := gemJoinReachCageBody
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := Sat256.ofUInt256 g)
    hcode hwv hsz4 hsize hsel
  by_cases hauth : relyAuthWord σ I = ⟨1⟩
  · exact gemJoinCageBodyCoreStatic (hexists := hexists) hcode hstatic hwv hauth hdispatch hdecode hreach
  · exact gemJoinCageBodyCoreUnauthorized (hexists := hexists) hcode hwv hauth hdispatch hdecode hreach

end Benchmarks.Dss.GemJoin
