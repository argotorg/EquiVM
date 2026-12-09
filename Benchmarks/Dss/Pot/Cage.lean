import Benchmarks.Dss.Pot.Rely
import Benchmarks.Dss.Pot.Arith

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace Benchmarks.Dss.Pot

/-! ## `cage()` — auth writer, `live = 0; dsr = ONE` (scalars slot 8, slot 3). Group @114 arm 1.

No parameters (empty decode), and two scalar stores (not a mapping store). Reuses the shared
`wards[caller] == 1` auth reasoning from `Rely.lean`. -/

/-- The storage map after `live = 0; dsr = ONE`. -/
def cageSlots (s : SlotMap) : SlotMap :=
  (s.store ⟨8⟩ ⟨0⟩).store ⟨3⟩ potRay

theorem potDecode_cage {I : ExecutionEnv} (hsz : 4 ≤ I.calldata.size) :
    config.externalABI.decodeCalldata? (cageTransition.params.map Param.name)
      (transitionSignature cageTransition).paramTypes I.calldata = some ∅ := by
  show config.externalABI.decodeCalldata? [] [] I.calldata = some ∅
  exact decodeCalldata_empty_ok hsz

/-! ### Stele-side source execution on the threaded state -/

section Stele

variable {evm₀ : EVM.State}

theorem evalStorageRef_cage_live (evm : EVM.State) :
    evalStorageRef config { contract := contract, locals := (∅ : Store) } evm liveRef
      = .ok ({ base := "live", steps := [] } : EvaledStorageRef) := by
  simp [evalStorageRef, evalStorageRefSteps, liveRef, EvalResult.bind, pure, bind]

theorem evalStorageRef_cage_dsr (evm : EVM.State) :
    evalStorageRef config { contract := contract, locals := (∅ : Store) } evm dsrRef
      = .ok ({ base := "dsr", steps := [] } : EvaledStorageRef) := by
  simp [evalStorageRef, evalStorageRefSteps, dsrRef, EvalResult.bind, pure, bind]

theorem cageLiveAssign (hex : CodeOwnerExists evm₀) (s : SlotMap) :
    assignStorageRef? config { contract := contract, locals := (∅ : Store) }
      (evm₀.setStorage s) .storage liveRef (.int 0) =
        .ok ({ contract := contract, locals := (∅ : Store) },
          evm₀.setStorage (s.store ⟨8⟩ ⟨0⟩)) := by
  apply assignStorageRef_storage_scalar (hbackend := rfl)
      (ty := uint256St)
      (loc := wordLoc ⟨8⟩) (hleaf := Or.inl ⟨_, rfl⟩)
      (hbase := by simp)
      (her := evalStorageRef_cage_live _)
      (hty := by simp [storageTypeAt?, contract, storageDecls, uint256St])
      (hloc := by rfl)
  exact storageLocStore_threaded hex (storageLocStore_uint256 s ⟨8⟩ ⟨0⟩)

theorem cageDsrAssign (hex : CodeOwnerExists evm₀) (s : SlotMap) :
    assignStorageRef? config { contract := contract, locals := (∅ : Store) }
      (evm₀.setStorage s) .storage dsrRef (.int one) =
        .ok ({ contract := contract, locals := (∅ : Store) },
          evm₀.setStorage (s.store ⟨3⟩ potRay)) := by
  apply assignStorageRef_storage_scalar (hbackend := rfl)
      (ty := uint256St)
      (loc := wordLoc ⟨3⟩) (hleaf := Or.inl ⟨_, rfl⟩)
      (hbase := by simp)
      (her := evalStorageRef_cage_dsr _)
      (hty := by simp [storageTypeAt?, contract, storageDecls, uint256St])
      (hloc := by rfl)
  rw [one_eq_potRay_toNat]
  exact storageLocStore_threaded hex (storageLocStore_uint256 s ⟨3⟩ potRay)

theorem potCageBodyReturns (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (hsrc : evm₀.executionEnv.source = I.source)
    (hauth : s.load (relyAuthStorageSlot I) = ⟨1⟩)
    (hperm : evm₀.executionEnv.perm = true) :
    ExecTransitionBody config contract (evm₀.setStorage s) ∅ cageTransition.body
      (.returned { contract := contract, locals := (∅ : Store) }
        (evm₀.setStorage (cageSlots s)) none) := by
  refine ExecFuncBody.execBlockOK ?_
  show ExecBlock config { contract := contract, locals := (∅ : Store) }
    (evm₀.setStorage s)
    [ .require (.binary .eq (.env .callvalue) (.intLit 0)),
      .require (.binary .eq (.storage (wardsRef sender)) (.intLit 1)),
      .assign .storage liveRef (.intLit 0),
      .assign .storage dsrRef (.intLit one) ]
    (.ok { contract := contract, locals := (∅ : Store) }
      (evm₀.setStorage (cageSlots s)))
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true (by simpa using hwv))) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue
      (evalExpr_auth_true_of_wards_none hex s I (∅ : Store) (by simp) hsrc hauth)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (by simpa using hperm)) (by simp [evalExpr?, pure])
      (cageLiveAssign hex s)) ?_
  exact ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (by simpa using hperm)) (by simp [evalExpr?, pure])
      (cageDsrAssign hex _)) ExecBlock.nil

theorem potCageBodyStatic (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (hsrc : evm₀.executionEnv.source = I.source)
    (hauth : s.load (relyAuthStorageSlot I) = ⟨1⟩)
    (hperm : evm₀.executionEnv.perm = false) :
    ExecTransitionBody config contract (evm₀.setStorage s) ∅ cageTransition.body
      .staticViolation := by
  refine ExecFuncBody.execBlockStatic ?_
  show ExecBlock config { contract := contract, locals := (∅ : Store) }
    (evm₀.setStorage s)
    [ .require (.binary .eq (.env .callvalue) (.intLit 0)),
      .require (.binary .eq (.storage (wardsRef sender)) (.intLit 1)),
      .assign .storage liveRef (.intLit 0),
      .assign .storage dsrRef (.intLit one) ]
    .staticViolation
  exact nonpayableRequireAssignStorageBlockStatic (by simpa using hwv)
    (evalExpr_auth_true_of_wards_none hex s I (∅ : Store) (by simp) hsrc hauth)
    (by simp [evalExpr?, pure])
    (cageLiveAssign hex s) (by simpa using hperm)

theorem potCageBodyReverts (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (hsrc : evm₀.executionEnv.source = I.source)
    (hauth : s.load (relyAuthStorageSlot I) ≠ ⟨1⟩) :
    ExecTransitionBody config contract (evm₀.setStorage s) ∅ cageTransition.body
      .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  simpa [cageTransition, nonpayable, auth] using
    nonpayableSecondRequireReverts
      (cfg := config)
      (stele := { contract := contract, locals := (∅ : Store) })
      (evm := evm₀.setStorage s)
      (guard := .binary .eq (.storage (wardsRef sender)) (.intLit 1))
      (rest := [.assign .storage liveRef (.intLit 0), .assign .storage dsrRef (.intLit one)])
      (by simpa using hwv)
      (evalExpr_auth_false_of_wards_none hex s I (∅ : Store) (by simp) hsrc hauth)

end Stele

/-! ### EVM-side trace -/

theorem potReachCageBody {σ σ₀ A I} {g : Sat256}
    (hcode : I.code = potBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I (potSelBytes 1)) :
    ∃ k C, RD potBytecode I g (initState σ σ₀ g A I)
        ⟨500⟩ [potSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
        σ k C := by
  have hword : potSelWord I = ⟨0x69245009⟩ :=
    potSelWord_eq_of_beq I hsz 0x69 0x24 0x50 0x09 ⟨0x69245009⟩
      (by native_decide) (by simpa [potSelBytes] using hsel)
  have hroot : UInt256.gt (armSelNat potBytecode potRootSplitPc) (potSelWord I) = ⟨0⟩ := by
    rw [hword]; native_decide
  have h43 : UInt256.gt (armSelNat potBytecode potSplit43Pc) (potSelWord I) ≠ ⟨0⟩ := by
    rw [hword]; native_decide
  have heq0 : ∀ j, j < 1 →
      UInt256.eq (armSelNat potBytecode (nthArmPc potBytecode potG114FirstArmPc j))
        (potSelWord I) = ⟨0⟩ := by
    intro j hj; interval_cases j; rw [hword]; native_decide
  have htake :
      UInt256.eq (armSelNat potBytecode (nthArmPc potBytecode potG114FirstArmPc 1))
        (potSelWord I) ≠ ⟨0⟩ := by rw [hword]; native_decide
  exact potReachG114Body 1 (by omega) ⟨500⟩ hcode hwv hsz hsize hroot h43 heq0 htake
    (by jump_dest) (by native_decide)

/-- Entry `@500`: no decode — push return addr `301`, push logic `1490`, jump. -/
theorem potCageX_entered {σ I} {g : Sat256} {s0 : State} {sel : UInt256}
    (hreach : ∃ k C, RD potBytecode I g s0 ⟨500⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k' C', RD potBytecode I g s0 ⟨1490⟩ [⟨301⟩, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k' C' := by
  obtain ⟨k, C, h⟩ := hreach
  have rd501 := h.jumpdest (by native_decide) (by evm_ov)
  have rd504 := rd501.push2 ⟨301⟩ (by native_decide) (by evm_ov)
  have rd507 := rd504.push2 ⟨1490⟩ (by native_decide) (by evm_ov)
  exact ⟨_, _, rd507.jump (by native_decide) (by jump_dest) (by evm_ov)⟩

set_option maxHeartbeats 1000000 in
theorem potCageX_authorized {σ I} {g : Sat256} {s0 : State} {k C : ℕ}
    {sel : UInt256} (hauth : relyAuthWord σ I = ⟨1⟩)
    (h : RD potBytecode I g s0 ⟨1490⟩
      [⟨301⟩, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k' C', RD potBytecode I g s0 ⟨1579⟩
      [⟨301⟩, sel]
      (relyAuthHashMem I) (UInt256.ofNat 3) ByteArray.empty σ k' C' := by
  have hauthSlot :
      UInt256.ofNat (fromByteArrayBigEndian
          (KEC ((relyAuthHashMem I).readWithPadding 0 64))) =
        mapSlot (relySourceWord I) ⟨0⟩ := by
    simpa [relyAuthHashMem, mapSlot, solcMappingSlot] using
      twoWordHashMem_solcMappingSlot (⟨0⟩ : UInt256) (relySourceWord I)
        solcFreePtrMem_size
  have rd1496pre := evm_run h with [
    raw jumpdest (by native_decide) (by evm_ov),
    raw caller (by native_decide) (by evm_ov),
    raw push1 ⟨0⟩ (by native_decide) (by evm_ov),
    raw swap1 (by native_decide) (by evm_ov),
    raw dup2 (by native_decide) (by evm_ov)]
  have rd1497 := rd1496pre.mstore 0 (wordAt0Mem (relySourceWord I) solcFreePtrMem)
    (UInt256.ofNat 3) (by native_decide) mem_cost (by rfl) (by native_decide) (by evm_ov)
  have rd1501pre := evm_run rd1497 with [
    raw push1 ⟨32⟩ (by native_decide) (by evm_ov),
    raw dup2 (by native_decide) (by evm_ov),
    raw swap1 (by native_decide) (by evm_ov)]
  have rd1502 := rd1501pre.mstore 0 (relyAuthHashMem I)
    (UInt256.ofNat 3) (by native_decide) mem_cost (by rfl) (by native_decide) (by evm_ov)
  have rd1505pre := evm_run rd1502 with [
    raw push1 ⟨64⟩ (by native_decide) (by evm_ov),
    raw swap1 (by native_decide) (by evm_ov)]
  have rd1506 := rd1505pre.keccak256 0 (mapSlot (relySourceWord I) ⟨0⟩)
    (UInt256.ofNat 3) (by native_decide) mem_cost hauthSlot (by native_decide)
    (by evm_ov)
  obtain ⟨k1507, C1507, rd1507raw⟩ := rd1506.sload (by native_decide) (by evm_ov)
  have rd1507 : RD potBytecode I g s0 ⟨1507⟩
      (relyAuthWord σ I :: ⟨301⟩ :: [sel])
      (relyAuthHashMem I) (UInt256.ofNat 3) ByteArray.empty σ k1507 C1507 := by
    simpa [relyAuthWord, solcSlotWordAt, relyAuthStorageSlot_eq_mapSlot_source I] using rd1507raw
  have rd1510pre := evm_run rd1507 with [
    raw push1 ⟨1⟩ (by native_decide) (by evm_ov),
    raw eq (by native_decide) (by evm_ov)]
  rw [hauth, u256_eq_refl] at rd1510pre
  have rd1513 := rd1510pre.pushConst (⟨1579⟩ : UInt256)
    (width := 2) (op := .PUSH2) (by decide) (by native_decide) (by evm_ov)
  exact ⟨_, _, rd1513.jumpiT (by native_decide) one_ne_zero_uint
    (by jump_dest) (by evm_ov)⟩

set_option maxHeartbeats 1000000 in
theorem potCageX_unauthorized {σ I} {g : Sat256} {s0 : State} {k C : ℕ}
    {sel : UInt256} (hauth : relyAuthWord σ I ≠ ⟨1⟩)
    (h : RD potBytecode I g s0 ⟨1490⟩
      [⟨301⟩, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev potBytecode g s0 := by
  have hauthSlot :
      UInt256.ofNat (fromByteArrayBigEndian
          (KEC ((relyAuthHashMem I).readWithPadding 0 64))) =
        mapSlot (relySourceWord I) ⟨0⟩ := by
    simpa [relyAuthHashMem, mapSlot, solcMappingSlot] using
      twoWordHashMem_solcMappingSlot (⟨0⟩ : UInt256) (relySourceWord I)
        solcFreePtrMem_size
  have rd1496pre := evm_run h with [
    raw jumpdest (by native_decide) (by evm_ov),
    raw caller (by native_decide) (by evm_ov),
    raw push1 ⟨0⟩ (by native_decide) (by evm_ov),
    raw swap1 (by native_decide) (by evm_ov),
    raw dup2 (by native_decide) (by evm_ov)]
  have rd1497 := rd1496pre.mstore 0 (wordAt0Mem (relySourceWord I) solcFreePtrMem)
    (UInt256.ofNat 3) (by native_decide) mem_cost (by rfl) (by native_decide) (by evm_ov)
  have rd1501pre := evm_run rd1497 with [
    raw push1 ⟨32⟩ (by native_decide) (by evm_ov),
    raw dup2 (by native_decide) (by evm_ov),
    raw swap1 (by native_decide) (by evm_ov)]
  have rd1502 := rd1501pre.mstore 0 (relyAuthHashMem I)
    (UInt256.ofNat 3) (by native_decide) mem_cost (by rfl) (by native_decide) (by evm_ov)
  have rd1505pre := evm_run rd1502 with [
    raw push1 ⟨64⟩ (by native_decide) (by evm_ov),
    raw swap1 (by native_decide) (by evm_ov)]
  have rd1506 := rd1505pre.keccak256 0 (mapSlot (relySourceWord I) ⟨0⟩)
    (UInt256.ofNat 3) (by native_decide) mem_cost hauthSlot (by native_decide)
    (by evm_ov)
  obtain ⟨k1507, C1507, rd1507raw⟩ := rd1506.sload (by native_decide) (by evm_ov)
  have rd1507 : RD potBytecode I g s0 ⟨1507⟩
      (relyAuthWord σ I :: ⟨301⟩ :: [sel])
      (relyAuthHashMem I) (UInt256.ofNat 3) ByteArray.empty σ k1507 C1507 := by
    simpa [relyAuthWord, solcSlotWordAt, relyAuthStorageSlot_eq_mapSlot_source I] using rd1507raw
  have rd1510pre := evm_run rd1507 with [
    raw push1 ⟨1⟩ (by native_decide) (by evm_ov),
    raw eq (by native_decide) (by evm_ov)]
  have heq : UInt256.eq (⟨1⟩ : UInt256) (relyAuthWord σ I) = ⟨0⟩ := by
    exact u256_eq_of_ne (by intro hbad; exact hauth hbad.symm)
  rw [heq] at rd1510pre
  have rd1513 := rd1510pre.pushConst (⟨1579⟩ : UInt256)
    (width := 2) (op := .PUSH2) (by decide) (by native_decide) (by evm_ov)
  have rd1514 := rd1513.jumpiNT (by native_decide) rfl (by evm_ov)
  exact RD.solcErrorStringRevertTail
    (pc := ⟨1514⟩)
    (len := ⟨18⟩)
    (rawWord := ⟨0x141bdd0bdb9bdd0b585d5d1a1bdc9a5e9959⟩)
    (shift := ⟨114⟩)
    (word := ⟨0x506f742f6e6f742d617574686f72697a65640000000000000000000000000000⟩)
    (op := .PUSH18)
    (width := 18)
    rd1514
    (by
      unfold solcErrorStringRevertTailWf
      repeat' first | apply And.intro | native_decide)
    (by decide)
    relyNotAuthorizedWord
    (relyAuthHashMem_size I)
    (relyAuthHashMem_read64 I)
    (by simp only [List.length_cons, List.length_nil]; omega)

set_option maxHeartbeats 1000000 in
theorem potCageX_storeAuthorizedSplit {σ I} {g : Sat256} {s0 : State} {k C : ℕ}
    {sel : UInt256}
    (h : RD potBytecode I g s0 ⟨1579⟩
      [⟨301⟩, sel]
      (relyAuthHashMem I) (UInt256.ofNat 3) ByteArray.empty σ k C) :
    (I.perm = true ∧
    RDret potBytecode g s0
      (sstoreAccountMap I.codeOwner
        (sstoreAccountMap I.codeOwner σ ⟨8⟩ ⟨0⟩) ⟨3⟩ potRay)
      ByteArray.empty) ∨
      (I.perm = false ∧ RDstatic potBytecode g s0) := by
  have rd1580 := h.jumpdest (by native_decide) (by evm_ov)
  have rd1582 := rd1580.push1 ⟨0⟩ (by native_decide) (by evm_ov)
  have rd1584 := rd1582.push1 ⟨8⟩ (by native_decide) (by evm_ov)
  by_cases hperm : I.perm = true
  swap
  · exact Or.inr ⟨by simpa using hperm,
      rd1584.sstoreStatic (by simpa using hperm) (by native_decide)
        (by simp only [List.length_cons, List.length_nil]; omega)⟩
  refine Or.inl ⟨hperm, ?_⟩
  obtain ⟨_, _, rd1585⟩ := rd1584.sstore hperm (by native_decide)
    (by simp only [List.length_cons, List.length_nil]; omega)
  have rd1598 := rd1585.pushConst potRay (width := 12) (op := .PUSH12)
    (by decide) (by native_decide) (by evm_ov)
  have rd1600 := rd1598.push1 ⟨3⟩ (by native_decide) (by evm_ov)
  obtain ⟨_, _, rd1601⟩ := rd1600.sstore hperm (by native_decide)
    (by simp only [List.length_cons, List.length_nil]; omega)
  have rd301 := rd1601.jump (by native_decide) (by jump_dest) (by evm_ov)
  have rd302 := rd301.jumpdest (by native_decide) (by evm_ov)
  exact RD.stop rd302 (by native_decide) (by evm_ov)

theorem potX_cage_split {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hauth : relyAuthWord σ I = ⟨1⟩)
    (hreach : ∃ k C, RD potBytecode I g
      (initState σ σ₀ g A I) ⟨500⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    (I.perm = true ∧
    RDret potBytecode g (initState σ σ₀ g A I)
      (sstoreAccountMap I.codeOwner
        (sstoreAccountMap I.codeOwner σ ⟨8⟩ ⟨0⟩) ⟨3⟩ potRay)
      ByteArray.empty) ∨
      (I.perm = false ∧ RDstatic potBytecode g (initState σ σ₀ g A I)) := by
  obtain ⟨_, _, rd1490⟩ := potCageX_entered hreach
  obtain ⟨_, _, rd1579⟩ := potCageX_authorized (I := I) hauth rd1490
  exact potCageX_storeAuthorizedSplit rd1579

theorem potX_cage_ok {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hperm : I.perm = true) (hauth : relyAuthWord σ I = ⟨1⟩)
    (hreach : ∃ k C, RD potBytecode I g
      (initState σ σ₀ g A I) ⟨500⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDret potBytecode g (initState σ σ₀ g A I)
      (sstoreAccountMap I.codeOwner
        (sstoreAccountMap I.codeOwner σ ⟨8⟩ ⟨0⟩) ⟨3⟩ potRay)
      ByteArray.empty :=
  permSplit_true hperm (potX_cage_split hauth hreach)

theorem potX_cage_static {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hperm : I.perm = false) (hauth : relyAuthWord σ I = ⟨1⟩)
    (hreach : ∃ k C, RD potBytecode I g
      (initState σ σ₀ g A I) ⟨500⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDstatic potBytecode g (initState σ σ₀ g A I) :=
  permSplit_false hperm (potX_cage_split hauth hreach)

theorem potX_cage_unauthorized {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hauth : relyAuthWord σ I ≠ ⟨1⟩)
    (hreach : ∃ k C, RD potBytecode I g
      (initState σ σ₀ g A I) ⟨500⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev potBytecode g (initState σ σ₀ g A I) := by
  obtain ⟨_, _, rd1490⟩ := potCageX_entered hreach
  exact potCageX_unauthorized (I := I) hauth rd1490

theorem potCageBodyCoreOk
    {σ σ₀ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = potBytecode) (_hsize : I.calldata.size < UInt256.size)
    (hperm : I.perm = true) (hwv : I.weiValue = ⟨0⟩)
    (hauth : relyAuthWord σ I = ⟨1⟩)
    (hdispatch : dispatchMsg contract I.calldata = some cageTransition)
    (hdecode :
      config.externalABI.decodeCalldata? (cageTransition.params.map Param.name)
        (transitionSignature cageTransition).paramTypes I.calldata = some ∅)
    (hreach : ∃ k C, RD potBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨500⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor config contract σ σ₀ g A I := by
  obtain ⟨acc, hacc⟩ := Option.ne_none_iff_exists'.1 hexists
  have hex := codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hself := setStorage_initState_self (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hauthS := (solcSlotWord_of_get? hacc (relyAuthStorageSlot I)).symm.trans hauth
  have hbody := potCageBodyReturns hex acc.storage I (by simp only [initState]; exact hwv)
    (by simp [initState]) hauthS (by simp only [initState]; exact hperm)
  rw [hself] at hbody
  exact (potX_cage_ok (g := Sat256.ofUInt256 g) hperm hauth hreach)
    |>.reEquivExecutionGen hcode hdispatch hdecode hbody
      (by rw [sstoreAccountMap_of_get? hacc, sstoreAccountMap_insert_storage,
            setStorage_initState_accountMap hacc]; rfl)
      (by
        simpa [cageTransition] using
          (returnEquiv.fallthrough (o := ByteArray.empty) (r := none) (t := [])
            (dvs := []) rfl (by native_decide) (by native_decide)))

theorem potCageBodyCoreStatic
    {σ σ₀ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = potBytecode)
    (hperm : I.perm = false) (hwv : I.weiValue = ⟨0⟩)
    (hauth : relyAuthWord σ I = ⟨1⟩)
    (hdispatch : dispatchMsg contract I.calldata = some cageTransition)
    (hdecode :
      config.externalABI.decodeCalldata? (cageTransition.params.map Param.name)
        (transitionSignature cageTransition).paramTypes I.calldata = some ∅)
    (hreach : ∃ k C, RD potBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨500⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor config contract σ σ₀ g A I := by
  obtain ⟨acc, hacc⟩ := Option.ne_none_iff_exists'.1 hexists
  have hex := codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hself := setStorage_initState_self (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hauthS := (solcSlotWord_of_get? hacc (relyAuthStorageSlot I)).symm.trans hauth
  have hbody := potCageBodyStatic hex acc.storage I (by simp only [initState]; exact hwv)
    (by simp [initState]) hauthS (by simp only [initState]; exact hperm)
  rw [hself] at hbody
  exact (potX_cage_static (g := Sat256.ofUInt256 g) hperm hauth hreach)
    |>.reEquivStaticHalt hcode hdispatch hdecode hbody

theorem potCageBodyCoreUnauthorized
    {σ σ₀ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = potBytecode) (_hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hauth : relyAuthWord σ I ≠ ⟨1⟩)
    (hdispatch : dispatchMsg contract I.calldata = some cageTransition)
    (hdecode :
      config.externalABI.decodeCalldata? (cageTransition.params.map Param.name)
        (transitionSignature cageTransition).paramTypes I.calldata = some ∅)
    (hreach : ∃ k C, RD potBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨500⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor config contract σ σ₀ g A I := by
  obtain ⟨acc, hacc⟩ := Option.ne_none_iff_exists'.1 hexists
  have hex := codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hself := setStorage_initState_self (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hauthS : SlotMap.load acc.storage (relyAuthStorageSlot I) ≠ ⟨1⟩ := by
    rw [← solcSlotWord_of_get? hacc]; exact hauth
  have hbody := potCageBodyReverts hex acc.storage I (by simp only [initState]; exact hwv)
    (by simp [initState]) hauthS
  rw [hself] at hbody
  exact (potX_cage_unauthorized (g := Sat256.ofUInt256 g) hauth hreach)
    |>.reEquivExecutionRevert hcode hdispatch hdecode hbody

theorem potCageBody {σ σ₀ A I} {g : UInt256}
    (hcode : I.code = potBytecode)
    (hsize : I.calldata.size < UInt256.size)
    (_hperm : I.perm = true)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I (potSelBytes 1))
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor config contract σ σ₀ g A I := by
  have hsz4 : 4 ≤ I.calldata.size :=
    calldata_size_ge_of_selIs I (potSelBytes 1) rfl hsel
  have hdispatch : dispatchMsg contract I.calldata = some cageTransition :=
    potDispatchCage hsel
  have hreach := potReachCageBody
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := Sat256.ofUInt256 g)
    hcode hwv hsz4 hsize hsel
  by_cases hauth : relyAuthWord σ I = ⟨1⟩
  · exact potCageBodyCoreOk (hexists := hexists) hcode hsize _hperm hwv hauth hdispatch
      (potDecode_cage hsz4) hreach
  · exact potCageBodyCoreUnauthorized (hexists := hexists) hcode hsize hwv hauth hdispatch
      (potDecode_cage hsz4) hreach

/-- `cage` with any call permission; a static call halts at the `live` `SSTORE`. -/
theorem potCageBodyAnyPerm {σ σ₀ A I} {g : UInt256}
    (hcode : I.code = potBytecode)
    (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I (potSelBytes 1))
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor config contract σ σ₀ g A I := by
  by_cases hperm : I.perm = true
  · exact potCageBody (hexists := hexists) hcode hsize hperm hwv hsel
  replace hperm : I.perm = false := by simpa using hperm
  have hsz4 : 4 ≤ I.calldata.size :=
    calldata_size_ge_of_selIs I (potSelBytes 1) rfl hsel
  have hdispatch : dispatchMsg contract I.calldata = some cageTransition :=
    potDispatchCage hsel
  have hreach := potReachCageBody
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := Sat256.ofUInt256 g)
    hcode hwv hsz4 hsize hsel
  by_cases hauth : relyAuthWord σ I = ⟨1⟩
  · exact potCageBodyCoreStatic (hexists := hexists) hcode hperm hwv hauth hdispatch
      (potDecode_cage hsz4) hreach
  · exact potCageBodyCoreUnauthorized (hexists := hexists) hcode hsize hwv hauth hdispatch
      (potDecode_cage hsz4) hreach

end Benchmarks.Dss.Pot
