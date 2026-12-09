import Benchmarks.Dss.End.Common
import Reasoning.Constructor
import Stele.Refine

/-!
# MakerDAO/Sky DSS End constructor correctness
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace Benchmarks.Dss.End

set_option maxRecDepth 2000000

/-! ## Size, deployment, and runtime-window facts -/

theorem endCreationBytecode_size :
    endCreationBytecode.size = 10359 := by
  native_decide

theorem endBytecode_size :
    endBytecode.size = 10265 := by
  native_decide

theorem endCreationBytecode_runtime_window :
    endCreationBytecode.extract 94 (94 + 10265) = endBytecode := by
  native_decide

theorem end_selfDeployment_eq :
    config.selfDeployment = genSolidityConstructorDeployment contract.ctor.params := rfl

theorem end_ctor_params_nil : contract.ctor.params = [] := rfl

/-! ## Constructor memory and storage slots -/

abbrev endCtorCallerWardsSlot (I : ExecutionEnv) : UInt256 :=
  solcMappingSlot ⟨0⟩ (solcSourceWord I)

def endCtorWardsHashMem (I : ExecutionEnv) : ByteArray :=
  twoWordHashMem (solcSourceWord I) ⟨0⟩ solcFreePtrMem

def endCtorReturnMem (I : ExecutionEnv) : ByteArray :=
  endCreationBytecode.write 94 (endCtorWardsHashMem I) 0 10265

theorem endCtorCallerWardsSlot_eq (I : ExecutionEnv) :
    wardsSlot (.address I.source) = endCtorCallerWardsSlot I := by
  unfold wardsSlot mapSlot endCtorCallerWardsSlot solcMappingSlot solcSourceWord
  rw [keyValueToWord_address]

theorem endCtorWardsHashMem_size (I : ExecutionEnv) :
    (endCtorWardsHashMem I).size = 96 := by
  exact twoWordHashMem_size_96 (solcSourceWord I) ⟨0⟩ solcFreePtrMem_size

theorem endCtorWardsHashMem_read64 (I : ExecutionEnv) :
    (endCtorWardsHashMem I).readWithPadding 64 32 =
      UInt256.toByteArray ⟨128⟩ := by
  exact twoWordHashMem_read64 (solcSourceWord I) ⟨0⟩ solcFreePtrMem_size
    solcFreePtrMem_read64

theorem endCtorWardsHashSlot (I : ExecutionEnv) :
    UInt256.ofNat (fromByteArrayBigEndian
        (KEC ((endCtorWardsHashMem I).readWithPadding 0 64))) =
      endCtorCallerWardsSlot I := by
  simpa [endCtorWardsHashMem, endCtorCallerWardsSlot] using
    twoWordHashMem_solcMappingSlot (⟨0⟩ : UInt256) (solcSourceWord I)
      solcFreePtrMem_size

theorem endCtorReturnMem_read (I : ExecutionEnv) :
    (endCtorReturnMem I).readWithPadding 0 10265 = endBytecode := by
  unfold endCtorReturnMem
  rw [write0_read_back_from_gen endCreationBytecode (endCtorWardsHashMem I) 94 10265
    (by decide) (by rw [endCreationBytecode_size]) (by decide)]
  exact endCreationBytecode_runtime_window

/-! ## Stele constructor source semantics -/

/-- The storage map after `wards[msg.sender] = 1`. -/
def endCtorWardsSlots (s : SlotMap) (I : ExecutionEnv) : SlotMap :=
  s.store (wardsSlot (.address I.source)) ⟨1⟩

/-- The storage map after `wards[msg.sender] = 1; live = 1`. -/
def endCtorSlots (s : SlotMap) (I : ExecutionEnv) : SlotMap :=
  (endCtorWardsSlots s I).store ⟨8⟩ ⟨1⟩

section Stele

variable {evm₀ : EVM.State}

theorem assign_endCtorWardsCaller (hex : CodeOwnerExists evm₀) (s : SlotMap) {locals : Store}
    (hbase : locals.get? "wards" = none) :
    assignStorageRef? config { contract := contract, locals := locals }
      (evm₀.setStorage s) .storage (wardsRef sender) (.int 1) =
        .ok ({ contract := contract, locals := locals },
          evm₀.setStorage (endCtorWardsSlots s evm₀.executionEnv)) := by
  have her :
      evalStorageRef config { contract := contract, locals := locals }
        (evm₀.setStorage s) (wardsRef sender) =
          .ok { base := "wards", steps := [.mindex (.address evm₀.executionEnv.source)] } := by
    simp [wardsRef, sender, evalStorageRef, evalStorageRefSteps, evalStorageRefStep,
      evalExpr?, envValue, valueToKey?, EvalResult.ofOption, EvalResult.bind, pure, bind]
  exact assignStorageRef_storage_scalar (hbackend := rfl)
    (ty := .elem (.int uint256Int)) (loc := wordLoc (wardsSlot (.address evm₀.executionEnv.source)))
    (hleaf := Or.inl ⟨_, rfl⟩)
    (hbase := by simpa [wardsRef] using hbase)
    (her := her)
    (hty := by simp [storageTypeAt?, storageTypeStep?, contract, storageDecls, uint256St])
    (hloc := by
      simp [config, storageLayout, solidityStorageBackend, storageLayoutRaw])
    (hstore := storageLocStore_threaded hex
      (storageLocStore_uint256 s (wardsSlot (.address evm₀.executionEnv.source)) ⟨1⟩))

theorem assign_endCtorLive (hex : CodeOwnerExists evm₀) (s : SlotMap) {locals : Store}
    (hbase : locals.get? "live" = none) :
    assignStorageRef? config { contract := contract, locals := locals }
      (evm₀.setStorage s) .storage liveRef (.int 1) =
        .ok ({ contract := contract, locals := locals },
          evm₀.setStorage (s.store ⟨8⟩ ⟨1⟩)) := by
  have her :
      evalStorageRef config { contract := contract, locals := locals }
        (evm₀.setStorage s) liveRef =
          .ok { base := "live", steps := [] } := by
    simp [liveRef, evalStorageRef, evalStorageRefSteps, pure, bind, EvalResult.bind]
  exact assignStorageRef_storage_scalar (hbackend := rfl)
    (ty := .elem (.int uint256Int))
    (loc := wordLoc ⟨8⟩) (hleaf := Or.inl ⟨_, rfl⟩)
    (hbase := by simpa [liveRef] using hbase)
    (her := her)
    (hty := by simp [storageTypeAt?, contract, storageDecls, uint256St])
    (hloc := by
      simp [config, storageLayout, solidityStorageBackend, storageLayoutRaw])
    (hstore := storageLocStore_threaded hex (storageLocStore_uint256 s ⟨8⟩ ⟨1⟩))

theorem endCtorBodySuccess (hex : CodeOwnerExists evm₀) (s : SlotMap)
    {I : ExecutionEnv} (henv : evm₀.executionEnv = I)
    (hwv : I.weiValue = ⟨0⟩)
    (hperm : I.perm = true) :
    ExecBlock config { contract := contract, locals := ∅ }
      (evm₀.setStorage s) constructorDecl.body
      (.ok { contract := contract, locals := ∅ }
        (evm₀.setStorage (endCtorSlots s I))) := by
  have hassignWards := assign_endCtorWardsCaller hex s (locals := ∅) (by simp)
  rw [henv] at hassignWards
  have hassignLive := assign_endCtorLive hex (endCtorWardsSlots s I) (locals := ∅) (by simp)
  simp only [constructorDecl, nonpayable, List.cons_append, List.nil_append]
  refine ExecBlock.consNormal (ExecStmt.requireTrue ?_) ?_
  · exact evalCallvalueEq_true (by simpa [henv] using hwv)
  refine ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (by simpa [henv] using hperm))
      (by simp [evalExpr?, pure]) hassignWards) ?_
  exact ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (by simpa [henv] using hperm))
      (by simp [evalExpr?, pure]) hassignLive) ExecBlock.nil

end Stele

theorem endSteleCtorExecSuccess
    {σ : AccountMap} {σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv}
    {g : UInt256} {acc : Account} (hacc : σ.get? I.codeOwner = some acc)
    (hwv : I.weiValue = ⟨0⟩)
    (hperm : I.perm = true) :
    steleCtorExec config contract []
      σ σ₀ g A I
      (.returned { contract := contract, locals := ∅ }
        ((initState σ σ₀ (Sat256.ofUInt256 g) A I).setStorage
          (endCtorSlots acc.storage I))
        none) := by
  have hbody := endCtorBodySuccess
    (codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc)
    acc.storage (I := I) rfl hwv hperm
  rw [setStorage_initState_self hacc] at hbody
  refine steleCtorExec.intro
    (evmState := initState σ σ₀
      (Sat256.ofUInt256 g) A I)
    (argsStore := (∅ : Store))
    ?_ rfl ?_ ?_
  · rfl
  · rfl
  · simpa [ExecTransitionBody, contract, constructorDecl] using
      ExecFuncBody.execBlockOK hbody

theorem endSteleCtorExecReverts_nonpayable
    {σ : AccountMap} {σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv}
    {g : UInt256}
    (hwv : I.weiValue ≠ ⟨0⟩) :
    steleCtorExec config contract []
      σ σ₀ g A I .reverted := by
  refine steleCtorExec.intro
    (evmState := initState σ σ₀
      (Sat256.ofUInt256 g) A I)
    (argsStore := (∅ : Store))
    ?_ rfl ?_ ?_
  · rfl
  · rfl
  · simpa [ExecTransitionBody, contract, constructorDecl, nonpayable] using
      bodyReverts_nonPayable (cfg := config) (contract := contract)
        (evm := initState σ σ₀
          (Sat256.ofUInt256 g) A I)
        (locals := (∅ : Store)) hwv

/-! ## EVM initcode trace -/

set_option maxHeartbeats 2000000 in
theorem endCtorInitcodeRevert {σ σ₀ A I} {g : Sat256}
    (hcode : I.code = endCreationBytecode)
    (hwv : I.weiValue ≠ ⟨0⟩) :
    RDrev endCreationBytecode g
      (initState σ σ₀ g A I) := by
  have rd0 :
      RD endCreationBytecode I g
        (initState σ σ₀ g A I) ⟨0⟩ []
        ByteArray.empty (UInt256.ofNat 0) ByteArray.empty σ 0 0 :=
    RD.initState hcode
  have rd12 := evm_run rd0 with [
    push1 ⟨128⟩, push1 ⟨64⟩,
    raw mstore 9 solcFreePtrMem (UInt256.ofNat 3)
      (by native_decide) mem_cost
      (by rw [show (⟨64⟩ : UInt256).toNat = 64 from by decide]; rfl)
      (by decide) (by evm_ov),
    callvalue, dup1, iszero, push2 ⟨16⟩,
    jumpiNT (isZero_eq_zero_of_ne hwv)]
  exact evm_run rd12 with [
    push1 ⟨0⟩, dup1,
    raw rev 0 (by native_decide) mem_cost (by evm_ov)]

set_option maxHeartbeats 5000000 in
theorem endCtorInitcodeSuccess {σ σ₀ A I} {g : Sat256}
    (hcode : I.code = endCreationBytecode)
    (hperm : I.perm = true)
    (hwv : I.weiValue = ⟨0⟩) :
    RDret endCreationBytecode g
      (initState σ σ₀ g A I)
      (sstoreAccountMap I.codeOwner
          (sstoreAccountMap I.codeOwner σ (endCtorCallerWardsSlot I) ⟨1⟩) ⟨8⟩ ⟨1⟩)
      endBytecode := by
  have rd0 :
      RD endCreationBytecode I g
        (initState σ σ₀ g A I) ⟨0⟩ []
        ByteArray.empty (UInt256.ofNat 0) ByteArray.empty σ 0 0 :=
    RD.initState hcode
  have rd16 := evm_run rd0 with [
    push1 ⟨128⟩, push1 ⟨64⟩,
    raw mstore 9 solcFreePtrMem (UInt256.ofNat 3)
      (by native_decide) mem_cost
      (by rw [show (⟨64⟩ : UInt256).toNat = 64 from by decide]; rfl)
      (by decide) (by evm_ov),
    callvalue, dup1, iszero, push2 ⟨16⟩,
    jumpiT (by rw [hwv]; decide) (by native_decide)]
  have rd23pre := evm_run rd16 with [
    jumpdest, pop, caller, push1 ⟨0⟩, dup2, dup2]
  have rd24 := rd23pre.mstore 0
    (wordAt0Mem (solcSourceWord I) solcFreePtrMem)
    (UInt256.ofNat 3) (by native_decide) mem_cost (by rfl) (by native_decide)
    (by evm_ov)
  have rd28pre := evm_run rd24 with [
    raw push1 ⟨32⟩ (by native_decide) (by evm_ov),
    raw dup2 (by native_decide) (by evm_ov),
    raw swap1 (by native_decide) (by evm_ov)]
  have rd29 := rd28pre.mstore 0 (endCtorWardsHashMem I)
    (UInt256.ofNat 3) (by native_decide) mem_cost (by rfl) (by native_decide)
    (by evm_ov)
  have rd33pre := evm_run rd29 with [
    raw push1 ⟨64⟩ (by native_decide) (by evm_ov),
    raw dup1 (by native_decide) (by evm_ov),
    raw dup3 (by native_decide) (by evm_ov)]
  have rd34 := rd33pre.keccak256 0 (endCtorCallerWardsSlot I)
    (UInt256.ofNat 3) (by native_decide) mem_cost (endCtorWardsHashSlot I)
    (by native_decide) (by evm_ov)
  have rd38pre := evm_run rd34 with [
    raw push1 ⟨1⟩ (by native_decide) (by evm_ov),
    raw swap1 (by native_decide) (by evm_ov),
    raw dup2 (by native_decide) (by evm_ov),
    raw swap1 (by native_decide) (by evm_ov)]
  obtain ⟨_, _, rd39raw⟩ := rd38pre.sstore hperm (by native_decide)
    (by simp only [List.length_cons, List.length_nil]; omega)
  have rd39 := by
    simpa using rd39raw
  have rd41pre := evm_run rd39 with [
    raw push1 ⟨8⟩ (by native_decide) (by evm_ov)]
  obtain ⟨_, _, rd42raw⟩ := rd41pre.sstore hperm (by native_decide)
    (by simp only [List.length_cons, List.length_nil]; omega)
  have rd42 := by
    simpa using rd42raw
  have rd43 := rd42.mload 0 ⟨128⟩ (UInt256.ofNat 3) (by native_decide) mem_cost
    (mloadFreePtrValue (by rw [endCtorWardsHashMem_size I]; decide)
      (endCtorWardsHashMem_read64 I))
    (by native_decide) (by evm_ov)
  have rd76 := rd43.pushConst
    (⟨0xdd0e34038ac38b2a1ce960229778ac48a8719bc900b6c4f8d0475c6e8b385a60⟩ : UInt256)
    (width := 32) (op := .PUSH32) (by decide) (by native_decide) (by evm_ov)
  have rd78pre := evm_run rd76 with [
    raw swap2 (by native_decide) (by evm_ov),
    raw swap1 (by native_decide) (by evm_ov)]
  have rd79 := RD.log2
    (a := ⟨128⟩) (b := ⟨0⟩)
    (c := ⟨0xdd0e34038ac38b2a1ce960229778ac48a8719bc900b6c4f8d0475c6e8b385a60⟩)
    (d := solcSourceWord I) (t := [])
    0
    (UInt256.ofNat
      (MachineState.M (UInt256.ofNat 3).toNat (⟨128⟩ : UInt256).toNat
        (⟨0⟩ : UInt256).toNat))
    rd78pre (by native_decide) hperm mem_cost (by native_decide)
    (by simp only [List.length_nil]; omega)
  have hcopy :
      endCreationBytecode.write 94 (endCtorWardsHashMem I) 0 10265 =
        endCtorReturnMem I := by
    rfl
  have rd90pre := evm_run rd79 with [
    raw push2 ⟨10265⟩ (by native_decide) (by evm_ov),
    raw dup1 (by native_decide) (by evm_ov),
    raw push2 ⟨94⟩ (by native_decide) (by evm_ov),
    raw push1 ⟨0⟩ (by native_decide) (by evm_ov),
    raw codecopy
      (Cₘ (UInt256.ofNat (MachineState.M (UInt256.ofNat (MachineState.M
          (UInt256.ofNat 3).toNat (⟨128⟩ : UInt256).toNat (⟨0⟩ : UInt256).toNat)).toNat
          0 10265)) - Cₘ (UInt256.ofNat (MachineState.M
            (UInt256.ofNat 3).toNat (⟨128⟩ : UInt256).toNat (⟨0⟩ : UInt256).toNat)))
      (endCtorReturnMem I) (UInt256.ofNat 321)
      (by native_decide) mem_cost hcopy (by native_decide) (by evm_ov),
    raw push1 ⟨0⟩ (by native_decide) (by evm_ov)]
  exact rd90pre.ret 0 endBytecode
    (by native_decide) mem_cost (endCtorReturnMem_read I) (by evm_ov)

/-! ## Constructor equivalence -/

set_option maxHeartbeats 1200000 in
theorem endConstructorCorrect :
    typedConstructorRefinement config endCreationBytecode contract (fun _ => endBytecode) := by
  intro σ σ₀ g A I
      args deployedInitcode hdeploy hcode _hcalldata hperm hexists
  obtain ⟨acc, hown⟩ := Option.ne_none_iff_exists'.1 hexists
  have hdeployed := emptyCtorDeployment_eq_initcode end_selfDeployment_eq
    end_ctor_params_nil hdeploy
  rw [hdeployed] at hcode
  obtain rfl : args = [] := by
    have hlen := emptyCtorDeployment_args_length end_selfDeployment_eq
      end_ctor_params_nil hdeploy
    rw [end_ctor_params_nil] at hlen
    exact List.eq_nil_of_length_eq_zero hlen
  by_cases hwv : I.weiValue = ⟨0⟩
  · have hrd := endCtorInitcodeSuccess
      (σ := σ)
      (σ₀ := σ₀) (A := A) (I := I) (g := Sat256.ofUInt256 g) hcode hperm hwv
    rcases hrd with hOOG | ⟨s, hX, hacc⟩
    · exact typedConstructorRefinementFor.outOfGas
        (Xi_error_of_X (g := g) (by
          rw [← hcode] at hOOG
          simpa [Sat256.ofUInt256] using hOOG))
    · have hsuccess := Xi_success_of_X (g := g) (by
        rw [← hcode] at hX
        simpa [Sat256.ofUInt256] using hX)
      rw [hacc] at hsuccess
      have hslot : wardsSlot (.address I.source) = endCtorCallerWardsSlot I :=
        endCtorCallerWardsSlot_eq I
      have hMap :
          ((initState σ σ₀ (Sat256.ofUInt256 g) A I).setStorage
            (endCtorSlots acc.storage I)).accountMap =
            sstoreAccountMap I.codeOwner
              (sstoreAccountMap I.codeOwner σ (endCtorCallerWardsSlot I) ⟨1⟩) ⟨8⟩ ⟨1⟩ := by
        rw [setStorage_initState_accountMap hown, sstoreAccountMap_of_get? hown,
          sstoreAccountMap_insert_storage, ← hslot]
        rfl
      refine typedConstructorRefinementFor.execution hsuccess
        (endSteleCtorExecSuccess (hperm := hperm) (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
          (g := g) hown hwv)
        ?_
      exact ctorResultEquiv.success rfl rfl hMap.symm rfl
  · have hrd := endCtorInitcodeRevert
      (σ := σ)
      (σ₀ := σ₀) (A := A) (I := I) (g := Sat256.ofUInt256 g) hcode hwv
    rcases hrd.xiResult hcode with hOOG | ⟨g', o, hrev⟩
    · exact typedConstructorRefinementFor.outOfGas (by simpa [Sat256.ofUInt256] using hOOG)
    · refine typedConstructorRefinementFor.execution (by simpa [Sat256.ofUInt256] using hrev)
        (endSteleCtorExecReverts_nonpayable
          (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
          (g := g) hwv) ?_
      exact ctorResultEquiv.revert rfl rfl

end Benchmarks.Dss.End
