import Reasoning.WordArithmetic
import Benchmarks.Dss.Cat.ConstructorBase

/-!
# MakerDAO/Sky DSS Cat constructor Stele source semantics

The Cat constructor stores three slots in order: `wards[sender] = 1`, `vat = vat_` (slot 3, address
pack), `live = 1` (scalar slot 2).
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace Benchmarks.Dss.Cat

set_option maxRecDepth 2000000

abbrev catCtorLocals (vat : AccountAddress) : Store :=
  (∅ : Store).insert "vat_" (.address vat)

abbrev catCtorAfterWardsState (evm : EVM.State) : EVM.State :=
  Stele.EVM.storageStore evm evm.executionEnv.codeOwner
    (wardsSlot (.address evm.executionEnv.source)) ⟨1⟩

abbrev catCtorAfterVatState (evm : EVM.State) (vat : AccountAddress) : EVM.State :=
  Stele.EVM.storageStore evm evm.executionEnv.codeOwner ⟨3⟩
    (setAddressOffset0Word (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨3⟩)
      (EVM.word vat.val))

abbrev catCtorAfterLiveState (evm : EVM.State) : EVM.State :=
  Stele.EVM.storageStore evm evm.executionEnv.codeOwner ⟨2⟩ ⟨1⟩

/-- Full three-store constructor post-state applied to `evm`. -/
abbrev catCtorPostState (evm : EVM.State) (vat : AccountAddress) : EVM.State :=
  catCtorAfterLiveState (catCtorAfterVatState (catCtorAfterWardsState evm) vat)


theorem evalExpr_catCtorLocalVat {evm : EVM.State} (vat : AccountAddress) :
    evalExpr? config { contract := contract, locals := catCtorLocals vat } evm (.var "vat_") =
      .ok (.address vat) := by
  simp [evalExpr?, catCtorLocals, EvalResult.ofOption]

theorem assign_catCtorWardsCaller (evm : EVM.State) {locals : Store}
    (hbase : locals.get? "wards" = none) :
    let evm' := catCtorAfterWardsState evm
    assignStorageRef? config { contract := contract, locals := locals } evm
      .storage (wardsRef sender) (.int 1) =
        .ok ({ contract := contract, locals := locals }, evm') := by
  intro evm'
  have her :
      evalStorageRef config { contract := contract, locals := locals } evm
        (wardsRef sender) =
          .ok { base := "wards", steps := [.mindex (.address evm.executionEnv.source)] } := by
    simp [wardsRef, sender, evalStorageRef, evalStorageRefSteps, evalStorageRefStep,
      evalExpr?, envValue, valueToKey?, EvalResult.ofOption, EvalResult.bind, pure, bind]
  have hstore :
      (storageLocStore (Stele.EVM.storage evm) (wordLoc (wardsSlot (.address evm.executionEnv.source))) (.int 1)).map (Stele.EVM.setStorage evm) =
        some evm' := by
    simpa [evm', catCtorAfterWardsState] using
      storageLocStore_uint256_own evm (wardsSlot (.address evm.executionEnv.source)) ⟨1⟩
  exact assignStorageRef_storage_scalar (hbackend := rfl)
    (ty := .elem (.int uint256Int)) (loc := wordLoc (wardsSlot (.address evm.executionEnv.source))) (hleaf := by first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (hbase := by simpa [wardsRef] using hbase)
    (her := her)
    (hty := by simp [storageTypeAt?, storageTypeStep?, contract, storageDecls, uint256St])
    (hloc := by
      simp [config, storageLayout, solidityStorageBackend, storageLayoutRaw])
    (hstore := hstore)

private theorem assign_catCtorAddressStorage (evm : EVM.State) (locals : Store)
    (ref : StorageRef) (er : EvaledStorageRef) (slot : UInt256) (addrValue : AccountAddress)
    (hbase : locals.get? ref.base = none)
    (her : evalStorageRef config { contract := contract, locals := locals } evm ref = .ok er)
    (hty : storageTypeAt? contract.storage er = some (.elem .address))
    (hloc : config.storageBackend.locate? er = some (.leaf (addrLoc slot))) :
    let evm' := Stele.EVM.storageStore evm evm.executionEnv.codeOwner slot
      (setAddressOffset0Word (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner slot)
        (EVM.word addrValue.val))
    assignStorageRef? config { contract := contract, locals := locals } evm
      .storage ref (.address addrValue) =
        .ok ({ contract := contract, locals := locals }, evm') := by
  intro evm'
  have hvalue :
      (.address addrValue : Value) =
        .address (AccountAddress.ofNat (EVM.word addrValue.val).toNat) := by
    rw [accountAddress_of_word_val]
  rw [hvalue]
  have hstore :
      (storageLocStore (Stele.EVM.storage evm) (addrLoc slot)
          (.address (AccountAddress.ofNat (EVM.word addrValue.val).toNat))).map (Stele.EVM.setStorage evm) =
        some evm' := by
    simpa [addrLoc, evm'] using
      storageLocStore_address_offset0_own evm slot (EVM.word addrValue.val)
        (word_val_addr_canonical addrValue)
  exact assignStorageRef_storage_scalar_value (hbackend := rfl)
    (ty := .elem .address) (loc := addrLoc slot) (hleaf := by exact Or.inl ⟨_, rfl⟩)
    (hbase := hbase)
    (her := her)
    (hty := hty)
    (hloc := hloc)

    (hstore := hstore)

theorem assign_catCtorVatStorage (evm : EVM.State) (locals : Store)
    (vat : AccountAddress) (hbase : locals.get? "vat" = none) :
    let evm' := catCtorAfterVatState evm vat
    assignStorageRef? config { contract := contract, locals := locals } evm
      .storage vatRef (.address vat) =
        .ok ({ contract := contract, locals := locals }, evm') := by
  exact assign_catCtorAddressStorage evm locals vatRef { base := "vat", steps := [] } ⟨3⟩ vat
    (by simpa [vatRef] using hbase)
    (by simp [vatRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
    (by simp [storageTypeAt?, contract, storageDecls, addrSt])
    (by
      simp [config, storageLayout, solidityStorageBackend, storageLayoutRaw])

theorem assign_catCtorLiveStorage (evm : EVM.State) (locals : Store)
    (hbaseAbsent : locals.get? "live" = none) :
    assignStorageRef? config { contract := contract, locals := locals } evm
      .storage liveRef (.int 1) =
        .ok ({ contract := contract, locals := locals }, catCtorAfterLiveState evm) := by
  apply assignStorageRef_storage_scalar (hbackend := rfl)
    (ty := uint256St) (loc := wordLoc ⟨2⟩) (hleaf := by first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩) (er := { base := "live", steps := [] })
    (hbase := by simpa [liveRef] using hbaseAbsent)
    (her := by simp [liveRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
    (hty := by simp [storageTypeAt?, contract, storageDecls, uint256St])
    (hloc := by
      simp [config, storageLayout, solidityStorageBackend, storageLayoutRaw])
  simpa using storageLocStore_uint256_own evm ⟨2⟩ ⟨1⟩

theorem catCtorCallerWardsSlot_eq (I : ExecutionEnv) :
    wardsSlot (.address I.source) = catCtorCallerWardsSlot I := by
  unfold wardsSlot mapSlot catCtorCallerWardsSlot solcMappingSlot solcSourceWord
  rw [keyValueToWord_address]

theorem catCtorBodySuccess
    {σ : AccountMap} {σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv}
    {g : UInt256} (vat : AccountAddress)
    (hwv : I.weiValue = ⟨0⟩)
    (hperm : I.perm = true) :
    let locals := catCtorLocals vat
    let evm0 := initState σ σ₀
      (Sat256.ofUInt256 g) A I
    ExecBlock config { contract := contract, locals := locals } evm0 constructorDecl.body
      (.ok { contract := contract, locals := locals } (catCtorPostState evm0 vat)) := by
  intro locals evm0
  have hassignWards :
      assignStorageRef? config { contract := contract, locals := locals } evm0
        .storage (wardsRef sender) (.int 1) =
          .ok ({ contract := contract, locals := locals }, catCtorAfterWardsState evm0) := by
    simpa using
      assign_catCtorWardsCaller evm0 (locals := locals) (by simp [locals, catCtorLocals])
  have hassignVat :
      assignStorageRef? config { contract := contract, locals := locals }
        (catCtorAfterWardsState evm0)
        .storage vatRef (.address vat) =
          .ok ({ contract := contract, locals := locals },
            catCtorAfterVatState (catCtorAfterWardsState evm0) vat) := by
    simpa using
      assign_catCtorVatStorage (catCtorAfterWardsState evm0) locals vat
        (by simp [locals, catCtorLocals])
  simp only [constructorDecl, nonpayable, List.cons_append, List.nil_append]
  refine ExecBlock.consNormal (ExecStmt.requireTrue ?_) ?_
  · exact evalCallvalueEq_true (by simp [evm0, initState]; exact hwv)
  refine ExecBlock.consNormal (ExecStmt.assign (hperm := Or.inr hperm) (by simp [evalExpr?, pure]) hassignWards) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (by simpa [catCtorAfterWardsState, evm0, initState] using hperm)) ?_ hassignVat) ?_
  · simpa [locals] using evalExpr_catCtorLocalVat (evm := catCtorAfterWardsState evm0) vat
  exact ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (by simpa [catCtorAfterWardsState, catCtorAfterVatState, evm0, initState] using hperm)) (by simp [evalExpr?, pure])
      (assign_catCtorLiveStorage _ locals (by simp [locals, catCtorLocals])))
    ExecBlock.nil

theorem catSteleCtorExecSuccess
    {σ : AccountMap} {σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv}
    {g : UInt256} (vat : AccountAddress)
    (hwv : I.weiValue = ⟨0⟩)
    (hperm : I.perm = true) :
    steleCtorExec config contract [.address vat] σ σ₀ g A I
      (.returned { contract := contract, locals := catCtorLocals vat }
        (catCtorPostState
          (initState σ σ₀ (Sat256.ofUInt256 g) A I)
          vat)
        none) := by
  refine steleCtorExec.intro
    (evmState := initState σ σ₀
      (Sat256.ofUInt256 g) A I)
    (argsStore := catCtorLocals vat)
    ?_ rfl ?_ ?_
  · rfl
  · rfl
  · simpa [ExecTransitionBody, contract, constructorDecl] using
      ExecFuncBody.execBlockOK
        (catCtorBodySuccess (hperm := hperm)
          (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g) vat hwv)

theorem catSteleCtorExecReverts_nonpayable
    {σ : AccountMap} {σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv}
    {g : UInt256} (vat : AccountAddress)
    (hwv : I.weiValue ≠ ⟨0⟩) :
    steleCtorExec config contract [.address vat] σ σ₀ g A I .reverted := by
  refine steleCtorExec.intro
    (evmState := initState σ σ₀
      (Sat256.ofUInt256 g) A I)
    (argsStore := catCtorLocals vat)
    ?_ rfl ?_ ?_
  · rfl
  · rfl
  · simpa [ExecTransitionBody, contract, constructorDecl, nonpayable] using
      bodyReverts_nonPayable (cfg := config) (contract := contract)
        (evm := initState σ σ₀
          (Sat256.ofUInt256 g) A I)
        (locals := catCtorLocals vat) hwv

end Benchmarks.Dss.Cat
