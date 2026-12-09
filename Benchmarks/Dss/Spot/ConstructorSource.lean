import Reasoning.WordArithmetic
import Benchmarks.Dss.Spot.ConstructorBase

/-!
# MakerDAO/Sky DSS Spotter constructor Stele source semantics
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace Benchmarks.Dss.Spot

set_option maxRecDepth 2000000

abbrev spotCtorLocals (vat : AccountAddress) : Store :=
  (∅ : Store).insert "vat_" (.address vat)

/-! The constructor body runs on the threaded state `setStorage evm₀ s`. -/

/-- The storage map after `wards[msg.sender] = 1`. -/
def spotCtorWardsSlots (s : SlotMap) (I : ExecutionEnv) : SlotMap :=
  s.store (wardsSlot (.address I.source)) ⟨1⟩

/-- The storage map after `wards[msg.sender] = 1; vat = vat_`. -/
def spotCtorVatSlots (s : SlotMap) (I : ExecutionEnv) (vat : AccountAddress) : SlotMap :=
  (spotCtorWardsSlots s I).store ⟨2⟩
    (setAddressOffset0Word ((spotCtorWardsSlots s I).load ⟨2⟩) (EVM.word vat.val))

/-- The storage map after `wards[msg.sender] = 1; vat = vat_; par = ONE`. -/
def spotCtorParSlots (s : SlotMap) (I : ExecutionEnv) (vat : AccountAddress) : SlotMap :=
  (spotCtorVatSlots s I vat).store ⟨3⟩ spotCtorOneWord

/-- The storage map after all four constructor stores. -/
def spotCtorSlots (s : SlotMap) (I : ExecutionEnv) (vat : AccountAddress) : SlotMap :=
  (spotCtorParSlots s I vat).store ⟨4⟩ ⟨1⟩

theorem evalExpr_spotCtorLocalVat {evm : EVM.State} (vat : AccountAddress) :
    evalExpr? config { contract := contract, locals := spotCtorLocals vat } evm (.var "vat_") =
      .ok (.address vat) := by
  simp [evalExpr?, spotCtorLocals, EvalResult.ofOption]

section Stele

variable {evm₀ : EVM.State}

theorem assign_spotCtorWardsCaller (hex : CodeOwnerExists evm₀) (s : SlotMap) {locals : Store}
    (hbase : locals.get? "wards" = none) :
    assignStorageRef? config { contract := contract, locals := locals }
      (evm₀.setStorage s) .storage (wardsRef sender) (.int 1) =
        .ok ({ contract := contract, locals := locals },
          evm₀.setStorage (spotCtorWardsSlots s evm₀.executionEnv)) := by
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

theorem assign_spotCtorVatStorage (hex : CodeOwnerExists evm₀) (s : SlotMap) (locals : Store)
    (vat : AccountAddress) (hbase : locals.get? "vat" = none) :
    assignStorageRef? config { contract := contract, locals := locals }
      (evm₀.setStorage s) .storage vatRef (.address vat) =
        .ok ({ contract := contract, locals := locals },
          evm₀.setStorage (s.store ⟨2⟩
            (setAddressOffset0Word (s.load ⟨2⟩) (EVM.word vat.val)))) := by
  have hvalue :
      (.address vat : Value) = .address (AccountAddress.ofNat (EVM.word vat.val).toNat) := by
    rw [accountAddress_of_word_val]
  rw [hvalue]
  exact assignStorageRef_storage_scalar_value (hbackend := rfl)
    (ty := .elem .address) (er := { base := "vat", steps := [] }) (loc := addrLoc ⟨2⟩)
    (hleaf := Or.inl ⟨_, rfl⟩)
    (hbase := by simpa [vatRef] using hbase)
    (her := by simp [vatRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
    (hty := by simp [storageTypeAt?, contract, storageDecls, addrSt])
    (hloc := by simp [config, storageLayout, solidityStorageBackend, storageLayoutRaw])
    (hstore := storageLocStore_threaded hex
      (storageLocStore_address_offset0 s ⟨2⟩ (EVM.word vat.val) (word_val_addr_canonical vat)))

theorem assign_spotCtorParStorage (hex : CodeOwnerExists evm₀) (s : SlotMap) (locals : Store)
    (hbase : locals.get? "par" = none) :
    assignStorageRef? config { contract := contract, locals := locals }
      (evm₀.setStorage s) .storage parRef (.int one) =
        .ok ({ contract := contract, locals := locals },
          evm₀.setStorage (s.store ⟨3⟩ spotCtorOneWord)) := by
  apply assignStorageRef_storage_scalar (hbackend := rfl)
    (ty := uint256St) (loc := wordLoc ⟨3⟩) (hleaf := Or.inl ⟨_, rfl⟩)
    (er := { base := "par", steps := [] })
    (hbase := by simpa [parRef] using hbase)
    (her := by simp [parRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
    (hty := by simp [storageTypeAt?, contract, storageDecls, uint256St])
    (hloc := by rfl)
  rw [← spotCtorOneWord_toInt]
  exact storageLocStore_threaded hex (storageLocStore_uint256 s ⟨3⟩ spotCtorOneWord)

theorem assign_spotCtorLiveStorage (hex : CodeOwnerExists evm₀) (s : SlotMap) (locals : Store)
    (hbase : locals.get? "live" = none) :
    assignStorageRef? config { contract := contract, locals := locals }
      (evm₀.setStorage s) .storage liveRef (.int 1) =
        .ok ({ contract := contract, locals := locals },
          evm₀.setStorage (s.store ⟨4⟩ ⟨1⟩)) := by
  apply assignStorageRef_storage_scalar (hbackend := rfl)
    (ty := uint256St) (loc := wordLoc ⟨4⟩) (hleaf := Or.inl ⟨_, rfl⟩)
    (er := { base := "live", steps := [] })
    (hbase := by simpa [liveRef] using hbase)
    (her := by simp [liveRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
    (hty := by simp [storageTypeAt?, contract, storageDecls, uint256St])
    (hloc := by rfl)
  exact storageLocStore_threaded hex (storageLocStore_uint256 s ⟨4⟩ ⟨1⟩)

theorem spotCtorBodySuccess (hex : CodeOwnerExists evm₀) (s : SlotMap)
    {I : ExecutionEnv} (henv : evm₀.executionEnv = I) (vat : AccountAddress)
    (hwv : I.weiValue = ⟨0⟩)
    (hperm : I.perm = true) :
    ExecBlock config { contract := contract, locals := spotCtorLocals vat }
      (evm₀.setStorage s) constructorDecl.body
      (.ok { contract := contract, locals := spotCtorLocals vat }
        (evm₀.setStorage (spotCtorSlots s I vat))) := by
  have hassignWards := assign_spotCtorWardsCaller hex s (locals := spotCtorLocals vat)
    (by simp [spotCtorLocals])
  rw [henv] at hassignWards
  have hassignVat := assign_spotCtorVatStorage hex (spotCtorWardsSlots s I) (spotCtorLocals vat) vat
    (by simp [spotCtorLocals])
  have hassignPar := assign_spotCtorParStorage hex (spotCtorVatSlots s I vat) (spotCtorLocals vat)
    (by simp [spotCtorLocals])
  have hassignLive := assign_spotCtorLiveStorage hex (spotCtorParSlots s I vat) (spotCtorLocals vat)
    (by simp [spotCtorLocals])
  simp only [constructorDecl, nonpayable, List.cons_append, List.nil_append]
  refine ExecBlock.consNormal (ExecStmt.requireTrue ?_) ?_
  · exact evalCallvalueEq_true (by simpa [henv] using hwv)
  refine ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (by simpa [henv] using hperm))
      (by simp [evalExpr?, pure]) hassignWards) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (by simpa [henv] using hperm))
      (evalExpr_spotCtorLocalVat vat) hassignVat) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (by simpa [henv] using hperm))
      (by rw [evalExpr?]; rfl) hassignPar) ?_
  exact ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (by simpa [henv] using hperm))
      (by rw [evalExpr?]; rfl) hassignLive) ExecBlock.nil

end Stele

theorem spotCtorCallerWardsSlot_eq (I : ExecutionEnv) :
    wardsSlot (.address I.source) = spotCtorCallerWardsSlot I := by
  unfold wardsSlot mapSlot spotCtorCallerWardsSlot solcMappingSlot solcSourceWord
  rw [keyValueToWord_address]

theorem spotSteleCtorExecSuccess
    {σ : AccountMap} {σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv}
    {g : UInt256} {acc : Account} (hacc : σ.get? I.codeOwner = some acc) (vat : AccountAddress)
    (hwv : I.weiValue = ⟨0⟩)
    (hperm : I.perm = true) :
    steleCtorExec config contract [.address vat] σ σ₀ g A I
      (.returned { contract := contract, locals := spotCtorLocals vat }
        ((initState σ σ₀ (Sat256.ofUInt256 g) A I).setStorage
          (spotCtorSlots acc.storage I vat))
        none) := by
  have hbody := spotCtorBodySuccess
    (codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc)
    acc.storage (I := I) rfl vat hwv hperm
  rw [setStorage_initState_self hacc] at hbody
  refine steleCtorExec.intro
    (evmState := initState σ σ₀
      (Sat256.ofUInt256 g) A I)
    (argsStore := spotCtorLocals vat)
    ?_ rfl ?_ ?_
  · rfl
  · rfl
  · simpa [ExecTransitionBody, contract, constructorDecl] using
      ExecFuncBody.execBlockOK hbody

theorem spotSteleCtorExecReverts_nonpayable
    {σ : AccountMap} {σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv}
    {g : UInt256} (vat : AccountAddress)
    (hwv : I.weiValue ≠ ⟨0⟩) :
    steleCtorExec config contract [.address vat] σ σ₀ g A I .reverted := by
  refine steleCtorExec.intro
    (evmState := initState σ σ₀
      (Sat256.ofUInt256 g) A I)
    (argsStore := spotCtorLocals vat)
    ?_ rfl ?_ ?_
  · rfl
  · rfl
  · simpa [ExecTransitionBody, contract, constructorDecl, nonpayable] using
      bodyReverts_nonPayable (cfg := config) (contract := contract)
        (evm := initState σ σ₀
          (Sat256.ofUInt256 g) A I)
        (locals := spotCtorLocals vat) hwv

end Benchmarks.Dss.Spot
