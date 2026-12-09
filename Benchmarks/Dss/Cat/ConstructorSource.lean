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

/-! The constructor body runs on the threaded state `setStorage evm₀ s`. -/

/-- The storage map after `wards[msg.sender] = 1`. -/
def catCtorWardsSlots (s : SlotMap) (I : ExecutionEnv) : SlotMap :=
  s.store (wardsSlot (.address I.source)) ⟨1⟩

/-- The storage map after `wards[msg.sender] = 1; vat = vat_`. -/
def catCtorVatSlots (s : SlotMap) (I : ExecutionEnv) (vat : AccountAddress) : SlotMap :=
  (catCtorWardsSlots s I).store ⟨3⟩
    (setAddressOffset0Word ((catCtorWardsSlots s I).load ⟨3⟩) (EVM.word vat.val))

/-- The storage map after the whole constructor: `...; live = 1`. -/
def catCtorSlots (s : SlotMap) (I : ExecutionEnv) (vat : AccountAddress) : SlotMap :=
  (catCtorVatSlots s I vat).store ⟨2⟩ ⟨1⟩

theorem evalExpr_catCtorLocalVat {evm : EVM.State} (vat : AccountAddress) :
    evalExpr? config { contract := contract, locals := catCtorLocals vat } evm (.var "vat_") =
      .ok (.address vat) := by
  simp [evalExpr?, catCtorLocals, EvalResult.ofOption]

section Stele

variable {evm₀ : EVM.State}

theorem assign_catCtorWardsCaller (hex : CodeOwnerExists evm₀) (s : SlotMap) {locals : Store}
    (hbase : locals.get? "wards" = none) :
    assignStorageRef? config { contract := contract, locals := locals }
      (evm₀.setStorage s) .storage (wardsRef sender) (.int 1) =
        .ok ({ contract := contract, locals := locals },
          evm₀.setStorage (catCtorWardsSlots s evm₀.executionEnv)) := by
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

theorem assign_catCtorVatStorage (hex : CodeOwnerExists evm₀) (s : SlotMap) (locals : Store)
    (vat : AccountAddress) (hbase : locals.get? "vat" = none) :
    assignStorageRef? config { contract := contract, locals := locals }
      (evm₀.setStorage s) .storage vatRef (.address vat) =
        .ok ({ contract := contract, locals := locals },
          evm₀.setStorage (s.store ⟨3⟩
            (setAddressOffset0Word (s.load ⟨3⟩) (EVM.word vat.val)))) := by
  have hvalue :
      (.address vat : Value) = .address (AccountAddress.ofNat (EVM.word vat.val).toNat) := by
    rw [accountAddress_of_word_val]
  rw [hvalue]
  exact assignStorageRef_storage_scalar_value (hbackend := rfl)
    (ty := .elem .address) (er := { base := "vat", steps := [] }) (loc := addrLoc ⟨3⟩)
    (hleaf := Or.inl ⟨_, rfl⟩)
    (hbase := by simpa [vatRef] using hbase)
    (her := by simp [vatRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
    (hty := by simp [storageTypeAt?, contract, storageDecls, addrSt])
    (hloc := by simp [config, storageLayout, solidityStorageBackend, storageLayoutRaw])
    (hstore := storageLocStore_threaded hex
      (storageLocStore_address_offset0 s ⟨3⟩ (EVM.word vat.val) (word_val_addr_canonical vat)))

theorem assign_catCtorLiveStorage (hex : CodeOwnerExists evm₀) (s : SlotMap) (locals : Store)
    (hbaseAbsent : locals.get? "live" = none) :
    assignStorageRef? config { contract := contract, locals := locals }
      (evm₀.setStorage s) .storage liveRef (.int 1) =
        .ok ({ contract := contract, locals := locals },
          evm₀.setStorage (s.store ⟨2⟩ ⟨1⟩)) := by
  exact assignStorageRef_storage_scalar (hbackend := rfl)
    (ty := uint256St) (loc := wordLoc ⟨2⟩) (hleaf := Or.inl ⟨_, rfl⟩)
    (er := { base := "live", steps := [] })
    (hbase := by simpa [liveRef] using hbaseAbsent)
    (her := by simp [liveRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
    (hty := by simp [storageTypeAt?, contract, storageDecls, uint256St])
    (hloc := by
      simp [config, storageLayout, solidityStorageBackend, storageLayoutRaw])
    (hstore := storageLocStore_threaded hex (storageLocStore_uint256 s ⟨2⟩ ⟨1⟩))

theorem catCtorBodySuccess (hex : CodeOwnerExists evm₀) (s : SlotMap)
    {I : ExecutionEnv} (henv : evm₀.executionEnv = I) (vat : AccountAddress)
    (hwv : I.weiValue = ⟨0⟩)
    (hperm : I.perm = true) :
    ExecBlock config { contract := contract, locals := catCtorLocals vat }
      (evm₀.setStorage s) constructorDecl.body
      (.ok { contract := contract, locals := catCtorLocals vat }
        (evm₀.setStorage (catCtorSlots s I vat))) := by
  have hassignWards := assign_catCtorWardsCaller hex s (locals := catCtorLocals vat)
    (by simp [catCtorLocals])
  rw [henv] at hassignWards
  have hassignVat := assign_catCtorVatStorage hex (catCtorWardsSlots s I) (catCtorLocals vat) vat
    (by simp [catCtorLocals])
  have hassignLive := assign_catCtorLiveStorage hex (catCtorVatSlots s I vat) (catCtorLocals vat)
    (by simp [catCtorLocals])
  simp only [constructorDecl, nonpayable, List.cons_append, List.nil_append]
  refine ExecBlock.consNormal (ExecStmt.requireTrue ?_) ?_
  · exact evalCallvalueEq_true (by simpa [henv] using hwv)
  refine ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (by simpa [henv] using hperm))
      (by simp [evalExpr?, pure]) hassignWards) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (by simpa [henv] using hperm))
      (evalExpr_catCtorLocalVat vat) hassignVat) ?_
  exact ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (by simpa [henv] using hperm))
      (by simp [evalExpr?, pure]) hassignLive) ExecBlock.nil

end Stele

theorem catCtorCallerWardsSlot_eq (I : ExecutionEnv) :
    wardsSlot (.address I.source) = catCtorCallerWardsSlot I := by
  unfold wardsSlot mapSlot catCtorCallerWardsSlot solcMappingSlot solcSourceWord
  rw [keyValueToWord_address]

theorem catSteleCtorExecSuccess
    {σ : AccountMap} {σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv}
    {g : UInt256} {acc : Account} (hacc : σ.get? I.codeOwner = some acc) (vat : AccountAddress)
    (hwv : I.weiValue = ⟨0⟩)
    (hperm : I.perm = true) :
    steleCtorExec config contract [.address vat] σ σ₀ g A I
      (.returned { contract := contract, locals := catCtorLocals vat }
        ((initState σ σ₀ (Sat256.ofUInt256 g) A I).setStorage
          (catCtorSlots acc.storage I vat))
        none) := by
  have hbody := catCtorBodySuccess
    (codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc)
    acc.storage (I := I) rfl vat hwv hperm
  rw [setStorage_initState_self hacc] at hbody
  refine steleCtorExec.intro
    (evmState := initState σ σ₀
      (Sat256.ofUInt256 g) A I)
    (argsStore := catCtorLocals vat)
    ?_ rfl ?_ ?_
  · rfl
  · rfl
  · simpa [ExecTransitionBody, contract, constructorDecl] using
      ExecFuncBody.execBlockOK hbody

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
