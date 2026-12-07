import Reasoning.WordArithmetic
import Benchmarks.Dss.Jug.ConstructorBase

/-!
# MakerDAO/Sky DSS Jug constructor Stele source semantics
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace Benchmarks.Dss.Jug

set_option maxRecDepth 2000000

abbrev jugCtorLocals (vat : AccountAddress) : Store :=
  (∅ : Store).insert "vat_" (.address vat)

/-! The constructor body runs on the threaded state `setStorage evm₀ s`. -/

/-- The storage map after `wards[msg.sender] = 1`. -/
def jugCtorWardsSlots (s : SlotMap) (I : ExecutionEnv) : SlotMap :=
  SlotMap.store s (wardsSlot (.address I.source)) ⟨1⟩

/-- The storage map after `wards[msg.sender] = 1; vat = vat_`. -/
def jugCtorSlots (s : SlotMap) (I : ExecutionEnv) (vat : AccountAddress) : SlotMap :=
  SlotMap.store (jugCtorWardsSlots s I) ⟨2⟩
    (setAddressOffset0Word (SlotMap.load (jugCtorWardsSlots s I) ⟨2⟩) (EVM.word vat.val))

theorem evalExpr_jugCtorLocalVat {evm : EVM.State} (vat : AccountAddress) :
    evalExpr? config { contract := contract, locals := jugCtorLocals vat } evm (.var "vat_") =
      .ok (.address vat) := by
  simp [evalExpr?, jugCtorLocals, EvalResult.ofOption]

section Stele

variable {evm₀ : EVM.State}

theorem assign_jugCtorWardsCaller (hex : CodeOwnerExists evm₀) (s : SlotMap) {locals : Store}
    (hbase : locals.get? "wards" = none) :
    assignStorageRef? config { contract := contract, locals := locals }
      (Stele.EVM.setStorage evm₀ s) .storage (wardsRef sender) (.int 1) =
        .ok ({ contract := contract, locals := locals },
          Stele.EVM.setStorage evm₀ (jugCtorWardsSlots s evm₀.executionEnv)) := by
  have her :
      evalStorageRef config { contract := contract, locals := locals }
        (Stele.EVM.setStorage evm₀ s) (wardsRef sender) =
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

theorem assign_jugCtorVatStorage (hex : CodeOwnerExists evm₀) (s : SlotMap) (locals : Store)
    (vat : AccountAddress) (hbase : locals.get? "vat" = none) :
    assignStorageRef? config { contract := contract, locals := locals }
      (Stele.EVM.setStorage evm₀ s) .storage vatRef (.address vat) =
        .ok ({ contract := contract, locals := locals },
          Stele.EVM.setStorage evm₀ (SlotMap.store s ⟨2⟩
            (setAddressOffset0Word (SlotMap.load s ⟨2⟩) (EVM.word vat.val)))) := by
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

theorem jugCtorBodySuccess (hex : CodeOwnerExists evm₀) (s : SlotMap)
    {I : ExecutionEnv} (henv : evm₀.executionEnv = I) (vat : AccountAddress)
    (hwv : I.weiValue = ⟨0⟩)
    (hperm : I.perm = true) :
    ExecBlock config { contract := contract, locals := jugCtorLocals vat }
      (Stele.EVM.setStorage evm₀ s) constructorDecl.body
      (.ok { contract := contract, locals := jugCtorLocals vat }
        (Stele.EVM.setStorage evm₀ (jugCtorSlots s I vat))) := by
  have hassignWards := assign_jugCtorWardsCaller hex s (locals := jugCtorLocals vat)
    (by simp [jugCtorLocals])
  rw [henv] at hassignWards
  have hassignVat := assign_jugCtorVatStorage hex (jugCtorWardsSlots s I) (jugCtorLocals vat) vat
    (by simp [jugCtorLocals])
  simp only [constructorDecl, nonpayable, List.cons_append, List.nil_append]
  refine ExecBlock.consNormal (ExecStmt.requireTrue ?_) ?_
  · exact evalCallvalueEq_true (by simpa [henv] using hwv)
  refine ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (by simpa [henv] using hperm))
      (by simp [evalExpr?, pure]) hassignWards) ?_
  exact ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (by simpa [henv] using hperm))
      (evalExpr_jugCtorLocalVat vat) hassignVat) ExecBlock.nil

end Stele

theorem jugCtorCallerWardsSlot_eq (I : ExecutionEnv) :
    wardsSlot (.address I.source) = jugCtorCallerWardsSlot I := by
  unfold wardsSlot mapSlot jugCtorCallerWardsSlot solcMappingSlot solcSourceWord
  rw [keyValueToWord_address]

theorem jugSteleCtorExecSuccess
    {σ : AccountMap} {σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv}
    {g : UInt256} {acc : Account} (hacc : σ.get? I.codeOwner = some acc) (vat : AccountAddress)
    (hwv : I.weiValue = ⟨0⟩)
    (hperm : I.perm = true) :
    steleCtorExec config contract [.address vat] σ σ₀ g A I
      (.returned { contract := contract, locals := jugCtorLocals vat }
        (Stele.EVM.setStorage (initState σ σ₀ (Sat256.ofUInt256 g) A I)
          (jugCtorSlots acc.storage I vat))
        none) := by
  have hbody := jugCtorBodySuccess
    (codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc)
    acc.storage (I := I) rfl vat hwv hperm
  rw [setStorage_initState_self hacc] at hbody
  refine steleCtorExec.intro
    (evmState := initState σ σ₀
      (Sat256.ofUInt256 g) A I)
    (argsStore := jugCtorLocals vat)
    ?_ ?_ ?_ ?_
  · rfl
  · simp [contract, constructorDecl]
  · simp [jugCtorLocals, contract, constructorDecl]
  · simpa [ExecTransitionBody, contract, constructorDecl] using
      ExecFuncBody.execBlockOK hbody

theorem jugSteleCtorExecReverts_nonpayable
    {σ : AccountMap} {σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv}
    {g : UInt256} (vat : AccountAddress)
    (hwv : I.weiValue ≠ ⟨0⟩) :
    steleCtorExec config contract [.address vat] σ σ₀ g A I .reverted := by
  refine steleCtorExec.intro
    (evmState := initState σ σ₀
      (Sat256.ofUInt256 g) A I)
    (argsStore := jugCtorLocals vat)
    ?_ ?_ ?_ ?_
  · rfl
  · simp [contract, constructorDecl]
  · simp [jugCtorLocals, contract, constructorDecl]
  · simpa [ExecTransitionBody, contract, constructorDecl, nonpayable] using
      bodyReverts_nonPayable (cfg := config) (contract := contract)
        (evm := initState σ σ₀
          (Sat256.ofUInt256 g) A I)
        (locals := jugCtorLocals vat) hwv

end Benchmarks.Dss.Jug
