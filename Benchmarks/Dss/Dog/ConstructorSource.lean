import Benchmarks.Dss.Dog.Common

/-!
# MakerDAO/Sky DSS Dog constructor Stele source semantics
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
open Benchmarks.Dss.Dog.Immutables

namespace Benchmarks.Dss.Dog

set_option maxRecDepth 2000000

abbrev dogCtorLocals (vat : AccountAddress) : Store :=
  (∅ : Store).insert "vat_" (.address vat)

/-- The constructor's final immutables: `vat` set to the argument. -/
abbrev dogCtorFinalImms (vat : AccountAddress) : Store :=
  (initialImmutables contract).insert "vat" (.address vat)

/-! The constructor body runs on the threaded state `setStorage evm₀ s`. -/

/-- The storage map after `live = 1`. -/
def dogCtorLiveSlots (s : SlotMap) : SlotMap :=
  s.store ⟨3⟩ ⟨1⟩

/-- The storage map after the whole constructor: `live = 1; wards[msg.sender] = 1`. -/
def dogCtorSlots (s : SlotMap) (I : ExecutionEnv) : SlotMap :=
  (dogCtorLiveSlots s).store (wardsSlot (.address I.source)) ⟨1⟩

theorem evalExpr_dogCtorLocalVat {imms : Store} {evm : EVM.State}
    (vat : AccountAddress) :
    evalExpr? config { contract := contract, locals := dogCtorLocals vat, immutables := imms } evm
      (.var "vat_") = .ok (.address vat) := by
  simp [evalExpr?, dogCtorLocals, EvalResult.ofOption]

section Stele

variable {evm₀ : EVM.State}

theorem assign_dogCtorLiveStorage {imms : Store} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    {locals : Store} (hbase : locals.get? "live" = none) :
    assignStorageRef? config { contract := contract, locals := locals, immutables := imms }
      (evm₀.setStorage s) .storage liveRef (.int 1) =
        .ok ({ contract := contract, locals := locals, immutables := imms },
          evm₀.setStorage (dogCtorLiveSlots s)) := by
  have her :
      evalStorageRef config { contract := contract, locals := locals, immutables := imms }
        (evm₀.setStorage s) liveRef = .ok { base := "live", steps := [] } := by
    simp [liveRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind]
  exact assignStorageRef_storage_scalar (hbackend := rfl)
    (ty := .elem (.int uint256Int)) (loc := wordLoc ⟨3⟩) (hleaf := Or.inl ⟨_, rfl⟩)
    (hbase := by simpa [liveRef] using hbase)
    (her := her)
    (hty := by simp [storageTypeAt?, contract, storageDecls, uint256St])
    (hloc := by
      simp [config, storageLayout, solidityStorageBackend, storageLayoutRaw])
    (hstore := storageLocStore_threaded hex (storageLocStore_uint256 s ⟨3⟩ ⟨1⟩))

theorem assign_dogCtorWardsCaller {imms : Store} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    {locals : Store} (hbase : locals.get? "wards" = none) :
    assignStorageRef? config { contract := contract, locals := locals, immutables := imms }
      (evm₀.setStorage s) .storage (wardsRef sender) (.int 1) =
        .ok ({ contract := contract, locals := locals, immutables := imms },
          evm₀.setStorage
            (s.store (wardsSlot (.address evm₀.executionEnv.source)) ⟨1⟩)) := by
  have her :
      evalStorageRef config { contract := contract, locals := locals, immutables := imms }
        (evm₀.setStorage s) (wardsRef sender) =
          .ok { base := "wards", steps := [.mindex (.address evm₀.executionEnv.source)] } := by
    simp [wardsRef, sender, evalStorageRef, evalStorageRefSteps, evalStorageRefStep,
      evalExpr?, envValue, valueToKey?, EvalResult.ofOption, EvalResult.bind, pure, bind]
  exact assignStorageRef_storage_scalar (hbackend := rfl)
    (ty := .elem (.int uint256Int))
    (loc := wordLoc (wardsSlot (.address evm₀.executionEnv.source)))
    (hleaf := Or.inl ⟨_, rfl⟩)
    (hbase := by simpa [wardsRef] using hbase)
    (her := her)
    (hty := by simp [storageTypeAt?, storageTypeStep?, contract, storageDecls, uint256St])
    (hloc := by
      simp [config, storageLayout, solidityStorageBackend, storageLayoutRaw])
    (hstore := storageLocStore_threaded hex
      (storageLocStore_uint256 s (wardsSlot (.address evm₀.executionEnv.source)) ⟨1⟩))

theorem dogCtorBodySuccess (hex : CodeOwnerExists evm₀) (s : SlotMap)
    {I : ExecutionEnv} (henv : evm₀.executionEnv = I) (vat : AccountAddress)
    (hwv : I.weiValue = ⟨0⟩)
    (hperm : I.perm = true) :
    ExecBlock config
      { contract := contract, locals := dogCtorLocals vat, immutables := initialImmutables contract }
      (evm₀.setStorage s) constructorDecl.body
      (.ok { contract := contract, locals := dogCtorLocals vat, immutables := dogCtorFinalImms vat }
        (evm₀.setStorage (dogCtorSlots s I))) := by
  have hassignLive := assign_dogCtorLiveStorage (imms := dogCtorFinalImms vat) hex s
    (locals := dogCtorLocals vat)
    (by
      change (dogCtorLocals vat).get? "live" = none
      rw [dogCtorLocals, store_get_ne _ _ (by decide)]
      simp)
  have hassignWards := assign_dogCtorWardsCaller (imms := dogCtorFinalImms vat) hex
    (dogCtorLiveSlots s) (locals := dogCtorLocals vat)
    (by
      change (dogCtorLocals vat).get? "wards" = none
      rw [dogCtorLocals, store_get_ne _ _ (by decide)]
      simp)
  rw [henv] at hassignWards
  simp only [constructorDecl, nonpayable, List.cons_append, List.nil_append]
  refine ExecBlock.consNormal (ExecStmt.requireTrue ?_) ?_
  · exact evalCallvalueEq_true (by simpa [henv] using hwv)
  refine ExecBlock.consNormal
    (ExecStmt.setImmutable (value := .address vat) (ty := .address) ?_ rfl rfl) ?_
  · exact evalExpr_dogCtorLocalVat vat
  refine ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (by simpa [henv] using hperm))
      (by simp [evalExpr?, pure]) hassignLive) ?_
  exact ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (by simpa [henv] using hperm))
      (by simp [evalExpr?, pure]) hassignWards) ExecBlock.nil

end Stele

theorem dogCtorCallerWardsSlot_eq (I : ExecutionEnv) :
    wardsSlot (.address I.source) = dogCallerWardsSlot I := by
  unfold wardsSlot mapSlot dogCallerWardsSlot solcMappingSlot solcSourceWord
  rw [keyValueToWord_address]

set_option maxHeartbeats 1000000 in
theorem dogSteleCtorExecSuccess
    {σ : AccountMap} {σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv}
    {g : UInt256} {acc : Account} (hacc : σ.get? I.codeOwner = some acc) (vat : AccountAddress)
    (hwv : I.weiValue = ⟨0⟩)
    (hperm : I.perm = true) :
    steleCtorExec config contract [.address vat] σ σ₀ g A I
      (.returned
        { contract := contract, locals := dogCtorLocals vat, immutables := dogCtorFinalImms vat }
        ((initState σ σ₀ (Sat256.ofUInt256 g) A I).setStorage
          (dogCtorSlots acc.storage I))
        none) := by
  have hbody := dogCtorBodySuccess
    (codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc)
    acc.storage (I := I) rfl vat hwv hperm
  rw [setStorage_initState_self hacc] at hbody
  refine steleCtorExec.intro
    (evmState := initState σ σ₀
      (Sat256.ofUInt256 g) A I)
    (argsStore := dogCtorLocals vat) ?_ rfl ?_ ?_
  · rfl
  · rfl
  · exact ExecFuncBody.execBlockOK hbody

theorem dogSteleCtorExecReverts_nonpayable
    {σ : AccountMap} {σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv}
    {g : UInt256} (vat : AccountAddress)
    (hwv : I.weiValue ≠ ⟨0⟩) :
    steleCtorExec config contract [.address vat] σ σ₀ g A I .reverted := by
  refine steleCtorExec.intro
    (evmState := initState σ σ₀
      (Sat256.ofUInt256 g) A I)
    (argsStore := dogCtorLocals vat) ?_ rfl ?_ ?_
  · rfl
  · rfl
  · simpa [contract, constructorDecl, nonpayable] using
      bodyReverts_nonPayable (cfg := config) (contract := contract)
        (imms := initialImmutables contract)
        (evm := initState σ σ₀
          (Sat256.ofUInt256 g) A I)
        (locals := dogCtorLocals vat) hwv

end Benchmarks.Dss.Dog
