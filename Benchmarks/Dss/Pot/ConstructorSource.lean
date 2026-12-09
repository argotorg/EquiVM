import Reasoning.WordArithmetic
import Benchmarks.Dss.Pot.ConstructorBase

/-!
# MakerDAO/Sky DSS Pot constructor Stele source semantics

The Pot constructor stores six slots in order: `wards[sender] = 1`, `vat = vat_` (slot 5, address
pack), `dsr = ONE`, `chi = ONE` (slots 3/4), `rho = now` (slot 7), `live = 1` (slot 8).
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace Benchmarks.Dss.Pot

set_option maxRecDepth 2000000

abbrev potCtorLocals (vat : AccountAddress) : Store :=
  (∅ : Store).insert "vat_" (.address vat)

/-! The constructor body runs on the threaded state `setStorage evm₀ s`. -/

/-- The storage map after `wards[msg.sender] = 1`. -/
def potCtorWardsSlots (s : SlotMap) (I : ExecutionEnv) : SlotMap :=
  s.store (wardsSlot (.address I.source)) ⟨1⟩

/-- The storage map after `wards[msg.sender] = 1; vat = vat_`. -/
def potCtorVatSlots (s : SlotMap) (I : ExecutionEnv) (vat : AccountAddress) : SlotMap :=
  (potCtorWardsSlots s I).store ⟨5⟩
    (setAddressOffset0Word ((potCtorWardsSlots s I).load ⟨5⟩) (EVM.word vat.val))

/-- The storage map after the first five stores (`dsr`, `chi`, `rho` added). -/
def potCtorRhoSlots (s : SlotMap) (I : ExecutionEnv) (vat : AccountAddress) : SlotMap :=
  (((potCtorVatSlots s I vat).store ⟨3⟩ potCtorOne).store ⟨4⟩ potCtorOne).store
    ⟨7⟩ (UInt256.ofNat I.header.timestamp)

/-- The storage map after all six constructor stores. -/
def potCtorSlots (s : SlotMap) (I : ExecutionEnv) (vat : AccountAddress) : SlotMap :=
  (potCtorRhoSlots s I vat).store ⟨8⟩ ⟨1⟩

theorem evalExpr_potCtorLocalVat {evm : EVM.State} (vat : AccountAddress) :
    evalExpr? config { contract := contract, locals := potCtorLocals vat } evm (.var "vat_") =
      .ok (.address vat) := by
  simp [evalExpr?, potCtorLocals, EvalResult.ofOption]

section Stele

variable {evm₀ : EVM.State}

theorem assign_potCtorWardsCaller (hex : CodeOwnerExists evm₀) (s : SlotMap) {locals : Store}
    (hbase : locals.get? "wards" = none) :
    assignStorageRef? config { contract := contract, locals := locals }
      (evm₀.setStorage s) .storage (wardsRef sender) (.int 1) =
        .ok ({ contract := contract, locals := locals },
          evm₀.setStorage (potCtorWardsSlots s evm₀.executionEnv)) := by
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

theorem assign_potCtorVatStorage (hex : CodeOwnerExists evm₀) (s : SlotMap) (locals : Store)
    (vat : AccountAddress) (hbase : locals.get? "vat" = none) :
    assignStorageRef? config { contract := contract, locals := locals }
      (evm₀.setStorage s) .storage vatRef (.address vat) =
        .ok ({ contract := contract, locals := locals },
          evm₀.setStorage (s.store ⟨5⟩
            (setAddressOffset0Word (s.load ⟨5⟩) (EVM.word vat.val)))) := by
  have hvalue :
      (.address vat : Value) = .address (AccountAddress.ofNat (EVM.word vat.val).toNat) := by
    rw [accountAddress_of_word_val]
  rw [hvalue]
  exact assignStorageRef_storage_scalar_value (hbackend := rfl)
    (ty := .elem .address) (er := { base := "vat", steps := [] }) (loc := addrLoc ⟨5⟩)
    (hleaf := Or.inl ⟨_, rfl⟩)
    (hbase := by simpa [vatRef] using hbase)
    (her := by simp [vatRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
    (hty := by simp [storageTypeAt?, contract, storageDecls, addrSt])
    (hloc := by simp [config, storageLayout, solidityStorageBackend, storageLayoutRaw])
    (hstore := storageLocStore_threaded hex
      (storageLocStore_address_offset0 s ⟨5⟩ (EVM.word vat.val) (word_val_addr_canonical vat)))

/-! ### Scalar stores (`dsr`, `chi`, `rho`, `live`) -/

theorem assign_potCtorDsrStorage (hex : CodeOwnerExists evm₀) (s : SlotMap) (locals : Store)
    (hbaseAbsent : locals.get? "dsr" = none) :
    assignStorageRef? config { contract := contract, locals := locals }
      (evm₀.setStorage s) .storage dsrRef (.int one) =
        .ok ({ contract := contract, locals := locals },
          evm₀.setStorage (s.store ⟨3⟩ potCtorOne)) := by
  apply assignStorageRef_storage_scalar (hbackend := rfl)
    (ty := uint256St) (loc := wordLoc ⟨3⟩) (hleaf := Or.inl ⟨_, rfl⟩)
    (er := { base := "dsr", steps := [] })
    (hbase := by simpa [dsrRef] using hbaseAbsent)
    (her := by simp [dsrRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
    (hty := by simp [storageTypeAt?, contract, storageDecls, uint256St])
    (hloc := by rfl)
  rw [potCtorOne_eq_one]
  exact storageLocStore_threaded hex (storageLocStore_uint256 s ⟨3⟩ potCtorOne)

theorem assign_potCtorChiStorage (hex : CodeOwnerExists evm₀) (s : SlotMap) (locals : Store)
    (hbaseAbsent : locals.get? "chi" = none) :
    assignStorageRef? config { contract := contract, locals := locals }
      (evm₀.setStorage s) .storage chiRef (.int one) =
        .ok ({ contract := contract, locals := locals },
          evm₀.setStorage (s.store ⟨4⟩ potCtorOne)) := by
  apply assignStorageRef_storage_scalar (hbackend := rfl)
    (ty := uint256St) (loc := wordLoc ⟨4⟩) (hleaf := Or.inl ⟨_, rfl⟩)
    (er := { base := "chi", steps := [] })
    (hbase := by simpa [chiRef] using hbaseAbsent)
    (her := by simp [chiRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
    (hty := by simp [storageTypeAt?, contract, storageDecls, uint256St])
    (hloc := by rfl)
  rw [potCtorOne_eq_one]
  exact storageLocStore_threaded hex (storageLocStore_uint256 s ⟨4⟩ potCtorOne)

theorem assign_potCtorRhoStorage (hex : CodeOwnerExists evm₀) (s : SlotMap) (locals : Store)
    (ts : UInt256) (hbaseAbsent : locals.get? "rho" = none) :
    assignStorageRef? config { contract := contract, locals := locals }
      (evm₀.setStorage s) .storage rhoRef (.int (Int.ofNat ts.toNat)) =
        .ok ({ contract := contract, locals := locals },
          evm₀.setStorage (s.store ⟨7⟩ ts)) := by
  apply assignStorageRef_storage_scalar (hbackend := rfl)
    (ty := uint256St) (loc := wordLoc ⟨7⟩) (hleaf := Or.inl ⟨_, rfl⟩)
    (er := { base := "rho", steps := [] })
    (hbase := by simpa [rhoRef] using hbaseAbsent)
    (her := by simp [rhoRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
    (hty := by simp [storageTypeAt?, contract, storageDecls, uint256St])
    (hloc := by rfl)
  exact storageLocStore_threaded hex (storageLocStore_uint256 s ⟨7⟩ ts)

theorem assign_potCtorLiveStorage (hex : CodeOwnerExists evm₀) (s : SlotMap) (locals : Store)
    (hbaseAbsent : locals.get? "live" = none) :
    assignStorageRef? config { contract := contract, locals := locals }
      (evm₀.setStorage s) .storage liveRef (.int 1) =
        .ok ({ contract := contract, locals := locals },
          evm₀.setStorage (s.store ⟨8⟩ ⟨1⟩)) := by
  apply assignStorageRef_storage_scalar (hbackend := rfl)
    (ty := uint256St) (loc := wordLoc ⟨8⟩) (hleaf := Or.inl ⟨_, rfl⟩)
    (er := { base := "live", steps := [] })
    (hbase := by simpa [liveRef] using hbaseAbsent)
    (her := by simp [liveRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
    (hty := by simp [storageTypeAt?, contract, storageDecls, uint256St])
    (hloc := by rfl)
  exact storageLocStore_threaded hex (storageLocStore_uint256 s ⟨8⟩ ⟨1⟩)

theorem potCtorBodySuccess (hex : CodeOwnerExists evm₀) (s : SlotMap)
    {I : ExecutionEnv} (henv : evm₀.executionEnv = I) (vat : AccountAddress)
    (hwv : I.weiValue = ⟨0⟩)
    (hperm : I.perm = true) :
    ExecBlock config { contract := contract, locals := potCtorLocals vat }
      (evm₀.setStorage s) constructorDecl.body
      (.ok { contract := contract, locals := potCtorLocals vat }
        (evm₀.setStorage (potCtorSlots s I vat))) := by
  have hassignWards := assign_potCtorWardsCaller hex s (locals := potCtorLocals vat)
    (by simp [potCtorLocals])
  rw [henv] at hassignWards
  have hassignVat := assign_potCtorVatStorage hex (potCtorWardsSlots s I) (potCtorLocals vat) vat
    (by simp [potCtorLocals])
  have hassignDsr := assign_potCtorDsrStorage hex (potCtorVatSlots s I vat) (potCtorLocals vat)
    (by simp [potCtorLocals])
  have hassignChi := assign_potCtorChiStorage hex
    ((potCtorVatSlots s I vat).store ⟨3⟩ potCtorOne) (potCtorLocals vat)
    (by simp [potCtorLocals])
  have hassignRho := assign_potCtorRhoStorage hex
    (((potCtorVatSlots s I vat).store ⟨3⟩ potCtorOne).store ⟨4⟩ potCtorOne)
    (potCtorLocals vat) (UInt256.ofNat I.header.timestamp) (by simp [potCtorLocals])
  have hassignLive := assign_potCtorLiveStorage hex (potCtorRhoSlots s I vat) (potCtorLocals vat)
    (by simp [potCtorLocals])
  simp only [constructorDecl, nonpayable, List.cons_append, List.nil_append]
  refine ExecBlock.consNormal (ExecStmt.requireTrue ?_) ?_
  · exact evalCallvalueEq_true (by simpa [henv] using hwv)
  refine ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (by simpa [henv] using hperm))
      (by simp [evalExpr?, pure]) hassignWards) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (by simpa [henv] using hperm))
      (evalExpr_potCtorLocalVat vat) hassignVat) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (by simpa [henv] using hperm))
      (by simp [evalExpr?, pure]) hassignDsr) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (by simpa [henv] using hperm))
      (by simp [evalExpr?, pure]) hassignChi) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (by simpa [henv] using hperm))
      (by simp [evalExpr?, envValue, pure, henv]) hassignRho) ?_
  exact ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (by simpa [henv] using hperm))
      (by simp [evalExpr?, pure]) hassignLive) ExecBlock.nil

end Stele

theorem potCtorCallerWardsSlot_eq (I : ExecutionEnv) :
    wardsSlot (.address I.source) = potCtorCallerWardsSlot I := by
  unfold wardsSlot mapSlot potCtorCallerWardsSlot solcMappingSlot solcSourceWord
  rw [keyValueToWord_address]

theorem potSteleCtorExecSuccess
    {σ : AccountMap} {σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv}
    {g : UInt256} {acc : Account} (hacc : σ.get? I.codeOwner = some acc) (vat : AccountAddress)
    (hwv : I.weiValue = ⟨0⟩)
    (hperm : I.perm = true) :
    steleCtorExec config contract [.address vat] σ σ₀ g A I
      (.returned { contract := contract, locals := potCtorLocals vat }
        ((initState σ σ₀ (Sat256.ofUInt256 g) A I).setStorage
          (potCtorSlots acc.storage I vat))
        none) := by
  have hbody := potCtorBodySuccess
    (codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc)
    acc.storage (I := I) rfl vat hwv hperm
  rw [setStorage_initState_self hacc] at hbody
  refine steleCtorExec.intro
    (evmState := initState σ σ₀
      (Sat256.ofUInt256 g) A I)
    (argsStore := potCtorLocals vat)
    ?_ rfl ?_ ?_
  · rfl
  · rfl
  · simpa [ExecTransitionBody, contract, constructorDecl] using
      ExecFuncBody.execBlockOK hbody

theorem potSteleCtorExecReverts_nonpayable
    {σ : AccountMap} {σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv}
    {g : UInt256} (vat : AccountAddress)
    (hwv : I.weiValue ≠ ⟨0⟩) :
    steleCtorExec config contract [.address vat]
      σ σ₀ g A I .reverted := by
  refine steleCtorExec.intro
    (evmState := initState σ σ₀
      (Sat256.ofUInt256 g) A I)
    (argsStore := potCtorLocals vat)
    ?_ rfl ?_ ?_
  · rfl
  · rfl
  · simpa [ExecTransitionBody, contract, constructorDecl, nonpayable] using
      bodyReverts_nonPayable (cfg := config) (contract := contract)
        (evm := initState σ σ₀
          (Sat256.ofUInt256 g) A I)
        (locals := potCtorLocals vat) hwv

end Benchmarks.Dss.Pot
