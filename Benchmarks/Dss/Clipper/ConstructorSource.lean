import Reasoning.WordArithmetic
import Benchmarks.Dss.Clipper.ConstructorBase
import Reasoning.ExternalCall

/-!
# MakerDAO/Sky DSS Clipper constructor source semantics
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
open Benchmarks.Dss.Clipper.Immutables

namespace Benchmarks.Dss.Clipper

set_option maxRecDepth 2000000
set_option maxHeartbeats 2000000

abbrev clipperCtorLocals (vat spotter dog : AccountAddress) (ilk : List UInt8) : Store :=
  ((((∅ : Store).insert "vat_" (.address vat)).insert "spotter_" (.address spotter)).insert
    "dog_" (.address dog)).insert "ilk_" (.fixedBytes bytes32Width ilk)

/-- The constructor's final immutables: `vat` then `ilk` set to the arguments. -/
abbrev clipperCtorFinalImms (vat : AccountAddress) (ilk : List UInt8) : Store :=
  ((initialImmutables contract).insert "vat" (.address vat)).insert "ilk"
    (.fixedBytes bytes32Width ilk)

/-! The constructor body runs on the threaded state `setStorage evm₀ s`. -/

/-- The storage map after `stopped = 0`. -/
def clipperCtorStoppedSlots (s : SlotMap) : SlotMap :=
  s.store ⟨14⟩ ⟨0⟩

/-- The storage map after `spotter = spotter_`. -/
def clipperCtorSpotterSlots (s : SlotMap) (spotter : AccountAddress) : SlotMap :=
  s.store ⟨3⟩ (setAddressOffset0Word (s.load ⟨3⟩) (EVM.word spotter.val))

/-- The storage map after `dog = dog_`. -/
def clipperCtorDogSlots (s : SlotMap) (dog : AccountAddress) : SlotMap :=
  s.store ⟨1⟩ (setAddressOffset0Word (s.load ⟨1⟩) (EVM.word dog.val))

/-- The storage map after `buf = RAY`. -/
def clipperCtorBufSlots (s : SlotMap) : SlotMap :=
  s.store ⟨5⟩ clipperCtorRayWord

/-- The storage map after `wards[msg.sender] = 1`. -/
def clipperCtorWardsSlots (s : SlotMap) (I : ExecutionEnv) : SlotMap :=
  s.store (wardsSlot (.address I.source)) ⟨1⟩

/-- The storage map after the whole constructor body. -/
def clipperCtorSlots (s : SlotMap) (I : ExecutionEnv) (spotter dog : AccountAddress) : SlotMap :=
  clipperCtorWardsSlots
    (clipperCtorBufSlots
      (clipperCtorDogSlots (clipperCtorSpotterSlots (clipperCtorStoppedSlots s) spotter) dog)) I

theorem evalExpr_clipperCtorLocalVat {imms : Store} {evm : EVM.State}
    (vat spotter dog : AccountAddress) (ilk : List UInt8) :
    evalExpr? config { contract := contract, locals := clipperCtorLocals vat spotter dog ilk, immutables := imms }
      evm (.var "vat_") =
      .ok (.address vat) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [clipperCtorLocals, store_get_ne _ _ (by decide),
    store_get_ne _ _ (by decide), store_get_ne _ _ (by decide), store_get_self]

theorem evalExpr_clipperCtorLocalSpotter {imms : Store} {evm : EVM.State}
    (vat spotter dog : AccountAddress) (ilk : List UInt8) :
    evalExpr? config { contract := contract, locals := clipperCtorLocals vat spotter dog ilk, immutables := imms }
      evm (.var "spotter_") =
      .ok (.address spotter) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [clipperCtorLocals, store_get_ne _ _ (by decide),
    store_get_ne _ _ (by decide), store_get_self]

theorem evalExpr_clipperCtorLocalDog {imms : Store} {evm : EVM.State}
    (vat spotter dog : AccountAddress) (ilk : List UInt8) :
    evalExpr? config { contract := contract, locals := clipperCtorLocals vat spotter dog ilk, immutables := imms }
      evm (.var "dog_") =
      .ok (.address dog) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [clipperCtorLocals, store_get_ne _ _ (by decide), store_get_self]

theorem evalExpr_clipperCtorLocalIlk {imms : Store} {evm : EVM.State}
    (vat spotter dog : AccountAddress) (ilk : List UInt8) :
    evalExpr? config { contract := contract, locals := clipperCtorLocals vat spotter dog ilk, immutables := imms }
      evm (.var "ilk_") =
      .ok (.fixedBytes bytes32Width ilk) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [clipperCtorLocals, store_get_self]

section Stele

variable {evm₀ : EVM.State}

private theorem assign_clipperCtorUint256Storage {imms : Store}
    (hex : CodeOwnerExists evm₀) (s : SlotMap) (locals : Store) (ref : StorageRef)
    (er : EvaledStorageRef)
    (slot value : UInt256) (hbase : locals.get? ref.base = none)
    (her : evalStorageRef config { contract := contract, locals := locals, immutables := imms }
      (evm₀.setStorage s) ref = .ok er)
    (hty : storageTypeAt? contract.storage er = some uint256St)
    (hloc : config.storageBackend.locate? er = some (.leaf (wordLoc slot))) :
    assignStorageRef? config { contract := contract, locals := locals, immutables := imms }
      (evm₀.setStorage s) .storage ref (.int (Int.ofNat value.toNat)) =
        .ok ({ contract := contract, locals := locals, immutables := imms },
          evm₀.setStorage (s.store slot value)) := by
  apply assignStorageRef_storage_scalar (hbackend := rfl) (ty := uint256St) (er := er) (loc := wordLoc slot) (hleaf := by first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (hbase := hbase) (her := her) (hty := hty) (hloc := hloc)
  exact storageLocStore_threaded hex (storageLocStore_uint256 s slot value)

private theorem assign_clipperCtorAddressStorage {imms : Store}
    (hex : CodeOwnerExists evm₀) (s : SlotMap) (locals : Store) (ref : StorageRef)
    (er : EvaledStorageRef)
    (slot : UInt256) (addrValue : AccountAddress) (hbase : locals.get? ref.base = none)
    (her : evalStorageRef config { contract := contract, locals := locals, immutables := imms }
      (evm₀.setStorage s) ref = .ok er)
    (hty : storageTypeAt? contract.storage er = some addrSt)
    (hloc : config.storageBackend.locate? er = some (.leaf (addrLoc slot))) :
    assignStorageRef? config { contract := contract, locals := locals, immutables := imms }
      (evm₀.setStorage s) .storage ref (.address addrValue) =
        .ok ({ contract := contract, locals := locals, immutables := imms },
          evm₀.setStorage (s.store slot
            (setAddressOffset0Word (s.load slot) (EVM.word addrValue.val)))) := by
  have hvalue : (.address addrValue : Value) =
      .address (AccountAddress.ofNat (EVM.word addrValue.val).toNat) := by
    rw [accountAddress_of_word_val]
  rw [hvalue]
  exact assignStorageRef_storage_scalar_value (hbackend := rfl)
    (ty := addrSt) (loc := addrLoc slot) (hbase := hbase) (her := her) (hty := hty)
    (hloc := hloc) (hleaf := by first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (hstore := storageLocStore_threaded hex
      (storageLocStore_address_offset0 s slot (EVM.word addrValue.val)
        (word_val_addr_canonical addrValue)))

theorem assign_clipperCtorStoppedStorage {imms : Store}
    (hex : CodeOwnerExists evm₀) (s : SlotMap) (locals : Store)
    (hbase : locals.get? "stopped" = none) :
    assignStorageRef? config { contract := contract, locals := locals, immutables := imms }
      (evm₀.setStorage s) .storage stoppedRef (.int 0) =
        .ok ({ contract := contract, locals := locals, immutables := imms },
          evm₀.setStorage (clipperCtorStoppedSlots s)) := by
  simpa [clipperCtorStoppedSlots] using
    assign_clipperCtorUint256Storage hex s locals stoppedRef { base := "stopped", steps := [] }
      ⟨14⟩ ⟨0⟩ (by simpa [stoppedRef] using hbase)
      (by simp [stoppedRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
      (by simp [storageTypeAt?, contract, storageDecls, uint256St])
      (by simp [config, storageLayout, solidityStorageBackend, storageLayoutRaw])

theorem assign_clipperCtorSpotterStorage {imms : Store}
    (hex : CodeOwnerExists evm₀) (s : SlotMap) (locals : Store) (spotter : AccountAddress)
    (hbase : locals.get? "spotter" = none) :
    assignStorageRef? config { contract := contract, locals := locals, immutables := imms }
      (evm₀.setStorage s) .storage spotterRef (.address spotter) =
        .ok ({ contract := contract, locals := locals, immutables := imms },
          evm₀.setStorage (clipperCtorSpotterSlots s spotter)) := by
  exact assign_clipperCtorAddressStorage hex s locals spotterRef
    { base := "spotter", steps := [] } ⟨3⟩ spotter
    (by simpa [spotterRef] using hbase)
    (by simp [spotterRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
    (by simp [storageTypeAt?, contract, storageDecls, addrSt])
    (by simp [config, storageLayout, solidityStorageBackend, storageLayoutRaw])

theorem assign_clipperCtorDogStorage {imms : Store}
    (hex : CodeOwnerExists evm₀) (s : SlotMap) (locals : Store) (dog : AccountAddress)
    (hbase : locals.get? "dog" = none) :
    assignStorageRef? config { contract := contract, locals := locals, immutables := imms }
      (evm₀.setStorage s) .storage dogRef (.address dog) =
        .ok ({ contract := contract, locals := locals, immutables := imms },
          evm₀.setStorage (clipperCtorDogSlots s dog)) := by
  exact assign_clipperCtorAddressStorage hex s locals dogRef { base := "dog", steps := [] }
    ⟨1⟩ dog (by simpa [dogRef] using hbase)
    (by simp [dogRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
    (by simp [storageTypeAt?, contract, storageDecls, addrSt])
    (by simp [config, storageLayout, solidityStorageBackend, storageLayoutRaw])

theorem assign_clipperCtorBufStorage {imms : Store}
    (hex : CodeOwnerExists evm₀) (s : SlotMap) (locals : Store)
    (hbase : locals.get? "buf" = none) :
    assignStorageRef? config { contract := contract, locals := locals, immutables := imms }
      (evm₀.setStorage s) .storage bufRef (.int RAY) =
        .ok ({ contract := contract, locals := locals, immutables := imms },
          evm₀.setStorage (clipperCtorBufSlots s)) := by
  have hray : RAY = Int.ofNat clipperCtorRayWord.toNat := by native_decide
  rw [hray]
  simpa [clipperCtorBufSlots] using
    assign_clipperCtorUint256Storage hex s locals bufRef { base := "buf", steps := [] }
      ⟨5⟩ clipperCtorRayWord (by simpa [bufRef] using hbase)
      (by simp [bufRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
      (by simp [storageTypeAt?, contract, storageDecls, uint256St])
      (by simp [config, storageLayout, solidityStorageBackend, storageLayoutRaw])

theorem assign_clipperCtorWardsCaller {imms : Store}
    (hex : CodeOwnerExists evm₀) (s : SlotMap) {locals : Store}
    (hbase : locals.get? "wards" = none) :
    assignStorageRef? config { contract := contract, locals := locals, immutables := imms }
      (evm₀.setStorage s) .storage (wardsRef sender) (.int 1) =
        .ok ({ contract := contract, locals := locals, immutables := imms },
          evm₀.setStorage (clipperCtorWardsSlots s evm₀.executionEnv)) := by
  have her : evalStorageRef config { contract := contract, locals := locals, immutables := imms }
      (evm₀.setStorage s) (wardsRef sender) =
        .ok { base := "wards", steps := [.mindex (.address evm₀.executionEnv.source)] } := by
    simp [wardsRef, sender, evalStorageRef, evalStorageRefSteps, evalStorageRefStep,
      evalExpr?, envValue, valueToKey?, EvalResult.ofOption, EvalResult.bind, pure, bind]
  exact assignStorageRef_storage_scalar (hbackend := rfl)
    (ty := uint256St) (loc := wordLoc (wardsSlot (.address evm₀.executionEnv.source)))
    (hleaf := by first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (hbase := by simpa [wardsRef] using hbase) (her := her)
    (hty := by simp [storageTypeAt?, storageTypeStep?, contract, storageDecls, uint256St])
    (hloc := by
      simp [config, storageLayout, solidityStorageBackend, storageLayoutRaw])
    (hstore := storageLocStore_threaded hex
      (storageLocStore_uint256 s (wardsSlot (.address evm₀.executionEnv.source)) ⟨1⟩))

end Stele

theorem clipperCtorCallerWardsSlot_eq (I : ExecutionEnv) :
    wardsSlot (.address I.source) = clipperCtorCallerWardsSlot I := by
  unfold wardsSlot mapSlot clipperCtorCallerWardsSlot solcMappingSlot solcSourceWord
  rw [keyValueToWord_address]


section Stele

variable {evm₀ : EVM.State}

theorem clipperCtorBodySuccess (hex : CodeOwnerExists evm₀) (s : SlotMap)
    {I : ExecutionEnv} (henv : evm₀.executionEnv = I)
    (vat spotter dog : AccountAddress) (ilk : List UInt8) (hilk : ilk.length = 32)
    (hwv : I.weiValue = ⟨0⟩)
    (hperm : I.perm = true) :
    let locals := clipperCtorLocals vat spotter dog ilk
    ExecBlock config
      { contract := contract, locals := locals, immutables := initialImmutables contract }
      (evm₀.setStorage s) constructorDecl.body
      (.ok { contract := contract, locals := locals, immutables := clipperCtorFinalImms vat ilk }
        (evm₀.setStorage (clipperCtorSlots s I spotter dog))) := by
  intro locals
  have hbase : ∀ n, n ∉ ["vat_", "spotter_", "dog_", "ilk_"] → locals.get? n = none := by
    intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    simp [locals, clipperCtorLocals, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2,
      Ne.symm hn.1, Ne.symm hn.2.1, Ne.symm hn.2.2.1, Ne.symm hn.2.2.2]
  have hstopped := assign_clipperCtorStoppedStorage (imms := initialImmutables contract) hex s
    locals (hbase "stopped" (by decide))
  have hspotter := assign_clipperCtorSpotterStorage (imms := clipperCtorFinalImms vat ilk) hex
    (clipperCtorStoppedSlots s) locals spotter (hbase "spotter" (by decide))
  have hdog := assign_clipperCtorDogStorage (imms := clipperCtorFinalImms vat ilk) hex
    (clipperCtorSpotterSlots (clipperCtorStoppedSlots s) spotter) locals dog
    (hbase "dog" (by decide))
  have hbuf := assign_clipperCtorBufStorage (imms := clipperCtorFinalImms vat ilk) hex
    (clipperCtorDogSlots (clipperCtorSpotterSlots (clipperCtorStoppedSlots s) spotter) dog)
    locals (hbase "buf" (by decide))
  have hwards := assign_clipperCtorWardsCaller (imms := clipperCtorFinalImms vat ilk) hex
    (clipperCtorBufSlots
      (clipperCtorDogSlots (clipperCtorSpotterSlots (clipperCtorStoppedSlots s) spotter) dog))
    (locals := locals) (hbase "wards" (by decide))
  rw [henv] at hwards
  have hperm' : ∀ s', (evm₀.setStorage s').executionEnv.perm = true := by
    intro s'; simpa [henv] using hperm
  simp only [constructorDecl, nonpayable, List.cons_append, List.nil_append]
  refine ExecBlock.consNormal (ExecStmt.assign (hperm := Or.inr (hperm' _)) (by simp [evalExpr?, pure]) hstopped) ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue ?_) ?_
  · exact evalCallvalueEq_true (by simpa [henv] using hwv)
  refine ExecBlock.consNormal
    (ExecStmt.setImmutable (value := .address vat) (ty := .address) ?_ rfl rfl) ?_
  · exact evalExpr_clipperCtorLocalVat (evm := evm₀.setStorage (clipperCtorStoppedSlots s)) vat spotter dog ilk
  refine ExecBlock.consNormal
    (ExecStmt.setImmutable (value := .fixedBytes bytes32Width ilk)
      (ty := .bytes ⟨31, by decide⟩) ?_ rfl ?_) ?_
  · exact evalExpr_clipperCtorLocalIlk (evm := evm₀.setStorage (clipperCtorStoppedSlots s)) vat spotter dog ilk
  · simp [elemValueFits, bytes32Width, hilk]
  refine ExecBlock.consNormal (ExecStmt.assign (hperm := Or.inr (hperm' _)) ?_ hspotter) ?_
  · exact evalExpr_clipperCtorLocalSpotter (evm := evm₀.setStorage (clipperCtorStoppedSlots s)) vat spotter dog ilk
  refine ExecBlock.consNormal (ExecStmt.assign (hperm := Or.inr (hperm' _)) ?_ hdog) ?_
  · exact evalExpr_clipperCtorLocalDog (evm := evm₀.setStorage (clipperCtorSpotterSlots (clipperCtorStoppedSlots s) spotter)) vat spotter dog ilk
  refine ExecBlock.consNormal (ExecStmt.assign (hperm := Or.inr (hperm' _)) (by simp [evalExpr?, pure, RAY]) hbuf) ?_
  exact ExecBlock.consNormal (ExecStmt.assign (hperm := Or.inr (hperm' _)) (by simp [evalExpr?, pure]) hwards)
    ExecBlock.nil

end Stele

theorem clipperSteleCtorExecSuccess
    {σ σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv} {g : UInt256} {acc : Account}
    (hacc : σ.get? I.codeOwner = some acc)
    (vat spotter dog : AccountAddress) (ilk : List UInt8) (hilk : ilk.length = 32)
    (hwv : I.weiValue = ⟨0⟩)
    (hperm : I.perm = true) :
    steleCtorExec config contract
      [.address vat, .address spotter, .address dog, .fixedBytes bytes32Width ilk]
      σ σ₀ g A I
      (.returned
        { contract := contract, locals := clipperCtorLocals vat spotter dog ilk,
          immutables := clipperCtorFinalImms vat ilk }
        ((initState σ σ₀ (Sat256.ofUInt256 g) A I).setStorage
          (clipperCtorSlots acc.storage I spotter dog)) none) := by
  have hbody := clipperCtorBodySuccess
    (codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc)
    acc.storage (I := I) rfl vat spotter dog ilk hilk hwv hperm
  rw [setStorage_initState_self hacc] at hbody
  refine steleCtorExec.intro
    (evmState := initState σ σ₀
      (Sat256.ofUInt256 g) A I)
    (argsStore := clipperCtorLocals vat spotter dog ilk) ?_ rfl ?_ ?_
  · rfl
  · rfl
  · exact ExecFuncBody.execBlockOK hbody

theorem clipperSteleCtorExecReverts_nonpayable
    {σ σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv} {g : UInt256} {acc : Account}
    (hacc : σ.get? I.codeOwner = some acc)
    (vat spotter dog : AccountAddress) (ilk : List UInt8)
    (hwv : I.weiValue ≠ ⟨0⟩)
    (hperm : I.perm = true) :
    steleCtorExec config contract
      [.address vat, .address spotter, .address dog, .fixedBytes bytes32Width ilk]
      σ σ₀ g A I .reverted := by
  have hex := codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hself := setStorage_initState_self (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  let evm0 := initState σ σ₀
    (Sat256.ofUInt256 g) A I
  have hstopped := assign_clipperCtorStoppedStorage (imms := initialImmutables contract) hex
    acc.storage (clipperCtorLocals vat spotter dog ilk)
    (by simp [clipperCtorLocals])
  rw [hself] at hstopped
  have hbody : ExecBlock config
      { contract := contract, locals := clipperCtorLocals vat spotter dog ilk,
        immutables := initialImmutables contract } evm0
      constructorDecl.body .reverted := by
    simp only [constructorDecl, nonpayable, List.cons_append, List.nil_append]
    refine ExecBlock.consNormal
      (ExecStmt.assign (hperm := Or.inr (by simpa [evm0, initState] using hperm))
        (by simp [evalExpr?, pure]) hstopped) ?_
    exact blockReverts_nonPayable (by simpa [evm0, initState] using hwv)
  refine steleCtorExec.intro (evmState := evm0)
    (argsStore := clipperCtorLocals vat spotter dog ilk) ?_ rfl ?_ ?_
  · rfl
  · rfl
  · exact ExecFuncBody.execBlockRevert hbody

end Benchmarks.Dss.Clipper
