import Reasoning.WordArithmetic
import Benchmarks.Dss.DaiJoin.Common
import Reasoning.Initcode
import Reasoning.ExternalCall
import Stele.Refine

/-!
# MakerDAO/Sky DSS DaiJoin constructor Stele source semantics
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace Benchmarks.Dss.DaiJoin

set_option maxRecDepth 2000000

abbrev daiJoinCtorArgsTail (vat dai : AccountAddress) : ByteArray :=
  (EVM.Word.toBytesBE (EVM.word vat.val)).toByteArray ++
    (EVM.Word.toBytesBE (EVM.word dai.val)).toByteArray

def daiJoinCtorCode (vat dai : AccountAddress) : ByteArray :=
  daiJoinCreationBytecode ++ daiJoinCtorArgsTail vat dai

theorem daiJoinCtorDeployment_shape {args : List Value} {deployedInitcode : ByteArray}
    (hdeploy : config.selfDeployment daiJoinCreationBytecode args = some deployedInitcode) :
    ∃ vat dai : AccountAddress,
      args = [.address vat, .address dai] ∧ deployedInitcode = daiJoinCtorCode vat dai := by
  simp [config, contract, constructorDecl, Stele.genSolidityConstructorDeployment] at hdeploy
  cases args with
  | nil =>
      simp [ABI.encodeABIValues?, ABI.encodeABIValuesFrom?, addr] at hdeploy
  | cons a rest =>
      cases rest with
      | nil =>
          cases a <;> simp [ABI.encodeABIValues?, ABI.encodeABIValuesFrom?, addr,
            ABI.abiTupleHeadSize?, ABI.staticABIEncodedSize?, ABI.isDynamicABIType,
            ABI.encodeABIValue?, ABI.encodeABIWord?] at hdeploy
      | cons b rest2 =>
          cases rest2 with
          | cons _ _ =>
              cases a <;> cases b <;> simp [ABI.encodeABIValues?, ABI.encodeABIValuesFrom?, addr,
                ABI.abiTupleHeadSize?, ABI.staticABIEncodedSize?, ABI.isDynamicABIType,
                ABI.encodeABIValue?, ABI.encodeABIWord?] at hdeploy
          | nil =>
              cases a <;> cases b <;> simp [ABI.encodeABIValues?, ABI.encodeABIValuesFrom?, addr,
                ABI.abiTupleHeadSize?, ABI.staticABIEncodedSize?, ABI.isDynamicABIType,
                ABI.encodeABIValue?, ABI.encodeABIWord?] at hdeploy
              rename_i vat dai
              refine ⟨vat, dai, rfl, ?_⟩
              simpa [daiJoinCtorCode, daiJoinCtorArgsTail] using hdeploy.symm

abbrev daiJoinCtorLocals (vat dai : AccountAddress) : Store :=
  ((∅ : Store).insert "vat_" (.address vat)).insert "dai_" (.address dai)

/-! The constructor body runs on the threaded state `setStorage evm₀ s`. -/

/-- The storage map after `wards[msg.sender] = 1`. -/
def daiJoinCtorWardsSlots (s : SlotMap) (I : ExecutionEnv) : SlotMap :=
  s.store (wardsSlot (.address I.source)) ⟨1⟩

/-- The storage map after `live = 1`. -/
def daiJoinCtorLiveSlots (s : SlotMap) : SlotMap :=
  s.store ⟨3⟩ ⟨1⟩

/-- The storage map after `vat = vat_`. -/
def daiJoinCtorVatSlots (s : SlotMap) (vat : AccountAddress) : SlotMap :=
  s.store ⟨1⟩ (setAddressOffset0Word (s.load ⟨1⟩) (EVM.word vat.val))

/-- The storage map after `dai = dai_`. -/
def daiJoinCtorDaiSlots (s : SlotMap) (dai : AccountAddress) : SlotMap :=
  s.store ⟨2⟩ (setAddressOffset0Word (s.load ⟨2⟩) (EVM.word dai.val))

/-- The storage map after the whole constructor body. -/
def daiJoinCtorSlots (s : SlotMap) (I : ExecutionEnv) (vat dai : AccountAddress) : SlotMap :=
  daiJoinCtorDaiSlots (daiJoinCtorVatSlots (daiJoinCtorLiveSlots (daiJoinCtorWardsSlots s I)) vat)
    dai

theorem evalExpr_daiJoinCtorLocalVat {evm : EVM.State} (vat dai : AccountAddress) :
    evalExpr? config { contract := contract, locals := daiJoinCtorLocals vat dai } evm
      (.var "vat_") = .ok (.address vat) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [daiJoinCtorLocals, store_get_ne _ _ (by native_decide), store_get_self]

theorem evalExpr_daiJoinCtorLocalDai {evm : EVM.State} (vat dai : AccountAddress) :
    evalExpr? config { contract := contract, locals := daiJoinCtorLocals vat dai } evm
      (.var "dai_") = .ok (.address dai) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [daiJoinCtorLocals, store_get_self]

section Stele

variable {evm₀ : EVM.State}

theorem assign_daiJoinCtorWardsCaller (hex : CodeOwnerExists evm₀) (s : SlotMap)
    {locals : Store} (hbase : locals.get? "wards" = none) :
    assignStorageRef? config { contract := contract, locals := locals }
      (evm₀.setStorage s) .storage (wardsRef sender) (.int 1) =
        .ok ({ contract := contract, locals := locals },
          evm₀.setStorage (daiJoinCtorWardsSlots s evm₀.executionEnv)) := by
  have her :
      evalStorageRef config { contract := contract, locals := locals }
        (evm₀.setStorage s) (wardsRef sender) =
          .ok { base := "wards", steps := [.mindex (.address evm₀.executionEnv.source)] } := by
    simp [wardsRef, sender, evalStorageRef, evalStorageRefSteps, evalStorageRefStep,
      evalExpr?, envValue, valueToKey?, EvalResult.ofOption, EvalResult.bind, pure, bind]
  exact assignStorageRef_storage_scalar (hbackend := rfl)
    (ty := uint256St) (loc := wordLoc (wardsSlot (.address evm₀.executionEnv.source)))
    (hleaf := by exact Or.inl ⟨_, rfl⟩)
    (hbase := by simpa [wardsRef] using hbase)
    (her := her)
    (hty := by simp [storageTypeAt?, storageTypeStep?, contract, storageDecls, uint256St])
    (hloc := by
      simp [config, storageLayout, solidityStorageBackend, storageLayoutRaw])
    (hstore := storageLocStore_threaded hex
      (storageLocStore_uint256 s (wardsSlot (.address evm₀.executionEnv.source)) ⟨1⟩))

private theorem assign_daiJoinCtorAddressStorage (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (locals : Store)
    (ref : StorageRef) (er : EvaledStorageRef) (slot : UInt256) (addrValue : AccountAddress)
    (hbase : locals.get? ref.base = none)
    (her : evalStorageRef config { contract := contract, locals := locals }
      (evm₀.setStorage s) ref = .ok er)
    (hty : storageTypeAt? contract.storage er = some (.elem .address))
    (hloc : config.storageBackend.locate? er = some (.leaf (addrLoc slot))) :
    assignStorageRef? config { contract := contract, locals := locals }
      (evm₀.setStorage s) .storage ref (.address addrValue) =
        .ok ({ contract := contract, locals := locals },
          evm₀.setStorage (s.store slot
            (setAddressOffset0Word (s.load slot) (EVM.word addrValue.val)))) := by
  have hvalue :
      (.address addrValue : Value) =
        .address (AccountAddress.ofNat (EVM.word addrValue.val).toNat) := by
    rw [accountAddress_of_word_val]
  rw [hvalue]
  exact assignStorageRef_storage_scalar_value (hbackend := rfl)
    (ty := .elem .address) (loc := addrLoc slot) (hleaf := by exact Or.inl ⟨_, rfl⟩)
    (hbase := hbase)
    (her := her)
    (hty := hty)
    (hloc := hloc)
    (hstore := storageLocStore_threaded hex
      (storageLocStore_address_offset0 s slot (EVM.word addrValue.val)
        (word_val_addr_canonical addrValue)))

private theorem assign_daiJoinCtorUint256Storage (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (locals : Store)
    (ref : StorageRef) (er : EvaledStorageRef) (slot value : UInt256)
    (hbase : locals.get? ref.base = none)
    (her : evalStorageRef config { contract := contract, locals := locals }
      (evm₀.setStorage s) ref = .ok er)
    (hty : storageTypeAt? contract.storage er = some uint256St)
    (hloc : config.storageBackend.locate? er = some (.leaf (wordLoc slot))) :
    assignStorageRef? config { contract := contract, locals := locals }
      (evm₀.setStorage s) .storage ref (.int (Int.ofNat value.toNat)) =
        .ok ({ contract := contract, locals := locals },
          evm₀.setStorage (s.store slot value)) := by
  apply assignStorageRef_storage_scalar (hbackend := rfl)
      (ty := uint256St)
      (er := er)
      (loc := wordLoc slot) (hleaf := by exact Or.inl ⟨_, rfl⟩)
      (hbase := hbase)
      (her := her)
      (hty := hty)
      (hloc := hloc)
  exact storageLocStore_threaded hex (storageLocStore_uint256 s slot value)

theorem assign_daiJoinCtorLiveStorage (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (locals : Store) (hbase : locals.get? "live" = none) :
    assignStorageRef? config { contract := contract, locals := locals }
      (evm₀.setStorage s) .storage liveRef (.int 1) =
        .ok ({ contract := contract, locals := locals },
          evm₀.setStorage (daiJoinCtorLiveSlots s)) :=
  assign_daiJoinCtorUint256Storage hex s locals liveRef { base := "live", steps := [] } ⟨3⟩
    ⟨1⟩
    (by simpa [liveRef] using hbase)
    (by simp [liveRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
    (by simp [storageTypeAt?, contract, storageDecls, uint256St])
    (by simp [config, storageLayout, solidityStorageBackend, storageLayoutRaw])

theorem assign_daiJoinCtorVatStorage (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (locals : Store) (vat : AccountAddress) (hbase : locals.get? "vat" = none) :
    assignStorageRef? config { contract := contract, locals := locals }
      (evm₀.setStorage s) .storage vatRef (.address vat) =
        .ok ({ contract := contract, locals := locals },
          evm₀.setStorage (daiJoinCtorVatSlots s vat)) :=
  assign_daiJoinCtorAddressStorage hex s locals vatRef { base := "vat", steps := [] } ⟨1⟩ vat
    (by simpa [vatRef] using hbase)
    (by simp [vatRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
    (by simp [storageTypeAt?, contract, storageDecls, addrSt])
    (by simp [config, storageLayout, solidityStorageBackend, storageLayoutRaw])

theorem assign_daiJoinCtorDaiStorage (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (locals : Store) (dai : AccountAddress) (hbase : locals.get? "dai" = none) :
    assignStorageRef? config { contract := contract, locals := locals }
      (evm₀.setStorage s) .storage daiRef (.address dai) =
        .ok ({ contract := contract, locals := locals },
          evm₀.setStorage (daiJoinCtorDaiSlots s dai)) :=
  assign_daiJoinCtorAddressStorage hex s locals daiRef { base := "dai", steps := [] } ⟨2⟩ dai
    (by simpa [daiRef] using hbase)
    (by simp [daiRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
    (by simp [storageTypeAt?, contract, storageDecls, addrSt])
    (by simp [config, storageLayout, solidityStorageBackend, storageLayoutRaw])

theorem daiJoinCtorCallerWardsSlot_eq (I : ExecutionEnv) :
    wardsSlot (.address I.source) = mapSlot (UInt256.ofNat I.source.val) ⟨0⟩ := by
  unfold wardsSlot mapSlot
  rw [keyValueToWord_address]

theorem daiJoinCtorBodySuccess (hex : CodeOwnerExists evm₀) (s : SlotMap)
    {I : ExecutionEnv} (henv : evm₀.executionEnv = I) (vat dai : AccountAddress)
    (hwv : I.weiValue = ⟨0⟩)
    (hperm : I.perm = true) :
    ExecBlock config { contract := contract, locals := daiJoinCtorLocals vat dai }
      (evm₀.setStorage s) constructorDecl.body
      (.ok { contract := contract, locals := daiJoinCtorLocals vat dai }
        (evm₀.setStorage (daiJoinCtorSlots s I vat dai))) := by
  subst henv
  have hpS : ∀ s' : SlotMap, (evm₀.setStorage s').executionEnv.perm = true :=
    fun s' => by simpa using hperm
  have hassignWards := assign_daiJoinCtorWardsCaller hex s
    (locals := daiJoinCtorLocals vat dai) (by simp [daiJoinCtorLocals])
  have hassignLive := assign_daiJoinCtorLiveStorage hex
    (daiJoinCtorWardsSlots s evm₀.executionEnv) (daiJoinCtorLocals vat dai)
    (by simp [daiJoinCtorLocals])
  have hassignVat := assign_daiJoinCtorVatStorage hex
    (daiJoinCtorLiveSlots (daiJoinCtorWardsSlots s evm₀.executionEnv)) (daiJoinCtorLocals vat dai)
    vat (by simp [daiJoinCtorLocals])
  have hassignDai := assign_daiJoinCtorDaiStorage hex
    (daiJoinCtorVatSlots (daiJoinCtorLiveSlots (daiJoinCtorWardsSlots s evm₀.executionEnv)) vat)
    (daiJoinCtorLocals vat dai) dai (by simp [daiJoinCtorLocals])
  simp only [constructorDecl, nonpayable, List.cons_append, List.nil_append]
  refine ExecBlock.consNormal (ExecStmt.requireTrue ?_) ?_
  · exact evalCallvalueEq_true (by simpa using hwv)
  refine ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (hpS s)) (by simp [evalExpr?, pure]) hassignWards) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (hpS _)) (by rw [evalExpr?]; rfl) hassignLive) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (hpS _)) (evalExpr_daiJoinCtorLocalVat vat dai)
      hassignVat) ?_
  exact ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (hpS _)) (evalExpr_daiJoinCtorLocalDai vat dai)
      hassignDai) ExecBlock.nil

end Stele

theorem daiJoinSteleCtorExecSuccess
    {σ : AccountMap} {σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv}
    {g : UInt256} {acc : Account} (hacc : σ.get? I.codeOwner = some acc)
    (vat dai : AccountAddress)
    (hwv : I.weiValue = ⟨0⟩)
    (hperm : I.perm = true) :
    steleCtorExec config contract [.address vat, .address dai] σ σ₀ g A I
      (.returned { contract := contract, locals := daiJoinCtorLocals vat dai }
        ((initState σ σ₀ (Sat256.ofUInt256 g) A I).setStorage
          (daiJoinCtorSlots acc.storage I vat dai))
        none) := by
  have hbody := daiJoinCtorBodySuccess
    (codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc)
    acc.storage (I := I) rfl vat dai hwv hperm
  rw [setStorage_initState_self hacc] at hbody
  refine steleCtorExec.intro
    (evmState := initState σ σ₀
      (Sat256.ofUInt256 g) A I)
    (argsStore := daiJoinCtorLocals vat dai)
    ?_ rfl ?_ ?_
  · rfl
  · rfl
  · simpa [ExecTransitionBody, contract, constructorDecl] using
      ExecFuncBody.execBlockOK hbody

theorem daiJoinSteleCtorExecReverts_nonpayable
    {σ : AccountMap} {σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv}
    {g : UInt256} (vat dai : AccountAddress)
    (hwv : I.weiValue ≠ ⟨0⟩) :
    steleCtorExec config contract [.address vat, .address dai] σ σ₀ g A I .reverted := by
  refine steleCtorExec.intro
    (evmState := initState σ σ₀
      (Sat256.ofUInt256 g) A I)
    (argsStore := daiJoinCtorLocals vat dai)
    ?_ rfl ?_ ?_
  · rfl
  · rfl
  · simpa [ExecTransitionBody, contract, constructorDecl, nonpayable] using
      bodyReverts_nonPayable (cfg := config) (contract := contract)
        (evm := initState σ σ₀
          (Sat256.ofUInt256 g) A I)
        (locals := daiJoinCtorLocals vat dai) hwv

end Benchmarks.Dss.DaiJoin
