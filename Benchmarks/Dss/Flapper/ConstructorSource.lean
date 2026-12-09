import Reasoning.WordArithmetic
import Benchmarks.Dss.Flapper.ConstructorBase
import Benchmarks.Dss.Flapper.File
import Reasoning.ExternalCall

/-!
# MakerDAO/Sky DSS Flapper constructor Stele source semantics
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace Benchmarks.Dss.Flapper

set_option maxRecDepth 2000000

abbrev flapperCtorLocals (vat gem : AccountAddress) : Store :=
  ((∅ : Store).insert "vat_" (.address vat)).insert "gem_" (.address gem)

abbrev flapperCtorAfterBegState (evm : EVM.State) : EVM.State :=
  evm.setStorage (evm.storage.store ⟨4⟩ flapperCtorBegWord)

abbrev flapperCtorAfterTtlState (evm : EVM.State) : EVM.State :=
  evm.setStorage (evm.storage.store ⟨5⟩
    (setUint48Offset0Word (evm.storage.load ⟨5⟩) flapperCtorTtlWord))

abbrev flapperCtorAfterTauState (evm : EVM.State) : EVM.State :=
  evm.setStorage (evm.storage.store ⟨5⟩
    (setUint48Offset6Word (evm.storage.load ⟨5⟩) flapperCtorTauWord))

abbrev flapperCtorAfterKicksState (evm : EVM.State) : EVM.State :=
  evm.setStorage (evm.storage.store ⟨6⟩ ⟨0⟩)

abbrev flapperCtorAfterWardsState (evm : EVM.State) : EVM.State :=
  evm.setStorage (evm.storage.store
    (wardsSlot (.address evm.executionEnv.source)) ⟨1⟩)

abbrev flapperCtorAfterVatState (evm : EVM.State) (vat : AccountAddress) : EVM.State :=
  evm.setStorage (evm.storage.store ⟨2⟩
    (setAddressOffset0Word (evm.storage.load ⟨2⟩) (EVM.word vat.val)))

abbrev flapperCtorAfterGemState (evm : EVM.State) (gem : AccountAddress) : EVM.State :=
  evm.setStorage (evm.storage.store ⟨3⟩
    (setAddressOffset0Word (evm.storage.load ⟨3⟩) (EVM.word gem.val)))

abbrev flapperCtorAfterLiveState (evm : EVM.State) : EVM.State :=
  evm.setStorage (evm.storage.store ⟨7⟩ ⟨1⟩)

theorem flapperCtorAfterBegState_accountMap (evm : EVM.State) :
    (flapperCtorAfterBegState evm).accountMap =
      sstoreAccountMap evm.executionEnv.codeOwner evm.accountMap ⟨4⟩ flapperCtorBegWord :=
  setStorage_storage_store_accountMap _ _ _

theorem flapperCtorAfterTtlState_accountMap (evm : EVM.State) :
    (flapperCtorAfterTtlState evm).accountMap =
      sstoreAccountMap evm.executionEnv.codeOwner evm.accountMap ⟨5⟩
        (setUint48Offset0Word (solcSlotWord evm.accountMap evm.executionEnv ⟨5⟩)
          flapperCtorTtlWord) := by
  unfold flapperCtorAfterTtlState
  rw [setStorage_storage_store_accountMap, storage_load_eq_solcSlotWord]

theorem flapperCtorAfterTauState_accountMap (evm : EVM.State) :
    (flapperCtorAfterTauState evm).accountMap =
      sstoreAccountMap evm.executionEnv.codeOwner evm.accountMap ⟨5⟩
        (setUint48Offset6Word (solcSlotWord evm.accountMap evm.executionEnv ⟨5⟩)
          flapperCtorTauWord) := by
  unfold flapperCtorAfterTauState
  rw [setStorage_storage_store_accountMap, storage_load_eq_solcSlotWord]

theorem flapperCtorAfterKicksState_accountMap (evm : EVM.State) :
    (flapperCtorAfterKicksState evm).accountMap =
      sstoreAccountMap evm.executionEnv.codeOwner evm.accountMap ⟨6⟩ ⟨0⟩ :=
  setStorage_storage_store_accountMap _ _ _

theorem flapperCtorAfterWardsState_accountMap (evm : EVM.State) :
    (flapperCtorAfterWardsState evm).accountMap =
      sstoreAccountMap evm.executionEnv.codeOwner evm.accountMap
        (wardsSlot (.address evm.executionEnv.source)) ⟨1⟩ :=
  setStorage_storage_store_accountMap _ _ _

theorem flapperCtorAfterVatState_accountMap (evm : EVM.State) (vat : AccountAddress) :
    (flapperCtorAfterVatState evm vat).accountMap =
      sstoreAccountMap evm.executionEnv.codeOwner evm.accountMap ⟨2⟩
        (setAddressOffset0Word (solcSlotWord evm.accountMap evm.executionEnv ⟨2⟩)
          (EVM.word vat.val)) := by
  unfold flapperCtorAfterVatState
  rw [setStorage_storage_store_accountMap, storage_load_eq_solcSlotWord]

theorem flapperCtorAfterGemState_accountMap (evm : EVM.State) (gem : AccountAddress) :
    (flapperCtorAfterGemState evm gem).accountMap =
      sstoreAccountMap evm.executionEnv.codeOwner evm.accountMap ⟨3⟩
        (setAddressOffset0Word (solcSlotWord evm.accountMap evm.executionEnv ⟨3⟩)
          (EVM.word gem.val)) := by
  unfold flapperCtorAfterGemState
  rw [setStorage_storage_store_accountMap, storage_load_eq_solcSlotWord]

theorem flapperCtorAfterLiveState_accountMap (evm : EVM.State) :
    (flapperCtorAfterLiveState evm).accountMap =
      sstoreAccountMap evm.executionEnv.codeOwner evm.accountMap ⟨7⟩ ⟨1⟩ :=
  setStorage_storage_store_accountMap _ _ _

theorem evalExpr_flapperCtorLocalVat {evm : EVM.State} (vat gem : AccountAddress) :
    evalExpr? config { contract := contract, locals := flapperCtorLocals vat gem } evm
      (.var "vat_") = .ok (.address vat) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [flapperCtorLocals, store_get_ne _ _ (by decide), store_get_self]

theorem evalExpr_flapperCtorLocalGem {evm : EVM.State} (vat gem : AccountAddress) :
    evalExpr? config { contract := contract, locals := flapperCtorLocals vat gem } evm
      (.var "gem_") = .ok (.address gem) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [flapperCtorLocals, store_get_self]

theorem assign_flapperCtorWardsCaller (evm : EVM.State) {locals : Store}
    (hbase : locals.get? "wards" = none) :
    let evm' := flapperCtorAfterWardsState evm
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
      (storageLocStore evm.storage (wordLoc (wardsSlot (.address evm.executionEnv.source))) (.int 1)).map evm.setStorage =
        some evm' := by
    simpa [evm', flapperCtorAfterWardsState, wordLoc, uint256Int] using
      storageLocStore_plain (storageLocStore_uint256 evm.storage
        (wardsSlot (.address evm.executionEnv.source)) ⟨1⟩)
  exact assignStorageRef_storage_scalar (hbackend := rfl)
    (ty := .elem (.int uint256Int)) (loc := wordLoc (wardsSlot (.address evm.executionEnv.source))) (hleaf := by first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (hbase := by simpa [wardsRef] using hbase)
    (her := her)
    (hty := by simp [storageTypeAt?, storageTypeStep?, contract, storageDecls, uint256St])
    (hloc := by
      simp [config, storageLayout, solidityStorageBackend, storageLayoutRaw])
    (hstore := hstore)

private theorem assign_flapperCtorUint256Storage (evm : EVM.State) (locals : Store)
    (ref : StorageRef) (er : EvaledStorageRef) (slot value : UInt256)
    (hbase : locals.get? ref.base = none)
    (her : evalStorageRef config { contract := contract, locals := locals } evm ref = .ok er)
    (hty : storageTypeAt? contract.storage er = some uint256St)
    (hloc : config.storageBackend.locate? er = some (.leaf (wordLoc slot))) :
    let evm' := evm.setStorage (evm.storage.store slot value)
    assignStorageRef? config { contract := contract, locals := locals } evm
      .storage ref (.int (Int.ofNat value.toNat)) =
        .ok ({ contract := contract, locals := locals }, evm') := by
  intro evm'
  apply assignStorageRef_storage_scalar (hbackend := rfl)
      (ty := uint256St)
      (er := er)
      (loc := wordLoc slot) (hleaf := by first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
      (hbase := hbase)
      (her := her)
      (hty := hty)
      (hloc := hloc)
  simpa [evm'] using
    storageLocStore_plain (storageLocStore_uint256 evm.storage slot value)

theorem assign_flapperCtorBegStorage (evm : EVM.State) (locals : Store)
    (hbase : locals.get? "beg" = none) :
    let evm' := flapperCtorAfterBegState evm
    assignStorageRef? config { contract := contract, locals := locals } evm
      .storage begRef (.int defaultBeg) =
        .ok ({ contract := contract, locals := locals }, evm') := by
  simpa [flapperCtorAfterBegState, defaultBeg] using
    assign_flapperCtorUint256Storage evm locals begRef { base := "beg", steps := [] } ⟨4⟩
      flapperCtorBegWord
      (by simpa [begRef] using hbase)
      (by simp [begRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
      (by simp [storageTypeAt?, contract, storageDecls, uint256St])
      (by
        simp [config, storageLayout, solidityStorageBackend, storageLayoutRaw])

theorem assign_flapperCtorTtlStorage (evm : EVM.State) (locals : Store)
    (hbase : locals.get? "ttl" = none) :
    let evm' := flapperCtorAfterTtlState evm
    assignStorageRef? config { contract := contract, locals := locals } evm
      .storage ttlRef (.int defaultTtl) =
        .ok ({ contract := contract, locals := locals }, evm') := by
  intro evm'
  apply assignStorageRef_storage_scalar (hbackend := rfl)
      (ty := uint48St)
      (er := { base := "ttl", steps := [] })
      (loc := uint48Loc ⟨5⟩ ⟨0, by decide⟩ (by decide)) (hleaf := by first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
      (hbase := by simpa [ttlRef] using hbase)
      (her := by simp [ttlRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
      (hty := by simp [storageTypeAt?, contract, storageDecls, uint48St])
      (hloc := by
        simp [config, storageLayout, solidityStorageBackend, storageLayoutRaw])
  simpa [evm', flapperCtorAfterTtlState, defaultTtl, uint48Modulus] using
    storageLocStore_plain
      (storageLocStore_uint48_offset0_word evm.storage ⟨5⟩ flapperCtorTtlWord)

theorem assign_flapperCtorTauStorage (evm : EVM.State) (locals : Store)
    (hbase : locals.get? "tau" = none) :
    let evm' := flapperCtorAfterTauState evm
    assignStorageRef? config { contract := contract, locals := locals } evm
      .storage tauRef (.int defaultTau) =
        .ok ({ contract := contract, locals := locals }, evm') := by
  intro evm'
  apply assignStorageRef_storage_scalar (hbackend := rfl)
      (ty := uint48St)
      (er := { base := "tau", steps := [] })
      (loc := uint48Loc ⟨5⟩ ⟨6, by decide⟩ (by decide)) (hleaf := by first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
      (hbase := by simpa [tauRef] using hbase)
      (her := by simp [tauRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
      (hty := by simp [storageTypeAt?, contract, storageDecls, uint48St])
      (hloc := by
        simp [config, storageLayout, solidityStorageBackend, storageLayoutRaw])
  simpa [evm', flapperCtorAfterTauState, defaultTau, uint48Modulus] using
    storageLocStore_plain
      (storageLocStore_uint48_offset6_word evm.storage ⟨5⟩ flapperCtorTauWord)

private theorem assign_flapperCtorAddressStorage (evm : EVM.State) (locals : Store)
    (ref : StorageRef) (er : EvaledStorageRef) (slot : UInt256) (addrValue : AccountAddress)
    (hbase : locals.get? ref.base = none)
    (her : evalStorageRef config { contract := contract, locals := locals } evm ref = .ok er)
    (hty : storageTypeAt? contract.storage er = some (.elem .address))
    (hloc : config.storageBackend.locate? er = some (.leaf (addrLoc slot))) :
    let evm' := evm.setStorage (evm.storage.store slot
      (setAddressOffset0Word (evm.storage.load slot)
        (EVM.word addrValue.val)))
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
      (storageLocStore evm.storage (addrLoc slot)
          (.address (AccountAddress.ofNat (EVM.word addrValue.val).toNat))).map evm.setStorage =
        some evm' := by
    simpa [addrLoc, evm'] using
      storageLocStore_plain (storageLocStore_address_offset0 evm.storage slot
        (EVM.word addrValue.val) (word_val_addr_canonical addrValue))
  exact assignStorageRef_storage_scalar_value (hbackend := rfl)
    (ty := .elem .address) (loc := addrLoc slot) (hleaf := by exact Or.inl ⟨_, rfl⟩)
    (hbase := hbase)
    (her := her)
    (hty := hty)
    (hloc := hloc)

    (hstore := hstore)

theorem assign_flapperCtorVatStorage (evm : EVM.State) (locals : Store)
    (vat : AccountAddress) (hbase : locals.get? "vat" = none) :
    let evm' := flapperCtorAfterVatState evm vat
    assignStorageRef? config { contract := contract, locals := locals } evm
      .storage vatRef (.address vat) =
        .ok ({ contract := contract, locals := locals }, evm') := by
  exact assign_flapperCtorAddressStorage evm locals vatRef { base := "vat", steps := [] } ⟨2⟩ vat
    (by simpa [vatRef] using hbase)
    (by simp [vatRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
    (by simp [storageTypeAt?, contract, storageDecls, addrSt])
    (by
      simp [config, storageLayout, solidityStorageBackend, storageLayoutRaw])

theorem assign_flapperCtorGemStorage (evm : EVM.State) (locals : Store)
    (gem : AccountAddress) (hbase : locals.get? "gem" = none) :
    let evm' := flapperCtorAfterGemState evm gem
    assignStorageRef? config { contract := contract, locals := locals } evm
      .storage gemRef (.address gem) =
        .ok ({ contract := contract, locals := locals }, evm') := by
  exact assign_flapperCtorAddressStorage evm locals gemRef { base := "gem", steps := [] } ⟨3⟩ gem
    (by simpa [gemRef] using hbase)
    (by simp [gemRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
    (by simp [storageTypeAt?, contract, storageDecls, addrSt])
    (by
      simp [config, storageLayout, solidityStorageBackend, storageLayoutRaw])

theorem assign_flapperCtorLiveStorage (evm : EVM.State) (locals : Store)
    (hbase : locals.get? "live" = none) :
    let evm' := flapperCtorAfterLiveState evm
    assignStorageRef? config { contract := contract, locals := locals } evm
      .storage liveRef (.int 1) =
        .ok ({ contract := contract, locals := locals }, evm') := by
  simpa [flapperCtorAfterLiveState] using
    assign_flapperCtorUint256Storage evm locals liveRef { base := "live", steps := [] } ⟨7⟩
      ⟨1⟩
      (by simpa [liveRef] using hbase)
      (by simp [liveRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
      (by simp [storageTypeAt?, contract, storageDecls, uint256St])
      (by
        simp [config, storageLayout, solidityStorageBackend, storageLayoutRaw])

theorem assign_flapperCtorKicksStorage (evm : EVM.State) (locals : Store)
    (hbase : locals.get? "kicks" = none) :
    let evm' := flapperCtorAfterKicksState evm
    assignStorageRef? config { contract := contract, locals := locals } evm
      .storage kicksRef (.int 0) =
        .ok ({ contract := contract, locals := locals }, evm') := by
  simpa [flapperCtorAfterKicksState] using
    assign_flapperCtorUint256Storage evm locals kicksRef { base := "kicks", steps := [] } ⟨6⟩
      ⟨0⟩
      (by simpa [kicksRef] using hbase)
      (by simp [kicksRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
      (by simp [storageTypeAt?, contract, storageDecls, uint256St])
      (by
        simp [config, storageLayout, solidityStorageBackend, storageLayoutRaw])

theorem flapperCtorBodySuccess
    {σ : AccountMap} {σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv}
    {g : UInt256} (vat gem : AccountAddress)
    (hwv : I.weiValue = ⟨0⟩)
    (hperm : I.perm = true) :
    let locals := flapperCtorLocals vat gem
    let evm0 := initState σ σ₀
      (Sat256.ofUInt256 g) A I
    let evm1 := flapperCtorAfterBegState evm0
    let evm2 := flapperCtorAfterTtlState evm1
    let evm3 := flapperCtorAfterTauState evm2
    let evm4 := flapperCtorAfterKicksState evm3
    let evm5 := flapperCtorAfterWardsState evm4
    let evm6 := flapperCtorAfterVatState evm5 vat
    let evm7 := flapperCtorAfterGemState evm6 gem
    let evm8 := flapperCtorAfterLiveState evm7
    ExecBlock config { contract := contract, locals := locals } evm0 constructorDecl.body
      (.ok { contract := contract, locals := locals } evm8) := by
  intro locals evm0 evm1 evm2 evm3 evm4 evm5 evm6 evm7 evm8
  have hp0 : evm0.executionEnv.perm = true := hperm
  have hp1 : evm1.executionEnv.perm = true := by
    simpa only [evm1, flapperCtorAfterBegState, setStorage_executionEnv] using hp0
  have hp2 : evm2.executionEnv.perm = true := by
    simpa only [evm2, flapperCtorAfterTtlState, setStorage_executionEnv] using hp1
  have hp3 : evm3.executionEnv.perm = true := by
    simpa only [evm3, flapperCtorAfterTauState, setStorage_executionEnv] using hp2
  have hp4 : evm4.executionEnv.perm = true := by
    simpa only [evm4, flapperCtorAfterKicksState, setStorage_executionEnv] using hp3
  have hp5 : evm5.executionEnv.perm = true := by
    simpa only [evm5, flapperCtorAfterWardsState, setStorage_executionEnv] using hp4
  have hp6 : evm6.executionEnv.perm = true := by
    simpa only [evm6, flapperCtorAfterVatState, setStorage_executionEnv] using hp5
  have hp7 : evm7.executionEnv.perm = true := by
    simpa only [evm7, flapperCtorAfterGemState, setStorage_executionEnv] using hp6
  have hassignBeg :
      assignStorageRef? config { contract := contract, locals := locals } evm0
        .storage begRef (.int defaultBeg) =
          .ok ({ contract := contract, locals := locals }, evm1) := by
    simpa [evm1] using
      assign_flapperCtorBegStorage evm0 locals (by simp [locals, flapperCtorLocals])
  have hassignTtl :
      assignStorageRef? config { contract := contract, locals := locals } evm1
        .storage ttlRef (.int defaultTtl) =
          .ok ({ contract := contract, locals := locals }, evm2) := by
    simpa [evm2] using
      assign_flapperCtorTtlStorage evm1 locals (by simp [locals, flapperCtorLocals])
  have hassignTau :
      assignStorageRef? config { contract := contract, locals := locals } evm2
        .storage tauRef (.int defaultTau) =
          .ok ({ contract := contract, locals := locals }, evm3) := by
    simpa [evm3] using
      assign_flapperCtorTauStorage evm2 locals (by simp [locals, flapperCtorLocals])
  have hassignWards :
      assignStorageRef? config { contract := contract, locals := locals } evm4
        .storage (wardsRef sender) (.int 1) =
          .ok ({ contract := contract, locals := locals }, evm5) := by
    simpa [evm5] using
      assign_flapperCtorWardsCaller evm4 (locals := locals)
        (by simp [locals, flapperCtorLocals])
  have hassignKicks :
      assignStorageRef? config { contract := contract, locals := locals } evm3
        .storage kicksRef (.int 0) =
          .ok ({ contract := contract, locals := locals }, evm4) := by
    simpa [evm4] using
      assign_flapperCtorKicksStorage evm3 locals (by simp [locals, flapperCtorLocals])
  have hassignVat :
      assignStorageRef? config { contract := contract, locals := locals } evm5
        .storage vatRef (.address vat) =
          .ok ({ contract := contract, locals := locals }, evm6) := by
    simpa [evm6] using
      assign_flapperCtorVatStorage evm5 locals vat (by simp [locals, flapperCtorLocals])
  have hassignGem :
      assignStorageRef? config { contract := contract, locals := locals } evm6
        .storage gemRef (.address gem) =
          .ok ({ contract := contract, locals := locals }, evm7) := by
    simpa [evm7] using
      assign_flapperCtorGemStorage evm6 locals gem (by simp [locals, flapperCtorLocals])
  have hassignLive :
      assignStorageRef? config { contract := contract, locals := locals } evm7
        .storage liveRef (.int 1) =
          .ok ({ contract := contract, locals := locals }, evm8) := by
    simpa [evm8] using
      assign_flapperCtorLiveStorage evm7 locals (by simp [locals, flapperCtorLocals])
  simp only [constructorDecl, nonpayable, List.cons_append, List.nil_append]
  refine ExecBlock.consNormal (ExecStmt.requireTrue ?_) ?_
  · exact evalCallvalueEq_true (by simp [evm0, initState]; exact hwv)
  refine ExecBlock.consNormal (ExecStmt.assign (hperm := Or.inr hp0) (by simp [evalExpr?, pure, defaultBeg]) hassignBeg) ?_
  refine ExecBlock.consNormal (ExecStmt.assign (hperm := Or.inr hp1) (by simp [evalExpr?, pure, defaultTtl]) hassignTtl) ?_
  refine ExecBlock.consNormal (ExecStmt.assign (hperm := Or.inr hp2) (by simp [evalExpr?, pure, defaultTau]) hassignTau) ?_
  refine ExecBlock.consNormal (ExecStmt.assign (hperm := Or.inr hp3) (by simp [evalExpr?, pure]) hassignKicks) ?_
  refine ExecBlock.consNormal (ExecStmt.assign (hperm := Or.inr hp4) (by simp [evalExpr?, pure]) hassignWards) ?_
  refine ExecBlock.consNormal (ExecStmt.assign (hperm := Or.inr hp5) ?_ hassignVat) ?_
  · simpa [locals] using evalExpr_flapperCtorLocalVat (evm := evm5) vat gem
  refine ExecBlock.consNormal (ExecStmt.assign (hperm := Or.inr hp6) ?_ hassignGem) ?_
  · simpa [locals] using evalExpr_flapperCtorLocalGem (evm := evm6) vat gem
  exact ExecBlock.consNormal (ExecStmt.assign (hperm := Or.inr hp7) (by simp [evalExpr?, pure]) hassignLive)
    ExecBlock.nil

theorem flapperSteleCtorExecSuccess
    {σ : AccountMap} {σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv}
    {g : UInt256} (vat gem : AccountAddress)
    (hwv : I.weiValue = ⟨0⟩)
    (hperm : I.perm = true) :
    steleCtorExec config contract [.address vat, .address gem] σ σ₀ g A I
      (.returned { contract := contract, locals := flapperCtorLocals vat gem }
        (flapperCtorAfterLiveState
          (flapperCtorAfterGemState
            (flapperCtorAfterVatState
              (flapperCtorAfterWardsState
                (flapperCtorAfterKicksState
                  (flapperCtorAfterTauState
                    (flapperCtorAfterTtlState
                      (flapperCtorAfterBegState
                        (initState σ σ₀
                          (Sat256.ofUInt256 g) A I))))))
              vat)
            gem))
        none) := by
  refine steleCtorExec.intro
    (evmState := initState σ σ₀
      (Sat256.ofUInt256 g) A I)
    (argsStore := flapperCtorLocals vat gem)
    ?_ rfl ?_ ?_
  · rfl
  · rfl
  · simpa [ExecTransitionBody, contract, constructorDecl] using
      ExecFuncBody.execBlockOK
        (flapperCtorBodySuccess (hperm := hperm)
          (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g)
          vat gem hwv)

theorem flapperSteleCtorExecReverts_nonpayable
    {σ : AccountMap} {σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv}
    {g : UInt256} (vat gem : AccountAddress)
    (hwv : I.weiValue ≠ ⟨0⟩) :
    steleCtorExec config contract [.address vat, .address gem] σ σ₀ g A I .reverted := by
  refine steleCtorExec.intro
    (evmState := initState σ σ₀
      (Sat256.ofUInt256 g) A I)
    (argsStore := flapperCtorLocals vat gem)
    ?_ rfl ?_ ?_
  · rfl
  · rfl
  · simpa [ExecTransitionBody, contract, constructorDecl, nonpayable] using
      bodyReverts_nonPayable (cfg := config) (contract := contract)
        (evm := initState σ σ₀
          (Sat256.ofUInt256 g) A I)
        (locals := flapperCtorLocals vat gem) hwv

end Benchmarks.Dss.Flapper
