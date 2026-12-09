import Reasoning.ABIViews
import Reasoning.WordArithmetic
import Benchmarks.Dss.GemJoin.ConstructorBase

/-!
# MakerDAO/Sky DSS GemJoin constructor Stele source semantics
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace Benchmarks.Dss.GemJoin

set_option maxRecDepth 2000000


theorem evalExpr_gemJoinCtorLocalVat {evm : EVM.State} (vat : AccountAddress)
    (ilk : UInt256) (gem : AccountAddress) :
    evalExpr? config { contract := contract, locals := gemJoinCtorLocals vat ilk gem } evm
      (.var "vat_") = .ok (.address vat) := by
  simp only [evalExpr?]
  rw [show (gemJoinCtorLocals vat ilk gem).get? "vat_" = some (.address vat) by
    unfold gemJoinCtorLocals
    simp [Std.HashMap.getElem_insert]]
  unfold EvalResult.ofOption
  rfl

theorem evalExpr_gemJoinCtorLocalIlk {evm : EVM.State} (vat : AccountAddress)
    (ilk : UInt256) (gem : AccountAddress) :
    evalExpr? config { contract := contract, locals := gemJoinCtorLocals vat ilk gem } evm
      (.var "ilk_") = .ok (.fixedBytes bytes32Width (EVM.Word.toBytesBE ilk)) := by
  simp only [evalExpr?]
  rw [show (gemJoinCtorLocals vat ilk gem).get? "ilk_" =
      some (.fixedBytes bytes32Width (EVM.Word.toBytesBE ilk)) by
    unfold gemJoinCtorLocals
    simp [Std.HashMap.getElem_insert]]
  unfold EvalResult.ofOption
  rfl

theorem evalExpr_gemJoinCtorLocalGem {evm : EVM.State} (vat : AccountAddress)
    (ilk : UInt256) (gem : AccountAddress) :
    evalExpr? config { contract := contract, locals := gemJoinCtorLocals vat ilk gem } evm
      (.var "gem_") = .ok (.address gem) := by
  simp only [evalExpr?]
  rw [show (gemJoinCtorLocals vat ilk gem).get? "gem_" = some (.address gem) by
    unfold gemJoinCtorLocals
    rw [store_get_self]]
  unfold EvalResult.ofOption
  rfl

theorem evalExpr_gemJoinCtorDecimalsRet {evm : EVM.State} (vat : AccountAddress)
    (ilk dec : UInt256) (gem : AccountAddress) :
    evalExpr? config
      { contract := contract,
        locals := (gemJoinCtorLocals vat ilk gem).insert "decimalsRet"
          (.int (Int.ofNat dec.toNat)) } evm
      (.var "decimalsRet") = .ok (.int (Int.ofNat dec.toNat)) := by
  simp [evalExpr?, EvalResult.ofOption]

section Stele

variable {evm₀ : EVM.State}

theorem assign_gemJoinCtorWardsCaller (hex : CodeOwnerExists evm₀) (s : SlotMap)
    {locals : Store} (hbase : locals.get? "wards" = none) :
    assignStorageRef? config { contract := contract, locals := locals }
      (evm₀.setStorage s) .storage (wardsRef sender) (.int 1) =
        .ok ({ contract := contract, locals := locals },
          evm₀.setStorage (gemJoinCtorWardsSlots s evm₀.executionEnv)) := by
  have her :
      evalStorageRef config { contract := contract, locals := locals }
        (evm₀.setStorage s) (wardsRef sender) =
          .ok { base := "wards", steps := [.mindex (.address evm₀.executionEnv.source)] } := by
    simp [wardsRef, sender, evalStorageRef, evalStorageRefSteps, evalStorageRefStep,
      evalExpr?, envValue, valueToKey?, EvalResult.ofOption, EvalResult.bind, pure, bind]
  exact assignStorageRef_storage_scalar (hbackend := rfl)
    (ty := .elem (.int uint256Int))
    (loc := wordLoc (wardsSlot (.address evm₀.executionEnv.source)))
    (hleaf := by first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (hbase := by simpa [wardsRef] using hbase)
    (her := her)
    (hty := by simp [storageTypeAt?, storageTypeStep?, contract, storageDecls, uint256St])
    (hloc := by
      simp [config, storageLayout, solidityStorageBackend, storageLayoutRaw])
    (hstore := storageLocStore_threaded hex
      (storageLocStore_uint256 s (wardsSlot (.address evm₀.executionEnv.source)) ⟨1⟩))

private theorem assign_gemJoinCtorAddressStorage (hex : CodeOwnerExists evm₀) (s : SlotMap)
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

private theorem assign_gemJoinCtorUint256Storage (hex : CodeOwnerExists evm₀) (s : SlotMap)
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
      (loc := wordLoc slot) (hleaf := by first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
      (hbase := hbase)
      (her := her)
      (hty := hty)
      (hloc := hloc)
  exact storageLocStore_threaded hex (storageLocStore_uint256 s slot value)

private theorem assign_gemJoinCtorBytes32Storage (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (locals : Store)
    (ref : StorageRef) (er : EvaledStorageRef) (slot word : UInt256)
    (hbase : locals.get? ref.base = none)
    (her : evalStorageRef config { contract := contract, locals := locals }
      (evm₀.setStorage s) ref = .ok er)
    (hty : storageTypeAt? contract.storage er = some bytes32St)
    (hloc : config.storageBackend.locate? er = some (.leaf (bytes32Loc slot))) :
    assignStorageRef? config { contract := contract, locals := locals }
      (evm₀.setStorage s) .storage ref
      (.fixedBytes bytes32Width (EVM.Word.toBytesBE word)) =
        .ok ({ contract := contract, locals := locals },
          evm₀.setStorage (s.store slot word)) := by
  apply assignStorageRef_storage_scalar_value (hbackend := rfl)
      (ty := bytes32St)
      (loc := bytes32Loc slot) (hleaf := by exact Or.inl ⟨_, rfl⟩)
      (hbase := hbase)
      (her := her)
      (hty := hty)
      (hloc := hloc)
  exact storageLocStore_threaded hex
    (storageLocStore_bytes32 s slot word
      (.fixedBytes bytes32Width (EVM.Word.toBytesBE word)) (valueToWord_bytes32_toBytesBE word))

theorem assign_gemJoinCtorLiveStorage (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (locals : Store) (hbase : locals.get? "live" = none) :
    assignStorageRef? config { contract := contract, locals := locals }
      (evm₀.setStorage s) .storage liveRef (.int 1) =
        .ok ({ contract := contract, locals := locals },
          evm₀.setStorage (gemJoinCtorLiveSlots s)) :=
  assign_gemJoinCtorUint256Storage hex s locals liveRef { base := "live", steps := [] } ⟨5⟩
    ⟨1⟩
    (by simpa [liveRef] using hbase)
    (by simp [liveRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
    (by simp [storageTypeAt?, contract, storageDecls, uint256St])
    (by simp [config, storageLayout, solidityStorageBackend, storageLayoutRaw])

theorem assign_gemJoinCtorVatStorage (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (locals : Store) (vat : AccountAddress) (hbase : locals.get? "vat" = none) :
    assignStorageRef? config { contract := contract, locals := locals }
      (evm₀.setStorage s) .storage vatRef (.address vat) =
        .ok ({ contract := contract, locals := locals },
          evm₀.setStorage (gemJoinCtorVatSlots s vat)) :=
  assign_gemJoinCtorAddressStorage hex s locals vatRef { base := "vat", steps := [] } ⟨1⟩ vat
    (by simpa [vatRef] using hbase)
    (by simp [vatRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
    (by simp [storageTypeAt?, contract, storageDecls, addrSt])
    (by simp [config, storageLayout, solidityStorageBackend, storageLayoutRaw])

theorem assign_gemJoinCtorIlkStorage (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (locals : Store) (ilk : UInt256) (hbase : locals.get? "ilk" = none) :
    assignStorageRef? config { contract := contract, locals := locals }
      (evm₀.setStorage s) .storage ilkRef
      (.fixedBytes bytes32Width (EVM.Word.toBytesBE ilk)) =
        .ok ({ contract := contract, locals := locals },
          evm₀.setStorage (gemJoinCtorIlkSlots s ilk)) :=
  assign_gemJoinCtorBytes32Storage hex s locals ilkRef { base := "ilk", steps := [] } ⟨2⟩ ilk
    (by simpa [ilkRef] using hbase)
    (by simp [ilkRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
    (by simp [storageTypeAt?, contract, storageDecls, bytes32St])
    (by simp [config, storageLayout, solidityStorageBackend, storageLayoutRaw])

theorem assign_gemJoinCtorGemStorage (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (locals : Store) (gem : AccountAddress) (hbase : locals.get? "gem" = none) :
    assignStorageRef? config { contract := contract, locals := locals }
      (evm₀.setStorage s) .storage gemRef (.address gem) =
        .ok ({ contract := contract, locals := locals },
          evm₀.setStorage (gemJoinCtorGemSlots s gem)) :=
  assign_gemJoinCtorAddressStorage hex s locals gemRef { base := "gem", steps := [] } ⟨3⟩ gem
    (by simpa [gemRef] using hbase)
    (by simp [gemRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
    (by simp [storageTypeAt?, contract, storageDecls, addrSt])
    (by simp [config, storageLayout, solidityStorageBackend, storageLayoutRaw])

/-- The `dec = decimalsRet` store runs on the state returned by the `decimals()` call, whose
account map is opaque; it stays on the plain state. -/
theorem assign_gemJoinCtorDecStorage (evm : EVM.State) (locals : Store)
    (dec : UInt256) (hbase : locals.get? "dec" = none) :
    assignStorageRef? config { contract := contract, locals := locals } evm
      .storage decRef (.int (Int.ofNat dec.toNat)) =
        .ok ({ contract := contract, locals := locals }, gemJoinCtorAfterDecState evm dec) := by
  apply assignStorageRef_storage_scalar (hbackend := rfl)
      (ty := uint256St)
      (er := { base := "dec", steps := [] })
      (loc := wordLoc ⟨4⟩) (hleaf := by first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
      (hbase := by simpa [decRef] using hbase)
      (her := by simp [decRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
      (hty := by simp [storageTypeAt?, contract, storageDecls, uint256St])
      (hloc := by simp [config, storageLayout, solidityStorageBackend, storageLayoutRaw])
  exact storageLocStore_plain (storageLocStore_uint256 evm.storage ⟨4⟩ dec)

end Stele

theorem evalExpr_gemJoinCtorGemCodeGuard_true (evm : EVM.State)
    (vat : AccountAddress) (ilk : UInt256) (gem : AccountAddress)
    (hcode :
      0 < (EVM.Word.ofNat
        ((evm.lookupAccount (EVM.address gem)).option 0 (fun acc => acc.code.size))).toNat) :
    evalExpr? config { contract := contract, locals := gemJoinCtorLocals vat ilk gem } evm
      (.binary .gt (.extCodeSize (.var "gem_")) (.intLit 0)) = .ok (.bool true) := by
  simp only [evalExpr?]
  rw [show (gemJoinCtorLocals vat ilk gem).get? "gem_" = some (.address gem) by
    unfold gemJoinCtorLocals
    rw [store_get_self]]
  unfold EvalResult.ofOption
  simp only [EvalResult.bind, bind, pure, evalBinaryOp?]
  change EvalResult.ok
      (Value.bool (decide (Int.ofNat
        (EVM.Word.ofNat
          (Option.option 0 (fun acc => acc.code.size) (State.lookupAccount evm gem))).toNat >
            0))) =
    EvalResult.ok (Value.bool true)
  have hcode' :
      0 < (EVM.Word.ofNat
        (Option.option 0 (fun acc => acc.code.size) (State.lookupAccount evm gem))).toNat := by
    simpa [eVM_address_id gem] using hcode
  have hgt : Int.ofNat
      (EVM.Word.ofNat
        (Option.option 0 (fun acc => acc.code.size) (State.lookupAccount evm gem))).toNat >
        0 := by
    simpa [gt_iff_lt] using Int.natCast_pos.mpr hcode'
  rw [show decide (Int.ofNat
      (EVM.Word.ofNat
        (Option.option 0 (fun acc => acc.code.size) (State.lookupAccount evm gem))).toNat >
        0) = true from decide_eq_true hgt]

theorem evalExpr_gemJoinCtorGemCodeGuard_false (evm : EVM.State)
    (vat : AccountAddress) (ilk : UInt256) (gem : AccountAddress)
    (hcode :
      ¬ 0 < (EVM.Word.ofNat
        ((evm.lookupAccount (EVM.address gem)).option 0 (fun acc => acc.code.size))).toNat) :
    evalExpr? config { contract := contract, locals := gemJoinCtorLocals vat ilk gem } evm
      (.binary .gt (.extCodeSize (.var "gem_")) (.intLit 0)) = .ok (.bool false) := by
  simp only [evalExpr?]
  rw [show (gemJoinCtorLocals vat ilk gem).get? "gem_" = some (.address gem) by
    unfold gemJoinCtorLocals
    rw [store_get_self]]
  unfold EvalResult.ofOption
  simp only [EvalResult.bind, bind, pure, evalBinaryOp?]
  change EvalResult.ok
      (Value.bool (decide (Int.ofNat
        (EVM.Word.ofNat
          (Option.option 0 (fun acc => acc.code.size) (State.lookupAccount evm gem))).toNat >
            0))) =
    EvalResult.ok (Value.bool false)
  have hcode' :
      ¬ 0 < (EVM.Word.ofNat
        (Option.option 0 (fun acc => acc.code.size) (State.lookupAccount evm gem))).toNat := by
    simpa [eVM_address_id gem] using hcode
  have hnot : ¬ Int.ofNat
      (EVM.Word.ofNat
        (Option.option 0 (fun acc => acc.code.size) (State.lookupAccount evm gem))).toNat >
        0 := by
    intro hgt
    apply hcode'
    exact Int.natCast_pos.mp (by simpa [gt_iff_lt] using hgt)
  rw [show decide (Int.ofNat
      (EVM.Word.ofNat
        (Option.option 0 (fun acc => acc.code.size) (State.lookupAccount evm gem))).toNat >
        0) = false from decide_eq_false hnot]

theorem evalExprs_gemJoinCtorDecimalsArgs (evm : EVM.State) (vat : AccountAddress)
    (ilk : UInt256) (gem : AccountAddress) :
    evalExprs? config { contract := contract, locals := gemJoinCtorLocals vat ilk gem } evm [] =
      .ok [] := by
  rfl

section Stele

variable {evm₀ : EVM.State}

theorem gemJoinCtorBodySuccess
    (hex : CodeOwnerExists evm₀) (s : SlotMap) (vat : AccountAddress) (ilk : UInt256)
    (gem : AccountAddress)
    {evmDecimals : EVM.State} {outDecimals : ByteArray} {dec : UInt256}
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (hgemCode :
      0 < UInt256.toNat (EVM.Word.ofNat
        (Option.option 0 (fun acc => acc.code.size)
          (State.lookupAccount (gemJoinCtorPreCallState evm₀ s vat ilk gem)
            (EVM.address gem)))))
    (hcallDecimals :
      typedCallViaEVM config (gemJoinCtorPreCallState evm₀ s vat ilk gem)
        (EVM.address gem) "decimals" 0 [] (true, evmDecimals, outDecimals) false)
    (hdecDecimals : config.externalABI.decode? "decimals" outDecimals =
      some [.int (Int.ofNat dec.toNat)])
    (hperm : evm₀.executionEnv.perm = true) :
    ExecBlock config { contract := contract, locals := gemJoinCtorLocals vat ilk gem }
      (evm₀.setStorage s) constructorDecl.body
      (.ok { contract := contract,
             locals := (gemJoinCtorLocals vat ilk gem).insert "decimalsRet"
               (.int (Int.ofNat dec.toNat)) }
        (gemJoinCtorAfterDecState evmDecimals dec)) := by
  have hpS : ∀ s' : SlotMap, (evm₀.setStorage s').executionEnv.perm = true :=
    fun s' => by simpa using hperm
  let locals := gemJoinCtorLocals vat ilk gem
  have hassignWards := assign_gemJoinCtorWardsCaller hex s (locals := locals)
    (by simp [locals, gemJoinCtorLocals])
  have hassignLive := assign_gemJoinCtorLiveStorage hex
    (gemJoinCtorWardsSlots s evm₀.executionEnv) locals (by simp [locals, gemJoinCtorLocals])
  have hassignVat := assign_gemJoinCtorVatStorage hex
    (gemJoinCtorLiveSlots (gemJoinCtorWardsSlots s evm₀.executionEnv)) locals vat
    (by simp [locals, gemJoinCtorLocals])
  have hassignIlk := assign_gemJoinCtorIlkStorage hex
    (gemJoinCtorVatSlots (gemJoinCtorLiveSlots (gemJoinCtorWardsSlots s evm₀.executionEnv)) vat)
    locals ilk (by simp [locals, gemJoinCtorLocals])
  have hassignGem := assign_gemJoinCtorGemStorage hex
    (gemJoinCtorIlkSlots
      (gemJoinCtorVatSlots (gemJoinCtorLiveSlots (gemJoinCtorWardsSlots s evm₀.executionEnv)) vat)
      ilk) locals gem (by simp [locals, gemJoinCtorLocals])
  have hgem :
      evalExpr? config { contract := contract, locals := locals }
        (gemJoinCtorPreCallState evm₀ s vat ilk gem) (.var "gem_") = .ok (.address gem) := by
    simpa [locals] using
      evalExpr_gemJoinCtorLocalGem (evm := gemJoinCtorPreCallState evm₀ s vat ilk gem) vat ilk gem
  have hgemGuard :
      evalExpr? config { contract := contract, locals := locals }
        (gemJoinCtorPreCallState evm₀ s vat ilk gem)
        (.binary .gt (.extCodeSize (.var "gem_")) (.intLit 0)) = .ok (.bool true) := by
    simpa [locals] using
      evalExpr_gemJoinCtorGemCodeGuard_true (gemJoinCtorPreCallState evm₀ s vat ilk gem)
        vat ilk gem hgemCode
  have hdecimalArgs :
      evalExprs? config { contract := contract, locals := locals }
        (gemJoinCtorPreCallState evm₀ s vat ilk gem) [] = .ok [] :=
    evalExprs_gemJoinCtorDecimalsArgs _ vat ilk gem
  have hdecimalStmt :
      ExecStmt config { contract := contract, locals := locals }
        (gemJoinCtorPreCallState evm₀ s vat ilk gem)
        (.externalCall (.var "gem_") "decimals" (.intLit 0) [] "decimalsRet" (perm := false))
        (.ok { contract := contract,
               locals := locals.insert "decimalsRet" (.int (Int.ofNat dec.toNat)) }
          evmDecimals) := by
    simpa [collapseReturns] using
      ExecStmt.externalCallSuccess (hperm := Or.inl rfl) hgem (by simp [evalExpr?, pure])
        hdecimalArgs hcallDecimals hdecDecimals
  have hassignDec := assign_gemJoinCtorDecStorage evmDecimals
    (locals.insert "decimalsRet" (.int (Int.ofNat dec.toNat))) dec
    (by simp [locals, gemJoinCtorLocals])
  simp only [constructorDecl, nonpayable, checkedExternalCallStmts, List.cons_append,
    List.nil_append]
  refine ExecBlock.consNormal (ExecStmt.requireTrue ?_) ?_
  · exact evalCallvalueEq_true (by simpa using hwv)
  refine ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (hpS s)) (by simp [evalExpr?, pure]) hassignWards) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (hpS _)) (by rw [evalExpr?]; rfl) hassignLive) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (hpS _)) ?_ hassignVat) ?_
  · simpa [locals] using evalExpr_gemJoinCtorLocalVat (evm := evm₀.setStorage _) vat ilk gem
  refine ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (hpS _)) ?_ hassignIlk) ?_
  · simpa [locals] using evalExpr_gemJoinCtorLocalIlk (evm := evm₀.setStorage _) vat ilk gem
  refine ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (hpS _)) ?_ hassignGem) ?_
  · simpa [locals] using evalExpr_gemJoinCtorLocalGem (evm := evm₀.setStorage _) vat ilk gem
  refine ExecBlock.consNormal (ExecStmt.requireTrue hgemGuard) ?_
  refine ExecBlock.consNormal hdecimalStmt ?_
  exact ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by
        rw [typedCallViaEVM_executionEnv_eq hcallDecimals]; exact hpS _))
      (by
        simpa [locals] using
          evalExpr_gemJoinCtorDecimalsRet (evm := evmDecimals) vat ilk dec gem)
      hassignDec)
    ExecBlock.nil

theorem gemJoinCtorBodyNoCodeReverts
    (hex : CodeOwnerExists evm₀) (s : SlotMap) (vat : AccountAddress) (ilk : UInt256)
    (gem : AccountAddress)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (hgemCode :
      UInt256.toNat (EVM.Word.ofNat
        (Option.option 0 (fun acc => acc.code.size)
          (State.lookupAccount (gemJoinCtorPreCallState evm₀ s vat ilk gem)
            (EVM.address gem)))) = 0)
    (hperm : evm₀.executionEnv.perm = true) :
    ExecBlock config { contract := contract, locals := gemJoinCtorLocals vat ilk gem }
      (evm₀.setStorage s) constructorDecl.body .reverted := by
  have hpS : ∀ s' : SlotMap, (evm₀.setStorage s').executionEnv.perm = true :=
    fun s' => by simpa using hperm
  let locals := gemJoinCtorLocals vat ilk gem
  have hassignWards := assign_gemJoinCtorWardsCaller hex s (locals := locals)
    (by simp [locals, gemJoinCtorLocals])
  have hassignLive := assign_gemJoinCtorLiveStorage hex
    (gemJoinCtorWardsSlots s evm₀.executionEnv) locals (by simp [locals, gemJoinCtorLocals])
  have hassignVat := assign_gemJoinCtorVatStorage hex
    (gemJoinCtorLiveSlots (gemJoinCtorWardsSlots s evm₀.executionEnv)) locals vat
    (by simp [locals, gemJoinCtorLocals])
  have hassignIlk := assign_gemJoinCtorIlkStorage hex
    (gemJoinCtorVatSlots (gemJoinCtorLiveSlots (gemJoinCtorWardsSlots s evm₀.executionEnv)) vat)
    locals ilk (by simp [locals, gemJoinCtorLocals])
  have hassignGem := assign_gemJoinCtorGemStorage hex
    (gemJoinCtorIlkSlots
      (gemJoinCtorVatSlots (gemJoinCtorLiveSlots (gemJoinCtorWardsSlots s evm₀.executionEnv)) vat)
      ilk) locals gem (by simp [locals, gemJoinCtorLocals])
  have hgem :
      evalExpr? config { contract := contract, locals := locals }
        (gemJoinCtorPreCallState evm₀ s vat ilk gem) (.var "gem_") = .ok (.address gem) := by
    simpa [locals] using
      evalExpr_gemJoinCtorLocalGem (evm := gemJoinCtorPreCallState evm₀ s vat ilk gem) vat ilk gem
  have hgemGuard :
      evalExpr? config { contract := contract, locals := locals }
        (gemJoinCtorPreCallState evm₀ s vat ilk gem)
        (.binary .gt (.extCodeSize (.var "gem_")) (.intLit 0)) = .ok (.bool false) := by
    have hno :
        ¬ 0 < UInt256.toNat (EVM.Word.ofNat
          (Option.option 0 (fun acc => acc.code.size)
            (State.lookupAccount (gemJoinCtorPreCallState evm₀ s vat ilk gem)
              (EVM.address gem)))) := by
      intro hpos
      omega
    simpa [locals] using
      evalExpr_gemJoinCtorGemCodeGuard_false (gemJoinCtorPreCallState evm₀ s vat ilk gem)
        vat ilk gem hno
  simp only [constructorDecl, nonpayable, checkedExternalCallStmts, List.cons_append,
    List.nil_append]
  refine ExecBlock.consNormal (ExecStmt.requireTrue ?_) ?_
  · exact evalCallvalueEq_true (by simpa using hwv)
  refine ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (hpS s)) (by simp [evalExpr?, pure]) hassignWards) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (hpS _)) (by rw [evalExpr?]; rfl) hassignLive) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (hpS _)) ?_ hassignVat) ?_
  · simpa [locals] using evalExpr_gemJoinCtorLocalVat (evm := evm₀.setStorage _) vat ilk gem
  refine ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (hpS _)) ?_ hassignIlk) ?_
  · simpa [locals] using evalExpr_gemJoinCtorLocalIlk (evm := evm₀.setStorage _) vat ilk gem
  refine ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (hpS _)) ?_ hassignGem) ?_
  · simpa [locals] using evalExpr_gemJoinCtorLocalGem (evm := evm₀.setStorage _) vat ilk gem
  exact ExecBlock.consRevert (ExecStmt.requireFalse hgemGuard)

theorem gemJoinCtorBodyDecimalsFailureReverts
    (hex : CodeOwnerExists evm₀) (s : SlotMap) (vat : AccountAddress) (ilk : UInt256)
    (gem : AccountAddress)
    {evmDecimals : EVM.State} {outDecimals : ByteArray}
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (hgemCode :
      0 < UInt256.toNat (EVM.Word.ofNat
        (Option.option 0 (fun acc => acc.code.size)
          (State.lookupAccount (gemJoinCtorPreCallState evm₀ s vat ilk gem)
            (EVM.address gem)))))
    (hcallDecimals :
      typedCallViaEVM config (gemJoinCtorPreCallState evm₀ s vat ilk gem)
        (EVM.address gem) "decimals" 0 [] (false, evmDecimals, outDecimals) false)
    (hperm : evm₀.executionEnv.perm = true) :
    ExecBlock config { contract := contract, locals := gemJoinCtorLocals vat ilk gem }
      (evm₀.setStorage s) constructorDecl.body .reverted := by
  have hpS : ∀ s' : SlotMap, (evm₀.setStorage s').executionEnv.perm = true :=
    fun s' => by simpa using hperm
  let locals := gemJoinCtorLocals vat ilk gem
  have hassignWards := assign_gemJoinCtorWardsCaller hex s (locals := locals)
    (by simp [locals, gemJoinCtorLocals])
  have hassignLive := assign_gemJoinCtorLiveStorage hex
    (gemJoinCtorWardsSlots s evm₀.executionEnv) locals (by simp [locals, gemJoinCtorLocals])
  have hassignVat := assign_gemJoinCtorVatStorage hex
    (gemJoinCtorLiveSlots (gemJoinCtorWardsSlots s evm₀.executionEnv)) locals vat
    (by simp [locals, gemJoinCtorLocals])
  have hassignIlk := assign_gemJoinCtorIlkStorage hex
    (gemJoinCtorVatSlots (gemJoinCtorLiveSlots (gemJoinCtorWardsSlots s evm₀.executionEnv)) vat)
    locals ilk (by simp [locals, gemJoinCtorLocals])
  have hassignGem := assign_gemJoinCtorGemStorage hex
    (gemJoinCtorIlkSlots
      (gemJoinCtorVatSlots (gemJoinCtorLiveSlots (gemJoinCtorWardsSlots s evm₀.executionEnv)) vat)
      ilk) locals gem (by simp [locals, gemJoinCtorLocals])
  have hgem :
      evalExpr? config { contract := contract, locals := locals }
        (gemJoinCtorPreCallState evm₀ s vat ilk gem) (.var "gem_") = .ok (.address gem) := by
    simpa [locals] using
      evalExpr_gemJoinCtorLocalGem (evm := gemJoinCtorPreCallState evm₀ s vat ilk gem) vat ilk gem
  have hgemGuard :
      evalExpr? config { contract := contract, locals := locals }
        (gemJoinCtorPreCallState evm₀ s vat ilk gem)
        (.binary .gt (.extCodeSize (.var "gem_")) (.intLit 0)) = .ok (.bool true) := by
    simpa [locals] using
      evalExpr_gemJoinCtorGemCodeGuard_true (gemJoinCtorPreCallState evm₀ s vat ilk gem)
        vat ilk gem hgemCode
  have hdecimalArgs :
      evalExprs? config { contract := contract, locals := locals }
        (gemJoinCtorPreCallState evm₀ s vat ilk gem) [] = .ok [] :=
    evalExprs_gemJoinCtorDecimalsArgs _ vat ilk gem
  simp only [constructorDecl, nonpayable, checkedExternalCallStmts, List.cons_append,
    List.nil_append]
  refine ExecBlock.consNormal (ExecStmt.requireTrue ?_) ?_
  · exact evalCallvalueEq_true (by simpa using hwv)
  refine ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (hpS s)) (by simp [evalExpr?, pure]) hassignWards) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (hpS _)) (by rw [evalExpr?]; rfl) hassignLive) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (hpS _)) ?_ hassignVat) ?_
  · simpa [locals] using evalExpr_gemJoinCtorLocalVat (evm := evm₀.setStorage _) vat ilk gem
  refine ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (hpS _)) ?_ hassignIlk) ?_
  · simpa [locals] using evalExpr_gemJoinCtorLocalIlk (evm := evm₀.setStorage _) vat ilk gem
  refine ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (hpS _)) ?_ hassignGem) ?_
  · simpa [locals] using evalExpr_gemJoinCtorLocalGem (evm := evm₀.setStorage _) vat ilk gem
  refine ExecBlock.consNormal (ExecStmt.requireTrue hgemGuard) ?_
  exact ExecBlock.consRevert
    (ExecStmt.externalCallFailure (hperm := Or.inl rfl) hgem (by simp [evalExpr?, pure])
      hdecimalArgs hcallDecimals)

theorem gemJoinCtorBodyDecimalsDecodeReverts
    (hex : CodeOwnerExists evm₀) (s : SlotMap) (vat : AccountAddress) (ilk : UInt256)
    (gem : AccountAddress)
    {evmDecimals : EVM.State} {outDecimals : ByteArray}
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (hgemCode :
      0 < UInt256.toNat (EVM.Word.ofNat
        (Option.option 0 (fun acc => acc.code.size)
          (State.lookupAccount (gemJoinCtorPreCallState evm₀ s vat ilk gem)
            (EVM.address gem)))))
    (hcallDecimals :
      typedCallViaEVM config (gemJoinCtorPreCallState evm₀ s vat ilk gem)
        (EVM.address gem) "decimals" 0 [] (true, evmDecimals, outDecimals) false)
    (hdecDecimals : config.externalABI.decode? "decimals" outDecimals = none)
    (hperm : evm₀.executionEnv.perm = true) :
    ExecBlock config { contract := contract, locals := gemJoinCtorLocals vat ilk gem }
      (evm₀.setStorage s) constructorDecl.body .reverted := by
  have hpS : ∀ s' : SlotMap, (evm₀.setStorage s').executionEnv.perm = true :=
    fun s' => by simpa using hperm
  let locals := gemJoinCtorLocals vat ilk gem
  have hassignWards := assign_gemJoinCtorWardsCaller hex s (locals := locals)
    (by simp [locals, gemJoinCtorLocals])
  have hassignLive := assign_gemJoinCtorLiveStorage hex
    (gemJoinCtorWardsSlots s evm₀.executionEnv) locals (by simp [locals, gemJoinCtorLocals])
  have hassignVat := assign_gemJoinCtorVatStorage hex
    (gemJoinCtorLiveSlots (gemJoinCtorWardsSlots s evm₀.executionEnv)) locals vat
    (by simp [locals, gemJoinCtorLocals])
  have hassignIlk := assign_gemJoinCtorIlkStorage hex
    (gemJoinCtorVatSlots (gemJoinCtorLiveSlots (gemJoinCtorWardsSlots s evm₀.executionEnv)) vat)
    locals ilk (by simp [locals, gemJoinCtorLocals])
  have hassignGem := assign_gemJoinCtorGemStorage hex
    (gemJoinCtorIlkSlots
      (gemJoinCtorVatSlots (gemJoinCtorLiveSlots (gemJoinCtorWardsSlots s evm₀.executionEnv)) vat)
      ilk) locals gem (by simp [locals, gemJoinCtorLocals])
  have hgem :
      evalExpr? config { contract := contract, locals := locals }
        (gemJoinCtorPreCallState evm₀ s vat ilk gem) (.var "gem_") = .ok (.address gem) := by
    simpa [locals] using
      evalExpr_gemJoinCtorLocalGem (evm := gemJoinCtorPreCallState evm₀ s vat ilk gem) vat ilk gem
  have hgemGuard :
      evalExpr? config { contract := contract, locals := locals }
        (gemJoinCtorPreCallState evm₀ s vat ilk gem)
        (.binary .gt (.extCodeSize (.var "gem_")) (.intLit 0)) = .ok (.bool true) := by
    simpa [locals] using
      evalExpr_gemJoinCtorGemCodeGuard_true (gemJoinCtorPreCallState evm₀ s vat ilk gem)
        vat ilk gem hgemCode
  have hdecimalArgs :
      evalExprs? config { contract := contract, locals := locals }
        (gemJoinCtorPreCallState evm₀ s vat ilk gem) [] = .ok [] :=
    evalExprs_gemJoinCtorDecimalsArgs _ vat ilk gem
  simp only [constructorDecl, nonpayable, checkedExternalCallStmts, List.cons_append,
    List.nil_append]
  refine ExecBlock.consNormal (ExecStmt.requireTrue ?_) ?_
  · exact evalCallvalueEq_true (by simpa using hwv)
  refine ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (hpS s)) (by simp [evalExpr?, pure]) hassignWards) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (hpS _)) (by rw [evalExpr?]; rfl) hassignLive) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (hpS _)) ?_ hassignVat) ?_
  · simpa [locals] using evalExpr_gemJoinCtorLocalVat (evm := evm₀.setStorage _) vat ilk gem
  refine ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (hpS _)) ?_ hassignIlk) ?_
  · simpa [locals] using evalExpr_gemJoinCtorLocalIlk (evm := evm₀.setStorage _) vat ilk gem
  refine ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (hpS _)) ?_ hassignGem) ?_
  · simpa [locals] using evalExpr_gemJoinCtorLocalGem (evm := evm₀.setStorage _) vat ilk gem
  refine ExecBlock.consNormal (ExecStmt.requireTrue hgemGuard) ?_
  exact ExecBlock.consRevert
    (ExecStmt.externalCallReturnDecodeRevert (hperm := Or.inl rfl) hgem (by simp [evalExpr?, pure])
      hdecimalArgs hcallDecimals hdecDecimals)

end Stele

theorem gemJoinSteleCtorExecSuccess
    {σ : AccountMap} {σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv}
    {g : UInt256} {acc : Account} (hacc : σ.get? I.codeOwner = some acc)
    (vat : AccountAddress) (ilk : UInt256) (gem : AccountAddress)
    {evmDecimals : EVM.State} {outDecimals : ByteArray} {dec : UInt256}
    (hwv : I.weiValue = ⟨0⟩)
    (hgemCode :
      0 < UInt256.toNat (EVM.Word.ofNat
        (Option.option 0 (fun acc => acc.code.size)
          (State.lookupAccount
            (gemJoinCtorPreCallState (initState σ σ₀ (Sat256.ofUInt256 g) A I) acc.storage
              vat ilk gem)
            (EVM.address gem)))))
    (hcallDecimals :
      typedCallViaEVM config
        (gemJoinCtorPreCallState (initState σ σ₀ (Sat256.ofUInt256 g) A I) acc.storage
          vat ilk gem)
        (EVM.address gem) "decimals" 0 [] (true, evmDecimals, outDecimals) false)
    (hdecDecimals : config.externalABI.decode? "decimals" outDecimals =
      some [.int (Int.ofNat dec.toNat)])
    (hperm : I.perm = true) :
    steleCtorExec config contract
      [.address vat, .fixedBytes bytes32Width (EVM.Word.toBytesBE ilk), .address gem]
      σ σ₀ g A I
      (.returned { contract := contract,
                   locals := (gemJoinCtorLocals vat ilk gem).insert "decimalsRet"
                     (.int (Int.ofNat dec.toNat)) }
        (gemJoinCtorAfterDecState evmDecimals dec) none) := by
  have hex := codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hbody := gemJoinCtorBodySuccess hex acc.storage vat ilk gem hwv hgemCode hcallDecimals
    hdecDecimals hperm
  rw [setStorage_initState_self hacc] at hbody
  refine steleCtorExec.intro
    (evmState := initState σ σ₀
      (Sat256.ofUInt256 g) A I)
    (argsStore := gemJoinCtorLocals vat ilk gem) ?_ ?_ ?_ ?_
  · rfl
  · rfl
  · rfl
  · exact ExecFuncBody.execBlockOK hbody

theorem gemJoinSteleCtorExecReverts_noCode
    {σ : AccountMap} {σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv}
    {g : UInt256} {acc : Account} (hacc : σ.get? I.codeOwner = some acc)
    (vat : AccountAddress) (ilk : UInt256) (gem : AccountAddress)
    (hwv : I.weiValue = ⟨0⟩)
    (hgemCode :
      UInt256.toNat (EVM.Word.ofNat
        (Option.option 0 (fun acc => acc.code.size)
          (State.lookupAccount
            (gemJoinCtorPreCallState (initState σ σ₀ (Sat256.ofUInt256 g) A I) acc.storage
              vat ilk gem)
            (EVM.address gem)))) = 0)
    (hperm : I.perm = true) :
    steleCtorExec config contract
      [.address vat, .fixedBytes bytes32Width (EVM.Word.toBytesBE ilk), .address gem]
      σ σ₀ g A I .reverted := by
  have hex := codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hbody := gemJoinCtorBodyNoCodeReverts hex acc.storage vat ilk gem hwv hgemCode hperm
  rw [setStorage_initState_self hacc] at hbody
  refine steleCtorExec.intro
    (evmState := initState σ σ₀
      (Sat256.ofUInt256 g) A I)
    (argsStore := gemJoinCtorLocals vat ilk gem) ?_ ?_ ?_ ?_
  · rfl
  · rfl
  · rfl
  · exact ExecFuncBody.execBlockRevert hbody

theorem gemJoinSteleCtorExecReverts_decimalsFailure
    {σ : AccountMap} {σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv}
    {g : UInt256} {acc : Account} (hacc : σ.get? I.codeOwner = some acc)
    (vat : AccountAddress) (ilk : UInt256) (gem : AccountAddress)
    {evmDecimals : EVM.State} {outDecimals : ByteArray}
    (hwv : I.weiValue = ⟨0⟩)
    (hgemCode :
      0 < UInt256.toNat (EVM.Word.ofNat
        (Option.option 0 (fun acc => acc.code.size)
          (State.lookupAccount
            (gemJoinCtorPreCallState (initState σ σ₀ (Sat256.ofUInt256 g) A I) acc.storage
              vat ilk gem)
            (EVM.address gem)))))
    (hcallDecimals :
      typedCallViaEVM config
        (gemJoinCtorPreCallState (initState σ σ₀ (Sat256.ofUInt256 g) A I) acc.storage
          vat ilk gem)
        (EVM.address gem) "decimals" 0 [] (false, evmDecimals, outDecimals) false)
    (hperm : I.perm = true) :
    steleCtorExec config contract
      [.address vat, .fixedBytes bytes32Width (EVM.Word.toBytesBE ilk), .address gem]
      σ σ₀ g A I .reverted := by
  have hex := codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hbody := gemJoinCtorBodyDecimalsFailureReverts hex acc.storage vat ilk gem hwv hgemCode hcallDecimals hperm
  rw [setStorage_initState_self hacc] at hbody
  refine steleCtorExec.intro
    (evmState := initState σ σ₀
      (Sat256.ofUInt256 g) A I)
    (argsStore := gemJoinCtorLocals vat ilk gem) ?_ ?_ ?_ ?_
  · rfl
  · rfl
  · rfl
  · exact ExecFuncBody.execBlockRevert hbody

theorem gemJoinSteleCtorExecReverts_decimalsDecode
    {σ : AccountMap} {σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv}
    {g : UInt256} {acc : Account} (hacc : σ.get? I.codeOwner = some acc)
    (vat : AccountAddress) (ilk : UInt256) (gem : AccountAddress)
    {evmDecimals : EVM.State} {outDecimals : ByteArray}
    (hwv : I.weiValue = ⟨0⟩)
    (hgemCode :
      0 < UInt256.toNat (EVM.Word.ofNat
        (Option.option 0 (fun acc => acc.code.size)
          (State.lookupAccount
            (gemJoinCtorPreCallState (initState σ σ₀ (Sat256.ofUInt256 g) A I) acc.storage
              vat ilk gem)
            (EVM.address gem)))))
    (hcallDecimals :
      typedCallViaEVM config
        (gemJoinCtorPreCallState (initState σ σ₀ (Sat256.ofUInt256 g) A I) acc.storage
          vat ilk gem)
        (EVM.address gem) "decimals" 0 [] (true, evmDecimals, outDecimals) false)
    (hdecDecimals : config.externalABI.decode? "decimals" outDecimals = none)
    (hperm : I.perm = true) :
    steleCtorExec config contract
      [.address vat, .fixedBytes bytes32Width (EVM.Word.toBytesBE ilk), .address gem]
      σ σ₀ g A I .reverted := by
  have hex := codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hbody := gemJoinCtorBodyDecimalsDecodeReverts hex acc.storage vat ilk gem hwv hgemCode hcallDecimals hdecDecimals hperm
  rw [setStorage_initState_self hacc] at hbody
  refine steleCtorExec.intro
    (evmState := initState σ σ₀
      (Sat256.ofUInt256 g) A I)
    (argsStore := gemJoinCtorLocals vat ilk gem) ?_ ?_ ?_ ?_
  · rfl
  · rfl
  · rfl
  · exact ExecFuncBody.execBlockRevert hbody

theorem gemJoinSteleCtorExecReverts_nonpayable
    {σ : AccountMap} {σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv}
    {g : UInt256} (vat : AccountAddress) (ilk : UInt256) (gem : AccountAddress)
    (hwv : I.weiValue ≠ ⟨0⟩) :
    steleCtorExec config contract
      [.address vat, .fixedBytes bytes32Width (EVM.Word.toBytesBE ilk), .address gem]
      σ σ₀ g A I .reverted := by
  refine steleCtorExec.intro
    (evmState := initState σ σ₀
      (Sat256.ofUInt256 g) A I)
    (argsStore := gemJoinCtorLocals vat ilk gem)
    ?_ rfl ?_ ?_
  · rfl
  · rfl
  · simpa [ExecTransitionBody, contract, constructorDecl, nonpayable] using
      bodyReverts_nonPayable (cfg := config) (contract := contract)
        (evm := initState σ σ₀
          (Sat256.ofUInt256 g) A I)
        (locals := gemJoinCtorLocals vat ilk gem) hwv

end Benchmarks.Dss.GemJoin
