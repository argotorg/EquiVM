import Reasoning.Storage
import Reasoning.WordArithmetic
import Benchmarks.Dss.Flipper.KickTail

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Benchmarks.Dss.Flipper

/-! ## Body-level refinement for `kick(address,address,uint256,uint256,uint256)` -/


/-- One plain slot write to the executing account, described on the account map. -/
theorem setStorage_store_step {evm evm' : EVM.State} {σ' : AccountMap} {I : ExecutionEnv}
    (hmap : evm.accountMap = σ') (henv : evm.executionEnv = I) (k v : UInt256)
    (h : evm' = evm.setStorage (evm.storage.store k v)) :
    evm'.accountMap = sstoreAccountMap I.codeOwner σ' k v ∧ evm'.executionEnv = I := by
  subst h
  exact ⟨by rw [setStorage_storage_store_accountMap, hmap, henv], by simp [henv]⟩

theorem load_storage_eq_solcSlotWordAt {evm : EVM.State} {σ' : AccountMap} {I : ExecutionEnv}
    (hmap : evm.accountMap = σ') (henv : evm.executionEnv = I) (k : UInt256) :
    evm.storage.load k = solcSlotWordAt k σ' I := by
  rw [storage_load_eq_solcSlotWord, hmap, henv]
  rfl

theorem kickGuy_maps {σ : AccountMap} {I : ExecutionEnv}
    {evm0 evmKicks evmBid evmLot evmGuy : EVM.State}
    (m0 : evm0.accountMap = σ) (e0 : evm0.executionEnv = I)
    (hK : evmKicks = evm0.setStorage
      (evm0.storage.store ⟨6⟩ (kickIdWord σ I)))
    (hB : evmBid = evmKicks.setStorage
      (evmKicks.storage.store (bidBaseOfWord (kickIdWord σ I)) (kickBid I)))
    (hL : evmLot = evmBid.setStorage
      (evmBid.storage.store (bidSlotOfWord (kickIdWord σ I) ⟨1⟩) (kickLot I)))
    (hG : evmGuy = evmLot.setStorage
      (evmLot.storage.store (bidPackedSlotOfWord (kickIdWord σ I))
        (setAddressOffset0Word
          (evmLot.storage.load (bidPackedSlotOfWord (kickIdWord σ I)))
          (solcSourceWord I)))) :
    evmGuy.accountMap = kickAfterGuyMap σ I ∧ evmGuy.executionEnv = I := by
  obtain ⟨m1, e1⟩ := setStorage_store_step m0 e0 _ _ hK
  obtain ⟨m2, e2⟩ := setStorage_store_step m1 e1 _ _ hB
  obtain ⟨m3, e3⟩ := setStorage_store_step m2 e2 _ _ hL
  obtain ⟨m4, e4⟩ := setStorage_store_step m3 e3 _ _ hG
  rw [load_storage_eq_solcSlotWordAt m3 e3] at m4
  exact ⟨m4, e4⟩

private theorem flipperKickSourceTabState_eq {σ σ₀ A I} {g : UInt256} :
    let evm0 := initState σ σ₀ (Sat256.ofUInt256 g) A I
    let evmKicks := evm0.setStorage (evm0.storage.store ⟨6⟩ (kickIdWord σ I))
    let evmBid := evmKicks.setStorage (evmKicks.storage.store (bidBaseOfWord (kickIdWord σ I)) (kickBid I))
    let evmLot := evmBid.setStorage (evmBid.storage.store (bidSlotOfWord (kickIdWord σ I) ⟨1⟩) (kickLot I))
    let evmGuy := evmLot.setStorage (evmLot.storage.store (bidPackedSlotOfWord (kickIdWord σ I)) (setAddressOffset0Word
        (evmLot.storage.load (bidPackedSlotOfWord (kickIdWord σ I)))
        (solcSourceWord I)))
    let evmEnd := evmGuy.setStorage (evmGuy.storage.store (bidPackedSlotOfWord (kickIdWord σ I)) (setUint48Offset26Word
        (evmGuy.storage.load (bidPackedSlotOfWord (kickIdWord σ I)))
        (kickEndNewWord (kickAfterGuyMap σ I) I)))
    let evmUsr := evmEnd.setStorage (evmEnd.storage.store (bidSlotOfWord (kickIdWord σ I) ⟨3⟩) (setAddressOffset0Word
        (evmEnd.storage.load (bidSlotOfWord (kickIdWord σ I) ⟨3⟩))
        (kickUsrKey I)))
    let evmGal := evmUsr.setStorage (evmUsr.storage.store (bidSlotOfWord (kickIdWord σ I) ⟨4⟩) (setAddressOffset0Word
        (evmUsr.storage.load (bidSlotOfWord (kickIdWord σ I) ⟨4⟩))
        (kickGalKey I)))
    let evmTab := evmGal.setStorage (evmGal.storage.store (bidSlotOfWord (kickIdWord σ I) ⟨5⟩) (kickTab I))
    evmTab = { evm0 with accountMap := kickAfterTabMap σ I } := by
  intro evm0 evmKicks evmBid evmLot evmGuy evmEnd evmUsr evmGal evmTab
  apply evmState_ext
  · have m0 : evm0.accountMap = σ := rfl
    have e0 : evm0.executionEnv = I := rfl
    obtain ⟨m1, e1⟩ := setStorage_store_step m0 e0 _ _ (evm' := evmKicks) rfl
    obtain ⟨m2, e2⟩ := setStorage_store_step m1 e1 _ _ (evm' := evmBid) rfl
    obtain ⟨m3, e3⟩ := setStorage_store_step m2 e2 _ _ (evm' := evmLot) rfl
    obtain ⟨m4, e4⟩ := setStorage_store_step m3 e3 _ _ (evm' := evmGuy) rfl
    rw [load_storage_eq_solcSlotWordAt m3 e3] at m4
    obtain ⟨m5, e5⟩ := setStorage_store_step m4 e4 _ _ (evm' := evmEnd) rfl
    rw [load_storage_eq_solcSlotWordAt m4 e4] at m5
    obtain ⟨m6, e6⟩ := setStorage_store_step m5 e5 _ _ (evm' := evmUsr) rfl
    rw [load_storage_eq_solcSlotWordAt m5 e5] at m6
    obtain ⟨m7, e7⟩ := setStorage_store_step m6 e6 _ _ (evm' := evmGal) rfl
    rw [load_storage_eq_solcSlotWordAt m6 e6] at m7
    obtain ⟨m8, e8⟩ := setStorage_store_step m7 e7 _ _ (evm' := evmTab) rfl
    exact m8
  · simp [evmTab, evmGal, evmUsr, evmEnd, evmGuy, evmLot, evmBid, evmKicks, evm0,
      setStorage_σ₀]
  · simp [evmTab, evmGal, evmUsr, evmEnd, evmGuy, evmLot, evmBid, evmKicks, evm0,
      setStorage_totalGasUsedInBlock]
  · simp [evmTab, evmGal, evmUsr, evmEnd, evmGuy, evmLot, evmBid, evmKicks, evm0,
      setStorage_transactionReceipts]
  · simp [evmTab, evmGal, evmUsr, evmEnd, evmGuy, evmLot, evmBid, evmKicks, evm0,
      setStorage_substate]
  · simp [evmTab, evmGal, evmUsr, evmEnd, evmGuy, evmLot, evmBid, evmKicks, evm0,
      setStorage_executionEnv]
  · simp [evmTab, evmGal, evmUsr, evmEnd, evmGuy, evmLot, evmBid, evmKicks, evm0,
      setStorage_machineState]

theorem kickUsrWord_eq_key (I : ExecutionEnv) :
    EVM.word (kickUsr I).val = kickUsrKey I := by
  simpa [kickUsr, kickUsrKey, keyValueToWord_address] using
    keyValueToWord_address_ofNat_mask (calldataWord I.calldata 4)

theorem kickGalWord_eq_key (I : ExecutionEnv) :
    EVM.word (kickGal I).val = kickGalKey I := by
  simpa [kickGal, kickGalKey, keyValueToWord_address] using
    keyValueToWord_address_ofNat_mask (calldataWord I.calldata 36)

theorem evalExpr_kickKicksLtMax_true {σ σ₀ A I} {g : Sat256}
    {locals : Store}
    (hkicks : locals.get? "kicks" = none)
    (hlt : (kickKicksWord σ I).toNat < UInt256.size - 1) :
    evalExpr? config { contract := contract, locals := locals }
      (initState σ σ₀ g A I) kickKicksGuard = .ok (.bool true) := by
  have hk := evalExpr_kickKicks (σ := σ)
    (σ₀ := σ₀) (A := A) (I := I) (g := g) (locals := locals) hkicks
  simp only [kickKicksGuard, evalExpr?, hk, EvalResult.bind, bind, pure]
  simp [evalBinaryOp?, maxUint256]
  norm_num [UInt256.size] at hlt ⊢
  omega

theorem evalExpr_kickIdExpr {σ σ₀ A I} {g : Sat256} :
    evalExpr? config { contract := contract, locals := kickLocals I }
      (initState σ σ₀ g A I)
      (wrap256 (.binary .add (.storage kicksRef) (.intLit 1))) =
        .ok (.int (Int.ofNat (kickIdWord σ I).toNat)) := by
  have hk := evalExpr_kickKicks (σ := σ)
    (σ₀ := σ₀) (A := A) (I := I) (g := g) (locals := kickLocals I)
    (kickLocals_get_kicks I)
  rw [wrap256]
  simp only [evalExpr?, hk, EvalResult.bind, bind, pure]
  change (if wordModulus = 0 then EvalResult.revert else
      .ok (Value.int ((Int.ofNat (kickKicksWord σ I).toNat + 1) % wordModulus))) =
    .ok (.int (Int.ofNat (kickIdWord σ I).toNat))
  rw [if_neg (by norm_num [wordModulus])]
  have hmod :
      (Int.ofNat (kickKicksWord σ I).toNat + 1) % wordModulus =
        Int.ofNat (kickIdWord σ I).toNat := by
    rw [show Int.ofNat (kickKicksWord σ I).toNat + 1 =
        Int.ofNat ((kickKicksWord σ I).toNat + 1) by simp]
    rw [wordModulus]
    rw [show (Int.ofNat ((kickKicksWord σ I).toNat + 1)) % (2 : Int) ^ 256 =
        Int.ofNat (((kickKicksWord σ I).toNat + 1) % UInt256.size) by
      exact (Int.natCast_mod ((kickKicksWord σ I).toNat + 1) UInt256.size).symm]
    rw [kickIdWord, uadd_toNat]
    rfl
  rw [hmod]

theorem evalExpr_kickTau {σ σ₀ A I} {g : Sat256} {locals : Store}
    (htau : locals.get? "tau" = none) :
    evalExpr? config { contract := contract, locals := locals }
      (initState σ σ₀ g A I) (.storage tauRef) =
        .ok (.int (Int.ofNat (kickTauWord σ I).toNat)) := by
  rw [evalExpr_storage_scalar (hbackend := rfl)
    (t := .int uint48Int)
    (loc := uint48Loc ⟨5⟩ ⟨6, by decide⟩ (by decide))
    (hbase := htau)
    (er := ({ base := "tau", steps := [] } : EvaledStorageRef))
    (her := by simp [tauRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
    (hty := by simp [storageTypeAt?, storageTypeStep?, contract, storageDecls, uint48St])
    (hloc := by
      simp [config, storageLayout, solidityStorageBackend, storageLayoutRaw])]
  exact congrArg EvalResult.ok
    ((flipperStorageLocLoad_uint48_offset6 (initState σ σ₀ g A I).storage ⟨5⟩).trans
      (by rw [storage_initState_load]; rfl))

theorem evalExpr_kickTau_evm {evm : EVM.State} {locals : Store}
    (htau : locals.get? "tau" = none) :
    evalExpr? config { contract := contract, locals := locals } evm (.storage tauRef) =
      .ok (.int (Int.ofNat (kickTauWord evm.accountMap evm.executionEnv).toNat)) := by
  rw [evalExpr_storage_scalar (hbackend := rfl)
    (t := .int uint48Int)
    (loc := uint48Loc ⟨5⟩ ⟨6, by decide⟩ (by decide))
    (hbase := htau)
    (er := ({ base := "tau", steps := [] } : EvaledStorageRef))
    (her := by simp [tauRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
    (hty := by simp [storageTypeAt?, storageTypeStep?, contract, storageDecls, uint48St])
    (hloc := by
      simp [config, storageLayout, solidityStorageBackend, storageLayoutRaw])]
  exact congrArg EvalResult.ok
    ((flipperStorageLocLoad_uint48_offset6 evm.storage ⟨5⟩).trans
      (by rw [storage_load_eq_solcSlotWord]; rfl))

theorem evalExpr_kickNow48 {evm : EVM.State} {locals : Store} {I : ExecutionEnv}
    (hts : evm.executionEnv.header.timestamp = I.header.timestamp) :
    evalExpr? config { contract := contract, locals := locals } evm now48 =
      .ok (.int (Int.ofNat (kickNow48 I).toNat)) := by
  have hmod :
      (Int.ofNat (kickNow I).toNat) % uint48Modulus =
        Int.ofNat (kickNow48 I).toNat := by
    calc
      (Int.ofNat (kickNow I).toNat) % uint48Modulus =
          Int.ofNat ((kickNow I).toNat % 2 ^ 48) := by
          rw [uint48Modulus]
          exact (Int.natCast_mod (kickNow I).toNat (2 ^ 48)).symm
      _ = Int.ofNat (kickNow48 I).toNat := by
          rw [← uint48Mask_toNat_mod (kickNow I)]
  rw [now48, wrap48]
  simp only [evalExpr?, envValue, hts, EvalResult.bind, bind, pure]
  change (if uint48Modulus = 0 then EvalResult.revert else
      .ok (Value.int ((Int.ofNat (kickNow I).toNat) % uint48Modulus))) =
    .ok (Value.int (Int.ofNat (kickNow48 I).toNat))
  rw [if_neg (by norm_num [uint48Modulus]), hmod]

theorem evalExpr_kickEndNew {σ σ₀ A I} {g : Sat256}
    {locals : Store}
    (htau : locals.get? "tau" = none) :
    evalExpr? config { contract := contract, locals := locals }
      (initState σ σ₀ g A I) (wrap48 (.binary .add now48 (.storage tauRef))) =
        .ok (.int (Int.ofNat (kickEndNewWord σ I).toNat)) := by
  have hnow := evalExpr_kickNow48
    (evm := initState σ σ₀ g A I) (locals := locals) (I := I) (by rfl)
  have htauEval := evalExpr_kickTau (σ := σ)
    (σ₀ := σ₀) (A := A) (I := I) (g := g) (locals := locals) htau
  rw [wrap48]
  simp only [evalExpr?, hnow, htauEval, EvalResult.bind, bind, pure]
  change (if uint48Modulus = 0 then EvalResult.revert else
      .ok (Value.int (((Int.ofNat (kickNow48 I).toNat) +
        Int.ofNat (kickTauWord σ I).toNat) % uint48Modulus))) =
    .ok (Value.int (Int.ofNat (kickEndNewWord σ I).toNat))
  have hmod :
      ((Int.ofNat (kickNow48 I).toNat) + Int.ofNat (kickTauWord σ I).toNat) %
          uint48Modulus =
        Int.ofNat (kickEndNewWord σ I).toNat := by
    calc
      ((Int.ofNat (kickNow48 I).toNat) + Int.ofNat (kickTauWord σ I).toNat) %
          uint48Modulus =
          Int.ofNat (((kickNow48 I).toNat + (kickTauWord σ I).toNat) % 2 ^ 48) := by
          rw [show (Int.ofNat (kickNow48 I).toNat +
              Int.ofNat (kickTauWord σ I).toNat) =
              Int.ofNat ((kickNow48 I).toNat + (kickTauWord σ I).toNat) by simp]
          rw [uint48Modulus]
          exact (Int.natCast_mod
            ((kickNow48 I).toNat + (kickTauWord σ I).toNat) (2 ^ 48)).symm
      _ = Int.ofNat (kickEndNewWord σ I).toNat := by
          rw [← kickEndNewWord_toNat σ I]
  rw [if_neg (by norm_num [uint48Modulus]), hmod]

theorem evalExpr_kickEndNew_evm {evm : EVM.State} {locals : Store}
    (htau : locals.get? "tau" = none) :
    evalExpr? config { contract := contract, locals := locals } evm
      (wrap48 (.binary .add now48 (.storage tauRef))) =
        .ok (.int (Int.ofNat
          (kickEndNewWord evm.accountMap evm.executionEnv).toNat)) := by
  have hnow := evalExpr_kickNow48 (evm := evm) (locals := locals)
    (I := evm.executionEnv) rfl
  have htauEval := evalExpr_kickTau_evm (evm := evm) (locals := locals) htau
  rw [wrap48]
  simp only [evalExpr?, hnow, htauEval, EvalResult.bind, bind, pure]
  change (if uint48Modulus = 0 then EvalResult.revert else
      .ok (Value.int (((Int.ofNat (kickNow48 evm.executionEnv).toNat) +
        Int.ofNat (kickTauWord evm.accountMap evm.executionEnv).toNat) %
          uint48Modulus))) =
    .ok (Value.int (Int.ofNat
      (kickEndNewWord evm.accountMap evm.executionEnv).toNat))
  have hmod :
      ((Int.ofNat (kickNow48 evm.executionEnv).toNat) +
          Int.ofNat (kickTauWord evm.accountMap evm.executionEnv).toNat) %
          uint48Modulus =
        Int.ofNat (kickEndNewWord evm.accountMap evm.executionEnv).toNat := by
    calc
      ((Int.ofNat (kickNow48 evm.executionEnv).toNat) +
          Int.ofNat (kickTauWord evm.accountMap evm.executionEnv).toNat) %
          uint48Modulus =
          Int.ofNat (((kickNow48 evm.executionEnv).toNat +
            (kickTauWord evm.accountMap evm.executionEnv).toNat) % 2 ^ 48) := by
          rw [show (Int.ofNat (kickNow48 evm.executionEnv).toNat +
              Int.ofNat (kickTauWord evm.accountMap evm.executionEnv).toNat) =
              Int.ofNat ((kickNow48 evm.executionEnv).toNat +
                (kickTauWord evm.accountMap evm.executionEnv).toNat) by simp]
          rw [uint48Modulus]
          exact (Int.natCast_mod
            ((kickNow48 evm.executionEnv).toNat +
              (kickTauWord evm.accountMap evm.executionEnv).toNat) (2 ^ 48)).symm
      _ = Int.ofNat (kickEndNewWord evm.accountMap evm.executionEnv).toNat := by
          rw [← kickEndNewWord_toNat evm.accountMap evm.executionEnv]
  rw [if_neg (by norm_num [uint48Modulus]), hmod]

theorem evalExpr_kickEndVarWithEnd {evm : EVM.State} {σ : AccountMap} {I : ExecutionEnv} :
    evalExpr? config { contract := contract, locals := kickLocalsWithEnd σ I } evm
      (.var "end_") =
        .ok (.int (Int.ofNat (kickEndNewWord (kickAfterGuyMap σ I) I).toNat)) := by
  rw [evalExpr?]
  change EvalResult.ofOption EvalError.unboundVariable
      ((kickLocalsWithEnd σ I).get? "end_") =
    .ok (.int (Int.ofNat (kickEndNewWord (kickAfterGuyMap σ I) I).toNat))
  rw [kickLocalsWithEnd_get_endNew]
  rfl

theorem evalExpr_kickEndNewGeNow_true {σ σ₀ A I} {g : Sat256}
    (hfit : (kickNow48 I).toNat + (kickTauWord (kickAfterGuyMap σ I) I).toNat < 2 ^ 48) :
    evalExpr? config { contract := contract, locals := kickLocalsWithEnd σ I }
      (initState (kickAfterGuyMap σ I) σ₀ g A I)
      (.binary .ge (.var "end_") now48) = .ok (.bool true) := by
  have hend := evalExpr_kickEndVarWithEnd
    (evm := initState (kickAfterGuyMap σ I) σ₀ g A I) (σ := σ) (I := I)
  have hnow :
      evalExpr? config { contract := contract, locals := kickLocalsWithEnd σ I }
        (initState (kickAfterGuyMap σ I) σ₀ g A I) now48 =
          .ok (.int (Int.ofNat (kickNow48 I).toNat)) :=
    evalExpr_kickNow48
      (evm := initState (kickAfterGuyMap σ I) σ₀ g A I)
      (locals := kickLocalsWithEnd σ I) (I := I) (by rfl)
  simp only [evalExpr?, hend, hnow, EvalResult.bind, bind]
  simp [evalBinaryOp?]
  exact kickEndNewWord_ge_now48_noOverflow hfit

theorem evalExpr_kickEndNewGeNow_true_evm {evm : EVM.State} {σ : AccountMap}
    {I : ExecutionEnv}
    (hts : evm.executionEnv.header.timestamp = I.header.timestamp)
    (hfit : (kickNow48 I).toNat + (kickTauWord (kickAfterGuyMap σ I) I).toNat < 2 ^ 48) :
    evalExpr? config { contract := contract, locals := kickLocalsWithEnd σ I } evm
      (.binary .ge (.var "end_") now48) = .ok (.bool true) := by
  have hend := evalExpr_kickEndVarWithEnd (evm := evm) (σ := σ) (I := I)
  have hnow :
      evalExpr? config { contract := contract, locals := kickLocalsWithEnd σ I } evm now48 =
        .ok (.int (Int.ofNat (kickNow48 I).toNat)) :=
    evalExpr_kickNow48 (evm := evm) (locals := kickLocalsWithEnd σ I) (I := I) hts
  simp only [evalExpr?, hend, hnow, EvalResult.bind, bind]
  simp [evalBinaryOp?]
  exact kickEndNewWord_ge_now48_noOverflow hfit

theorem evalExpr_kickEndNewGeNow_false_evm {evm : EVM.State} {σ : AccountMap}
    {I : ExecutionEnv}
    (hts : evm.executionEnv.header.timestamp = I.header.timestamp)
    (hover : 2 ^ 48 ≤ (kickNow48 I).toNat + (kickTauWord (kickAfterGuyMap σ I) I).toNat) :
    evalExpr? config { contract := contract, locals := kickLocalsWithEnd σ I } evm
      (.binary .ge (.var "end_") now48) = .ok (.bool false) := by
  have hend := evalExpr_kickEndVarWithEnd (evm := evm) (σ := σ) (I := I)
  have hnow :
      evalExpr? config { contract := contract, locals := kickLocalsWithEnd σ I } evm now48 =
        .ok (.int (Int.ofNat (kickNow48 I).toNat)) :=
    evalExpr_kickNow48 (evm := evm) (locals := kickLocalsWithEnd σ I) (I := I) hts
  simp only [evalExpr?, hend, hnow, EvalResult.bind, bind]
  simp [evalBinaryOp?]
  exact kickEndNewWord_lt_now48_overflow hover

theorem evalExpr_kickIlk_ofLocals {evm : EVM.State} {locals : Store}
    (hilk : locals.get? "ilk" = none) :
    evalExpr? config { contract := contract, locals := locals } evm (.storage ilkRef) =
      .ok (.fixedBytes bytes32Width
        (EVM.Word.toBytesBE (evm.storage.load ⟨3⟩))) := by
  rw [evalExpr_storage_scalar (hbackend := rfl)
    (t := .bytes bytes32Width)
    (loc := bytes32Loc ⟨3⟩)
    (er := ({ base := "ilk", steps := [] } : EvaledStorageRef))
    (hbase := hilk)
    (her := by simp [evalStorageRef, evalStorageRefSteps, ilkRef, EvalResult.bind, pure, bind])
    (hty := by simp [storageTypeAt?, contract, storageDecls, bytes32St])
    (hloc := by
      simp [config, storageLayout, solidityStorageBackend, storageLayoutRaw, ilkRef])]
  exact congrArg EvalResult.ok (storageLocLoad_bytes32 evm.storage ⟨3⟩)

theorem evalExprs_kickFluxArgs_ofLocals {evm : EVM.State} {locals : Store}
    (hilk : locals.get? "ilk" = none)
    (hlot : locals.get? "lot" = some (.int (Int.ofNat (kickLot evm.executionEnv).toNat))) :
    evalExprs? config { contract := contract, locals := locals } evm
      [.storage ilkRef, sender, thisAddr, .var "lot"] = .ok (kickFluxArgValsOf evm) := by
  have hilkEval := evalExpr_kickIlk_ofLocals (evm := evm) (locals := locals) hilk
  simp only [evalExprs?, evalExpr?, envValue, sender, thisAddr, hilkEval, hlot,
    kickFluxArgValsOf, EvalResult.bind, bind, pure]
  rfl

theorem assign_kickKicksStorage (evm : EVM.State) (σ : AccountMap) (I : ExecutionEnv) :
    let evm' := evm.setStorage (evm.storage.store ⟨6⟩ (kickIdWord σ I))
    assignStorageRef? config { contract := contract, locals := kickLocalsWithId σ I } evm
      .storage kicksRef (.int (Int.ofNat (kickIdWord σ I).toNat)) =
        .ok ({ contract := contract, locals := kickLocalsWithId σ I }, evm') := by
  intro evm'
  apply assignStorageRef_storage_scalar (hbackend := rfl)
      (ty := uint256St)
      (er := ({ base := "kicks", steps := [] } : EvaledStorageRef))
      (loc := wordLoc ⟨6⟩) (hleaf := by first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
      (hbase := by simpa [kicksRef] using kickLocalsWithId_get_kicks σ I)
      (her := by simp [kicksRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind,
        pure, bind])
      (hty := by simp [storageTypeAt?, contract, storageDecls, uint256St])
      (hloc := by
        simp only [config, storageLayout, solidityStorageBackend, storageLayoutRaw])
  simpa [evm'] using storageLocStore_plain (storageLocStore_uint256 evm.storage ⟨6⟩ (kickIdWord σ I))

theorem assign_kickBidStorage (evm : EVM.State) (σ : AccountMap) (I : ExecutionEnv)
    {locals : Store}
    (hid : locals.get? "id" = some (.int (Int.ofNat (kickIdWord σ I).toNat)))
    (hbids : locals.get? "bids" = none) :
    let evm' := evm.setStorage (evm.storage.store (bidBaseOfWord (kickIdWord σ I)) (kickBid I))
    assignStorageRef? config { contract := contract, locals := locals } evm
      .storage (bidsF (.var "id") "bid") (.int (Int.ofNat (kickBid I).toNat)) =
        .ok ({ contract := contract, locals := locals }, evm') := by
  intro evm'
  apply assignStorageRef_storage_scalar (hbackend := rfl)
      (ty := uint256St)
      (er := bidEvaledRefOfWord (kickIdWord σ I) "bid")
      (loc := wordLoc (bidBaseOfWord (kickIdWord σ I))) (hleaf := by first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
      (hbase := hbids)
      (her := evalStorageRef_bidField_of_get_id (evm := evm) (locals := locals)
        (id := kickIdWord σ I) (field := "bid") hid)
      (hty := by simp [storageTypeAt?, storageTypeStep?, bidEvaledRefOfWord, contract,
        storageDecls, BidStructTy, uint256St])
      (hloc := by
        simp only [config, storageLayout, solidityStorageBackend, storageLayoutRaw,
          bidEvaledRefOfWord, bidsBase_intOfNatWord, bidSlotOfWord])
  simpa [evm'] using storageLocStore_plain (storageLocStore_uint256 evm.storage (bidBaseOfWord (kickIdWord σ I)) (kickBid I))

theorem assign_kickLotStorage (evm : EVM.State) (σ : AccountMap) (I : ExecutionEnv)
    {locals : Store}
    (hid : locals.get? "id" = some (.int (Int.ofNat (kickIdWord σ I).toNat)))
    (hbids : locals.get? "bids" = none) :
    let evm' := evm.setStorage (evm.storage.store (bidSlotOfWord (kickIdWord σ I) ⟨1⟩) (kickLot I))
    assignStorageRef? config { contract := contract, locals := locals } evm
      .storage (bidsF (.var "id") "lot") (.int (Int.ofNat (kickLot I).toNat)) =
        .ok ({ contract := contract, locals := locals }, evm') := by
  intro evm'
  apply assignStorageRef_storage_scalar (hbackend := rfl)
      (ty := uint256St)
      (er := bidEvaledRefOfWord (kickIdWord σ I) "lot")
      (loc := wordLoc (bidSlotOfWord (kickIdWord σ I) ⟨1⟩)) (hleaf := by first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
      (hbase := hbids)
      (her := evalStorageRef_bidField_of_get_id (evm := evm) (locals := locals)
        (id := kickIdWord σ I) (field := "lot") hid)
      (hty := by simp [storageTypeAt?, storageTypeStep?, bidEvaledRefOfWord, contract,
        storageDecls, BidStructTy, uint256St])
      (hloc := by
        simp only [config, storageLayout, solidityStorageBackend, storageLayoutRaw,
          bidEvaledRefOfWord, bidsBase_intOfNatWord, bidSlotOfWord])
  simpa [evm'] using storageLocStore_plain (storageLocStore_uint256 evm.storage (bidSlotOfWord (kickIdWord σ I) ⟨1⟩) (kickLot I))

theorem assign_kickGuyStorage (evm : EVM.State) (σ : AccountMap) (I : ExecutionEnv)
    {locals : Store}
    (hid : locals.get? "id" = some (.int (Int.ofNat (kickIdWord σ I).toNat)))
    (hbids : locals.get? "bids" = none) :
    let evm' := evm.setStorage (evm.storage.store (bidPackedSlotOfWord (kickIdWord σ I)) (setAddressOffset0Word
        (evm.storage.load
          (bidPackedSlotOfWord (kickIdWord σ I)))
        (solcSourceWord I)))
    assignStorageRef? config { contract := contract, locals := locals } evm
      .storage (bidsF (.var "id") "guy") (.address I.source) =
        .ok ({ contract := contract, locals := locals }, evm') := by
  intro evm'
  have hvalue :
      (.address I.source : Value) =
        .address (AccountAddress.ofNat (EVM.word I.source.val).toNat) := by
    rw [accountAddress_of_word_val]
  rw [hvalue]
  apply assignStorageRef_storage_scalar_value (hbackend := rfl)
      (ty := addrSt)
      (er := bidEvaledRefOfWord (kickIdWord σ I) "guy")
      (loc := addrLoc (bidPackedSlotOfWord (kickIdWord σ I))) (hleaf := by exact Or.inl ⟨_, rfl⟩)
      (hbase := hbids)
      (her := evalStorageRef_bidField_of_get_id (evm := evm) (locals := locals)
        (id := kickIdWord σ I) (field := "guy") hid)
      (hty := by simp [storageTypeAt?, storageTypeStep?, bidEvaledRefOfWord, contract,
        storageDecls, BidStructTy, addrSt])
      (hloc := by
        simp only [config, storageLayout, solidityStorageBackend, storageLayoutRaw,
          bidEvaledRefOfWord, bidsBase_intOfNatWord, bidPackedSlotOfWord])

  simpa [addrLoc, evm', solcSourceWord] using
    storageLocStore_plain (storageLocStore_address_offset0 evm.storage (bidPackedSlotOfWord (kickIdWord σ I)) (EVM.word I.source.val) (word_val_addr_canonical I.source))

theorem assign_kickEndStorage (evm : EVM.State) (σ : AccountMap) (I : ExecutionEnv) :
    let evm' := evm.setStorage (evm.storage.store (bidPackedSlotOfWord (kickIdWord σ I)) (setUint48Offset26Word
        (evm.storage.load
          (bidPackedSlotOfWord (kickIdWord σ I)))
        (kickEndNewWord (kickAfterGuyMap σ I) I)))
    assignStorageRef? config { contract := contract, locals := kickLocalsWithEnd σ I } evm
      .storage (bidsF (.var "id") "end")
      (.int (Int.ofNat (kickEndNewWord (kickAfterGuyMap σ I) I).toNat)) =
        .ok ({ contract := contract, locals := kickLocalsWithEnd σ I }, evm') := by
  intro evm'
  exact assignStorageRef_storage_scalar (hbackend := rfl)
    (cfg := config)
    (stele := { contract := contract, locals := kickLocalsWithEnd σ I })
    (evm := evm)
    (evm' := evm')
    (slot := bidsF (.var "id") "end")
    (er := bidEvaledRefOfWord (kickIdWord σ I) "end")
    (ty := uint48St)
    (loc := uint48Loc (bidPackedSlotOfWord (kickIdWord σ I)) ⟨26, by decide⟩ (by decide)) (hleaf := by first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (n := Int.ofNat (kickEndNewWord (kickAfterGuyMap σ I) I).toNat)
    (kickLocalsWithEnd_get_bids σ I)
    (evalStorageRef_bidField_of_get_id (evm := evm) (locals := kickLocalsWithEnd σ I)
      (id := kickIdWord σ I) (field := "end") (kickLocalsWithEnd_get_id σ I))
    (by simp [storageTypeAt?, storageTypeStep?, bidEvaledRefOfWord, contract,
      storageDecls, BidStructTy, uint48St])
    (by
      simp only [config, storageLayout, solidityStorageBackend, storageLayoutRaw,
        bidEvaledRefOfWord, bidsBase_intOfNatWord, bidPackedSlotOfWord])
    (by
      exact storageLocStore_plain (flipperStorageLocStore_uint48_offset26 evm.storage (bidPackedSlotOfWord (kickIdWord σ I)) (kickEndNewWord (kickAfterGuyMap σ I) I) (kickEndNewWord_bound (kickAfterGuyMap σ I) I)))

theorem assign_kickUsrStorage (evm : EVM.State) (σ : AccountMap) (I : ExecutionEnv) :
    let evm' := evm.setStorage (evm.storage.store (bidSlotOfWord (kickIdWord σ I) ⟨3⟩) (setAddressOffset0Word
        (evm.storage.load
          (bidSlotOfWord (kickIdWord σ I) ⟨3⟩))
        (kickUsrKey I)))
    assignStorageRef? config { contract := contract, locals := kickLocalsWithEnd σ I } evm
      .storage (bidsF (.var "id") "usr") (.address (kickUsr I)) =
        .ok ({ contract := contract, locals := kickLocalsWithEnd σ I }, evm') := by
  intro evm'
  have hvalue :
      (.address (kickUsr I) : Value) =
        .address (AccountAddress.ofNat (EVM.word (kickUsr I).val).toNat) := by
    rw [accountAddress_of_word_val]
  rw [hvalue]
  exact assignStorageRef_storage_scalar_value (hbackend := rfl)
    (cfg := config)
    (stele := { contract := contract, locals := kickLocalsWithEnd σ I })
    (evm := evm)
    (evm' := evm')
    (slot := bidsF (.var "id") "usr")
    (er := bidEvaledRefOfWord (kickIdWord σ I) "usr")
    (ty := addrSt)
    (loc := addrLoc (bidSlotOfWord (kickIdWord σ I) ⟨3⟩)) (hleaf := by first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (value := .address (AccountAddress.ofNat (EVM.word (kickUsr I).val).toNat))
    (kickLocalsWithEnd_get_bids σ I)
    (evalStorageRef_bidField_of_get_id (evm := evm) (locals := kickLocalsWithEnd σ I)
      (id := kickIdWord σ I) (field := "usr") (kickLocalsWithEnd_get_id σ I))
    (by simp [storageTypeAt?, storageTypeStep?, bidEvaledRefOfWord, contract,
      storageDecls, BidStructTy, addrSt])
    (by
      simp only [config, storageLayout, solidityStorageBackend, storageLayoutRaw,
        bidEvaledRefOfWord, bidsBase_intOfNatWord, bidSlotOfWord])
    (by
      simpa [addrLoc, kickUsrWord_eq_key I] using
        storageLocStore_plain (storageLocStore_address_offset0 evm.storage (bidSlotOfWord (kickIdWord σ I) ⟨3⟩) (EVM.word (kickUsr I).val) (word_val_addr_canonical (kickUsr I))))

theorem assign_kickGalStorage (evm : EVM.State) (σ : AccountMap) (I : ExecutionEnv) :
    let evm' := evm.setStorage (evm.storage.store (bidSlotOfWord (kickIdWord σ I) ⟨4⟩) (setAddressOffset0Word
        (evm.storage.load
          (bidSlotOfWord (kickIdWord σ I) ⟨4⟩))
        (kickGalKey I)))
    assignStorageRef? config { contract := contract, locals := kickLocalsWithEnd σ I } evm
      .storage (bidsF (.var "id") "gal") (.address (kickGal I)) =
        .ok ({ contract := contract, locals := kickLocalsWithEnd σ I }, evm') := by
  intro evm'
  have hvalue :
      (.address (kickGal I) : Value) =
        .address (AccountAddress.ofNat (EVM.word (kickGal I).val).toNat) := by
    rw [accountAddress_of_word_val]
  rw [hvalue]
  exact assignStorageRef_storage_scalar_value (hbackend := rfl)
    (cfg := config)
    (stele := { contract := contract, locals := kickLocalsWithEnd σ I })
    (evm := evm)
    (evm' := evm')
    (slot := bidsF (.var "id") "gal")
    (er := bidEvaledRefOfWord (kickIdWord σ I) "gal")
    (ty := addrSt)
    (loc := addrLoc (bidSlotOfWord (kickIdWord σ I) ⟨4⟩)) (hleaf := by first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (value := .address (AccountAddress.ofNat (EVM.word (kickGal I).val).toNat))
    (kickLocalsWithEnd_get_bids σ I)
    (evalStorageRef_bidField_of_get_id (evm := evm) (locals := kickLocalsWithEnd σ I)
      (id := kickIdWord σ I) (field := "gal") (kickLocalsWithEnd_get_id σ I))
    (by simp [storageTypeAt?, storageTypeStep?, bidEvaledRefOfWord, contract,
      storageDecls, BidStructTy, addrSt])
    (by
      simp only [config, storageLayout, solidityStorageBackend, storageLayoutRaw,
        bidEvaledRefOfWord, bidsBase_intOfNatWord, bidSlotOfWord])
    (by
      simpa [addrLoc, kickGalWord_eq_key I] using
        storageLocStore_plain (storageLocStore_address_offset0 evm.storage (bidSlotOfWord (kickIdWord σ I) ⟨4⟩) (EVM.word (kickGal I).val) (word_val_addr_canonical (kickGal I))))

theorem assign_kickTabStorage (evm : EVM.State) (σ : AccountMap) (I : ExecutionEnv) :
    let evm' := evm.setStorage (evm.storage.store (bidSlotOfWord (kickIdWord σ I) ⟨5⟩) (kickTab I))
    assignStorageRef? config { contract := contract, locals := kickLocalsWithEnd σ I } evm
      .storage (bidsF (.var "id") "tab") (.int (Int.ofNat (kickTab I).toNat)) =
        .ok ({ contract := contract, locals := kickLocalsWithEnd σ I }, evm') := by
  intro evm'
  exact assignStorageRef_storage_scalar (hbackend := rfl)
    (cfg := config)
    (stele := { contract := contract, locals := kickLocalsWithEnd σ I })
    (evm := evm)
    (evm' := evm')
    (slot := bidsF (.var "id") "tab")
    (er := bidEvaledRefOfWord (kickIdWord σ I) "tab")
    (ty := uint256St)
    (loc := wordLoc (bidSlotOfWord (kickIdWord σ I) ⟨5⟩)) (hleaf := by first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (n := Int.ofNat (kickTab I).toNat)
    (kickLocalsWithEnd_get_bids σ I)
    (evalStorageRef_bidField_of_get_id (evm := evm) (locals := kickLocalsWithEnd σ I)
      (id := kickIdWord σ I) (field := "tab") (kickLocalsWithEnd_get_id σ I))
    (by simp [storageTypeAt?, storageTypeStep?, bidEvaledRefOfWord, contract,
      storageDecls, BidStructTy, uint256St])
    (by
      simp only [config, storageLayout, solidityStorageBackend, storageLayoutRaw,
        bidEvaledRefOfWord, bidsBase_intOfNatWord, bidSlotOfWord])
    (storageLocStore_plain (storageLocStore_uint256 evm.storage (bidSlotOfWord (kickIdWord σ I) ⟨5⟩) (kickTab I)))

abbrev kickStoragePrefixStmts : List Stmt :=
  [ .letDecl "id" (some uint256) (wrap256 (.binary .add (.storage kicksRef) (.intLit 1))),
    .assign .storage kicksRef (.var "id"),
    .assign .storage (bidsF (.var "id") "bid") (.var "bid"),
    .assign .storage (bidsF (.var "id") "lot") (.var "lot"),
    .assign .storage (bidsF (.var "id") "guy") sender ] ++
  checkedAdd48Into "end_" now48 (.storage tauRef) ++
  [ .assign .storage (bidsF (.var "id") "end") (.var "end_"),
    .assign .storage (bidsF (.var "id") "usr") (.var "usr"),
    .assign .storage (bidsF (.var "id") "gal") (.var "gal"),
    .assign .storage (bidsF (.var "id") "tab") (.var "tab") ]

theorem flipperKickSourcePrefixSplit {σ σ₀ A I} {g : UInt256}
    (hwv : I.weiValue = ⟨0⟩)
    (hauth : solcSlotWordAt (flipperCallerWardsSlot I) σ I = ⟨1⟩)
    (hkicksLt : (kickKicksWord σ I).toNat < UInt256.size - 1) :
    let evm0 := initState σ σ₀ (Sat256.ofUInt256 g) A I
    let evmKicks := evm0.setStorage (evm0.storage.store ⟨6⟩ (kickIdWord σ I))
    let evmBid := evmKicks.setStorage (evmKicks.storage.store (bidBaseOfWord (kickIdWord σ I)) (kickBid I))
    let evmLot := evmBid.setStorage (evmBid.storage.store (bidSlotOfWord (kickIdWord σ I) ⟨1⟩) (kickLot I))
    let evmGuy := evmLot.setStorage (evmLot.storage.store (bidPackedSlotOfWord (kickIdWord σ I)) (setAddressOffset0Word
        (evmLot.storage.load (bidPackedSlotOfWord (kickIdWord σ I)))
        (solcSourceWord I)))
    let evmEnd := evmGuy.setStorage (evmGuy.storage.store (bidPackedSlotOfWord (kickIdWord σ I)) (setUint48Offset26Word
        (evmGuy.storage.load (bidPackedSlotOfWord (kickIdWord σ I)))
        (kickEndNewWord (kickAfterGuyMap σ I) I)))
    let evmUsr := evmEnd.setStorage (evmEnd.storage.store (bidSlotOfWord (kickIdWord σ I) ⟨3⟩) (setAddressOffset0Word
        (evmEnd.storage.load (bidSlotOfWord (kickIdWord σ I) ⟨3⟩))
        (kickUsrKey I)))
    let evmGal := evmUsr.setStorage (evmUsr.storage.store (bidSlotOfWord (kickIdWord σ I) ⟨4⟩) (setAddressOffset0Word
        (evmUsr.storage.load (bidSlotOfWord (kickIdWord σ I) ⟨4⟩))
        (kickGalKey I)))
    let evmTab := evmGal.setStorage (evmGal.storage.store (bidSlotOfWord (kickIdWord σ I) ⟨5⟩) (kickTab I))
    (I.perm = true → ((kickNow48 I).toNat + (kickTauWord (kickAfterGuyMap σ I) I).toNat < 2 ^ 48) →
      ExecBlock config { contract := contract, locals := kickLocals I } evm0
      ([ .require (.binary .eq (.env .callvalue) (.intLit 0)),
        .require kickAuthGuard,
        .require kickKicksGuard ] ++ kickStoragePrefixStmts)
      (.ok { contract := contract, locals := kickLocalsWithEnd σ I } evmTab)) ∧
      (I.perm = false →
        ExecBlock config { contract := contract, locals := kickLocals I } evm0
        ([ .require (.binary .eq (.env .callvalue) (.intLit 0)),
          .require kickAuthGuard,
          .require kickKicksGuard ] ++ kickStoragePrefixStmts) .staticViolation) := by
  intro evm0 evmKicks evmBid evmLot evmGuy evmEnd evmUsr evmGal evmTab
  have hauthEval := flipperAuthGuardEval_true
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := Sat256.ofUInt256 g)
    (locals := kickLocals I) (kickLocals_get_wards I) hauth
  have hkicksEval := evalExpr_kickKicksLtMax_true
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := Sat256.ofUInt256 g)
    (locals := kickLocals I) (kickLocals_get_kicks I) hkicksLt
  have hidEval := evalExpr_kickIdExpr (σ := σ)
    (σ₀ := σ₀) (A := A) (I := I) (g := Sat256.ofUInt256 g)
  have hidVar :
      evalExpr? config { contract := contract, locals := kickLocalsWithId σ I } evm0
        (.var "id") = .ok (.int (Int.ofNat (kickIdWord σ I).toNat)) := by
    rw [evalExpr?]
    change EvalResult.ofOption EvalError.unboundVariable
        ((kickLocalsWithId σ I).get? "id") =
      .ok (.int (Int.ofNat (kickIdWord σ I).toNat))
    rw [kickLocalsWithId_get_id]
    rfl
  have hassignKicks :
      assignStorageRef? config { contract := contract, locals := kickLocalsWithId σ I } evm0
        .storage kicksRef (.int (Int.ofNat (kickIdWord σ I).toNat)) =
          .ok ({ contract := contract, locals := kickLocalsWithId σ I }, evmKicks) := by
    simpa [evmKicks] using assign_kickKicksStorage evm0 σ I
  have hprefix {result : ExecResult}
      (hwrite : ExecBlock config { contract := contract, locals := kickLocalsWithId σ I }
        evm0 kickStoragePrefixStmts.tail result) :
      ExecBlock config { contract := contract, locals := kickLocals I } evm0
        ([.require (.binary .eq (.env .callvalue) (.intLit 0)),
          .require kickAuthGuard, .require kickKicksGuard] ++ kickStoragePrefixStmts)
        result := by
    refine ExecBlock.consNormal (ExecStmt.requireTrue ?_) ?_
    · exact evalCallvalueEq_true (by simp [evm0, initState]; exact hwv)
    refine ExecBlock.consNormal (ExecStmt.requireTrue ?_) ?_
    · simpa [kickAuthGuard] using hauthEval
    refine ExecBlock.consNormal (ExecStmt.requireTrue ?_) ?_
    · simpa [kickKicksGuard] using hkicksEval
    exact ExecBlock.consNormal (ExecStmt.letDecl hidEval) hwrite
  constructor
  · intro hperm hfit
    have hbidVar :
        evalExpr? config { contract := contract, locals := kickLocalsWithId σ I } evmKicks
          (.var "bid") = .ok (.int (Int.ofNat (kickBid I).toNat)) := by
      rw [evalExpr?]
      change EvalResult.ofOption EvalError.unboundVariable
          ((kickLocalsWithId σ I).get? "bid") =
        .ok (.int (Int.ofNat (kickBid I).toNat))
      rw [kickLocalsWithId_get_bid]
      rfl
    have hlotVarId :
        evalExpr? config { contract := contract, locals := kickLocalsWithId σ I } evmBid
          (.var "lot") = .ok (.int (Int.ofNat (kickLot I).toNat)) := by
      rw [evalExpr?]
      change EvalResult.ofOption EvalError.unboundVariable
          ((kickLocalsWithId σ I).get? "lot") =
        .ok (.int (Int.ofNat (kickLot I).toNat))
      rw [kickLocalsWithId_get_lot]
      rfl
    have hsender :
        evalExpr? config { contract := contract, locals := kickLocalsWithId σ I } evmLot
          sender = .ok (.address I.source) := by
      simp [sender, evalExpr?, envValue, evmLot, evmBid, evmKicks, evm0, initState]
      rfl
    have hletEnd :
        evalExpr? config { contract := contract, locals := kickLocalsWithId σ I } evmGuy
          (wrap48 (.binary .add now48 (.storage tauRef))) =
            .ok (.int (Int.ofNat (kickEndNewWord (kickAfterGuyMap σ I) I).toNat)) := by
      have hraw := evalExpr_kickEndNew_evm (evm := evmGuy) (locals := kickLocalsWithId σ I)
        (kickLocalsWithId_get_tau σ I)
      obtain ⟨mG, eG⟩ := kickGuy_maps (σ := σ) (I := I) (evm0 := evm0) rfl rfl rfl rfl rfl rfl
      rw [mG, eG] at hraw
      exact hraw
    have hge := evalExpr_kickEndNewGeNow_true_evm (evm := evmGuy) (σ := σ) (I := I)
      (by simp [evmGuy, evmLot, evmBid, evmKicks, evm0, initState])
      hfit
    have hendVar := evalExpr_kickEndVarWithEnd (evm := evmGuy) (σ := σ) (I := I)
    have husrVar :
        evalExpr? config { contract := contract, locals := kickLocalsWithEnd σ I } evmEnd
          (.var "usr") = .ok (.address (kickUsr I)) := by
      rw [evalExpr?]
      change EvalResult.ofOption EvalError.unboundVariable
          ((kickLocalsWithEnd σ I).get? "usr") = .ok (.address (kickUsr I))
      rw [kickLocalsWithEnd_get_usr]
      rfl
    have hgalVar :
        evalExpr? config { contract := contract, locals := kickLocalsWithEnd σ I } evmUsr
          (.var "gal") = .ok (.address (kickGal I)) := by
      rw [evalExpr?]
      change EvalResult.ofOption EvalError.unboundVariable
          ((kickLocalsWithEnd σ I).get? "gal") = .ok (.address (kickGal I))
      rw [kickLocalsWithEnd_get_gal]
      rfl
    have htabVar :
        evalExpr? config { contract := contract, locals := kickLocalsWithEnd σ I } evmGal
          (.var "tab") = .ok (.int (Int.ofNat (kickTab I).toNat)) := by
      rw [evalExpr?]
      change EvalResult.ofOption EvalError.unboundVariable
          ((kickLocalsWithEnd σ I).get? "tab") =
        .ok (.int (Int.ofNat (kickTab I).toNat))
      rw [kickLocalsWithEnd_get_tab]
      rfl
    have hassignBid :
        assignStorageRef? config { contract := contract, locals := kickLocalsWithId σ I } evmKicks
          .storage (bidsF (.var "id") "bid") (.int (Int.ofNat (kickBid I).toNat)) =
            .ok ({ contract := contract, locals := kickLocalsWithId σ I }, evmBid) := by
      simpa [evmBid, evmKicks, evm0, initState, setStorage_executionEnv] using
        assign_kickBidStorage evmKicks σ I
        (kickLocalsWithId_get_id σ I) (kickLocalsWithId_get_bids σ I)
    have hassignLot :
        assignStorageRef? config { contract := contract, locals := kickLocalsWithId σ I } evmBid
          .storage (bidsF (.var "id") "lot") (.int (Int.ofNat (kickLot I).toNat)) =
            .ok ({ contract := contract, locals := kickLocalsWithId σ I }, evmLot) := by
      simpa [evmLot, evmBid, evmKicks, evm0, initState, setStorage_executionEnv] using
        assign_kickLotStorage evmBid σ I
        (kickLocalsWithId_get_id σ I) (kickLocalsWithId_get_bids σ I)
    have hassignGuy :
        assignStorageRef? config { contract := contract, locals := kickLocalsWithId σ I } evmLot
          .storage (bidsF (.var "id") "guy") (.address I.source) =
            .ok ({ contract := contract, locals := kickLocalsWithId σ I }, evmGuy) := by
      simpa [evmGuy, evmLot, evmBid, evmKicks, evm0, initState,
        setStorage_executionEnv] using assign_kickGuyStorage evmLot σ I
        (kickLocalsWithId_get_id σ I) (kickLocalsWithId_get_bids σ I)
    have hassignEnd :
        assignStorageRef? config { contract := contract, locals := kickLocalsWithEnd σ I } evmGuy
          .storage (bidsF (.var "id") "end")
          (.int (Int.ofNat (kickEndNewWord (kickAfterGuyMap σ I) I).toNat)) =
            .ok ({ contract := contract, locals := kickLocalsWithEnd σ I }, evmEnd) := by
      simpa [evmEnd, evmGuy, evmLot, evmBid, evmKicks, evm0, initState,
        setStorage_executionEnv] using assign_kickEndStorage evmGuy σ I
    have hassignUsr :
        assignStorageRef? config { contract := contract, locals := kickLocalsWithEnd σ I } evmEnd
          .storage (bidsF (.var "id") "usr") (.address (kickUsr I)) =
            .ok ({ contract := contract, locals := kickLocalsWithEnd σ I }, evmUsr) := by
      simpa [evmUsr, evmEnd, evmGuy, evmLot, evmBid, evmKicks, evm0, initState,
        setStorage_executionEnv] using assign_kickUsrStorage evmEnd σ I
    have hassignGal :
        assignStorageRef? config { contract := contract, locals := kickLocalsWithEnd σ I } evmUsr
          .storage (bidsF (.var "id") "gal") (.address (kickGal I)) =
            .ok ({ contract := contract, locals := kickLocalsWithEnd σ I }, evmGal) := by
      simpa [evmGal, evmUsr, evmEnd, evmGuy, evmLot, evmBid, evmKicks, evm0, initState,
        setStorage_executionEnv] using assign_kickGalStorage evmUsr σ I
    have hassignTab :
        assignStorageRef? config { contract := contract, locals := kickLocalsWithEnd σ I } evmGal
          .storage (bidsF (.var "id") "tab") (.int (Int.ofNat (kickTab I).toNat)) =
            .ok ({ contract := contract, locals := kickLocalsWithEnd σ I }, evmTab) := by
      simpa [evmTab, evmGal, evmUsr, evmEnd, evmGuy, evmLot, evmBid, evmKicks, evm0,
        initState, setStorage_executionEnv] using assign_kickTabStorage evmGal σ I
    apply hprefix
    refine ExecBlock.consNormal (ExecStmt.assign (hperm := Or.inr hperm) hidVar hassignKicks) ?_
    refine ExecBlock.consNormal (ExecStmt.assign (hperm := Or.inr (by simpa only [evmKicks, evm0, initState, setStorage_executionEnv] using hperm)) hbidVar hassignBid) ?_
    refine ExecBlock.consNormal (ExecStmt.assign (hperm := Or.inr (by simpa only [evmKicks, evmBid, evm0, initState, setStorage_executionEnv] using hperm)) hlotVarId hassignLot) ?_
    refine ExecBlock.consNormal (ExecStmt.assign (hperm := Or.inr (by simpa only [evmKicks, evmBid, evmLot, evm0, initState, setStorage_executionEnv] using hperm)) hsender hassignGuy) ?_
    refine ExecBlock.consNormal (ExecStmt.letDecl hletEnd) ?_
    refine ExecBlock.consNormal (ExecStmt.requireTrue hge) ?_
    refine ExecBlock.consNormal (ExecStmt.assign (hperm := Or.inr (by simpa only [evmKicks, evmBid, evmLot, evmGuy, evm0, initState, setStorage_executionEnv] using hperm)) hendVar hassignEnd) ?_
    refine ExecBlock.consNormal (ExecStmt.assign (hperm := Or.inr (by simpa only [evmKicks, evmBid, evmLot, evmGuy, evmEnd, evm0, initState, setStorage_executionEnv] using hperm)) husrVar hassignUsr) ?_
    refine ExecBlock.consNormal (ExecStmt.assign (hperm := Or.inr (by simpa only [evmKicks, evmBid, evmLot, evmGuy, evmEnd, evmUsr, evm0, initState, setStorage_executionEnv] using hperm)) hgalVar hassignGal) ?_
    exact ExecBlock.consNormal (ExecStmt.assign (hperm := Or.inr (by simpa only [evmKicks, evmBid, evmLot, evmGuy, evmEnd, evmUsr, evmGal, evm0, initState, setStorage_executionEnv] using hperm)) htabVar hassignTab) ExecBlock.nil
  · intro hperm
    exact hprefix (ExecBlock.consStatic (ExecStmt.assignStatic hidVar hassignKicks
      (by simp only [evm0, initState]; exact hperm)))

theorem flipperKickSourcePrefix {σ σ₀ A I} {g : UInt256}
    (hwv : I.weiValue = ⟨0⟩)
    (hauth : solcSlotWordAt (flipperCallerWardsSlot I) σ I = ⟨1⟩)
    (hkicksLt : (kickKicksWord σ I).toNat < UInt256.size - 1)
    (hfit : (kickNow48 I).toNat + (kickTauWord (kickAfterGuyMap σ I) I).toNat < 2 ^ 48)
    (hperm : I.perm = true) :
    let evm0 := initState σ σ₀ (Sat256.ofUInt256 g) A I
    let evmKicks := evm0.setStorage (evm0.storage.store ⟨6⟩ (kickIdWord σ I))
    let evmBid := evmKicks.setStorage (evmKicks.storage.store (bidBaseOfWord (kickIdWord σ I)) (kickBid I))
    let evmLot := evmBid.setStorage (evmBid.storage.store (bidSlotOfWord (kickIdWord σ I) ⟨1⟩) (kickLot I))
    let evmGuy := evmLot.setStorage (evmLot.storage.store (bidPackedSlotOfWord (kickIdWord σ I)) (setAddressOffset0Word
        (evmLot.storage.load (bidPackedSlotOfWord (kickIdWord σ I)))
        (solcSourceWord I)))
    let evmEnd := evmGuy.setStorage (evmGuy.storage.store (bidPackedSlotOfWord (kickIdWord σ I)) (setUint48Offset26Word
        (evmGuy.storage.load (bidPackedSlotOfWord (kickIdWord σ I)))
        (kickEndNewWord (kickAfterGuyMap σ I) I)))
    let evmUsr := evmEnd.setStorage (evmEnd.storage.store (bidSlotOfWord (kickIdWord σ I) ⟨3⟩) (setAddressOffset0Word
        (evmEnd.storage.load (bidSlotOfWord (kickIdWord σ I) ⟨3⟩))
        (kickUsrKey I)))
    let evmGal := evmUsr.setStorage (evmUsr.storage.store (bidSlotOfWord (kickIdWord σ I) ⟨4⟩) (setAddressOffset0Word
        (evmUsr.storage.load (bidSlotOfWord (kickIdWord σ I) ⟨4⟩))
        (kickGalKey I)))
    let evmTab := evmGal.setStorage (evmGal.storage.store (bidSlotOfWord (kickIdWord σ I) ⟨5⟩) (kickTab I))
    ExecBlock config { contract := contract, locals := kickLocals I } evm0
      ([ .require (.binary .eq (.env .callvalue) (.intLit 0)),
        .require kickAuthGuard,
        .require kickKicksGuard ] ++ kickStoragePrefixStmts)
      (.ok { contract := contract, locals := kickLocalsWithEnd σ I } evmTab) :=
  (flipperKickSourcePrefixSplit hwv hauth hkicksLt).1 hperm hfit

theorem flipperKickSourceBodyAdd48Overflow {σ σ₀ A I} {g : UInt256}
    (hwv : I.weiValue = ⟨0⟩)
    (hauth : solcSlotWordAt (flipperCallerWardsSlot I) σ I = ⟨1⟩)
    (hkicksLt : (kickKicksWord σ I).toNat < UInt256.size - 1)
    (hover :
      2 ^ 48 ≤ (kickNow48 I).toNat + (kickTauWord (kickAfterGuyMap σ I) I).toNat)
    (hperm : I.perm = true) :
    let evm0 := initState σ σ₀ (Sat256.ofUInt256 g) A I
    ExecTransitionBody config contract evm0 (kickLocals I) kickTransition.body .reverted := by
  intro evm0
  let evmKicks := evm0.setStorage (evm0.storage.store ⟨6⟩ (kickIdWord σ I))
  let evmBid := evmKicks.setStorage (evmKicks.storage.store (bidBaseOfWord (kickIdWord σ I)) (kickBid I))
  let evmLot := evmBid.setStorage (evmBid.storage.store (bidSlotOfWord (kickIdWord σ I) ⟨1⟩) (kickLot I))
  let evmGuy := evmLot.setStorage (evmLot.storage.store (bidPackedSlotOfWord (kickIdWord σ I)) (setAddressOffset0Word
      (evmLot.storage.load (bidPackedSlotOfWord (kickIdWord σ I)))
      (solcSourceWord I)))
  have hauthEval := flipperAuthGuardEval_true
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := Sat256.ofUInt256 g)
    (locals := kickLocals I) (kickLocals_get_wards I) hauth
  have hkicksEval := evalExpr_kickKicksLtMax_true
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := Sat256.ofUInt256 g)
    (locals := kickLocals I) (kickLocals_get_kicks I) hkicksLt
  have hidEval := evalExpr_kickIdExpr (σ := σ)
    (σ₀ := σ₀) (A := A) (I := I) (g := Sat256.ofUInt256 g)
  have hidVar :
      evalExpr? config { contract := contract, locals := kickLocalsWithId σ I } evm0
        (.var "id") = .ok (.int (Int.ofNat (kickIdWord σ I).toNat)) := by
    rw [evalExpr?]
    change EvalResult.ofOption EvalError.unboundVariable
        ((kickLocalsWithId σ I).get? "id") =
      .ok (.int (Int.ofNat (kickIdWord σ I).toNat))
    rw [kickLocalsWithId_get_id]
    rfl
  have hbidVar :
      evalExpr? config { contract := contract, locals := kickLocalsWithId σ I } evmKicks
        (.var "bid") = .ok (.int (Int.ofNat (kickBid I).toNat)) := by
    rw [evalExpr?]
    change EvalResult.ofOption EvalError.unboundVariable
        ((kickLocalsWithId σ I).get? "bid") =
      .ok (.int (Int.ofNat (kickBid I).toNat))
    rw [kickLocalsWithId_get_bid]
    rfl
  have hlotVarId :
      evalExpr? config { contract := contract, locals := kickLocalsWithId σ I } evmBid
        (.var "lot") = .ok (.int (Int.ofNat (kickLot I).toNat)) := by
    rw [evalExpr?]
    change EvalResult.ofOption EvalError.unboundVariable
        ((kickLocalsWithId σ I).get? "lot") =
      .ok (.int (Int.ofNat (kickLot I).toNat))
    rw [kickLocalsWithId_get_lot]
    rfl
  have hsender :
      evalExpr? config { contract := contract, locals := kickLocalsWithId σ I } evmLot
        sender = .ok (.address I.source) := by
    simp [sender, evalExpr?, envValue, evmLot, evmBid, evmKicks, evm0, initState,
      setStorage_executionEnv]
    rfl
  have hletEnd :
      evalExpr? config { contract := contract, locals := kickLocalsWithId σ I } evmGuy
        (wrap48 (.binary .add now48 (.storage tauRef))) =
          .ok (.int (Int.ofNat (kickEndNewWord (kickAfterGuyMap σ I) I).toNat)) := by
    have hraw := evalExpr_kickEndNew_evm (evm := evmGuy) (locals := kickLocalsWithId σ I)
      (kickLocalsWithId_get_tau σ I)
    obtain ⟨mG, eG⟩ := kickGuy_maps (σ := σ) (I := I) (evm0 := evm0) rfl rfl rfl rfl rfl rfl
    rw [mG, eG] at hraw
    exact hraw
  have hge :
      evalExpr? config { contract := contract, locals := kickLocalsWithEnd σ I } evmGuy
        (.binary .ge (.var "end_") now48) = .ok (.bool false) := by
    exact evalExpr_kickEndNewGeNow_false_evm (evm := evmGuy) (σ := σ) (I := I)
      (by simp [evmGuy, evmLot, evmBid, evmKicks, evm0, initState,
        setStorage_executionEnv])
      hover
  have hassignKicks :
      assignStorageRef? config { contract := contract, locals := kickLocalsWithId σ I } evm0
        .storage kicksRef (.int (Int.ofNat (kickIdWord σ I).toNat)) =
          .ok ({ contract := contract, locals := kickLocalsWithId σ I }, evmKicks) := by
    simpa [evmKicks] using assign_kickKicksStorage evm0 σ I
  have hassignBid :
      assignStorageRef? config { contract := contract, locals := kickLocalsWithId σ I } evmKicks
        .storage (bidsF (.var "id") "bid") (.int (Int.ofNat (kickBid I).toNat)) =
          .ok ({ contract := contract, locals := kickLocalsWithId σ I }, evmBid) := by
    simpa [evmBid, evmKicks, evm0, initState, setStorage_executionEnv] using
      assign_kickBidStorage evmKicks σ I
      (kickLocalsWithId_get_id σ I) (kickLocalsWithId_get_bids σ I)
  have hassignLot :
      assignStorageRef? config { contract := contract, locals := kickLocalsWithId σ I } evmBid
        .storage (bidsF (.var "id") "lot") (.int (Int.ofNat (kickLot I).toNat)) =
          .ok ({ contract := contract, locals := kickLocalsWithId σ I }, evmLot) := by
    simpa [evmLot, evmBid, evmKicks, evm0, initState, setStorage_executionEnv] using
      assign_kickLotStorage evmBid σ I
      (kickLocalsWithId_get_id σ I) (kickLocalsWithId_get_bids σ I)
  have hassignGuy :
      assignStorageRef? config { contract := contract, locals := kickLocalsWithId σ I } evmLot
        .storage (bidsF (.var "id") "guy") (.address I.source) =
          .ok ({ contract := contract, locals := kickLocalsWithId σ I }, evmGuy) := by
    simpa [evmGuy, evmLot, evmBid, evmKicks, evm0, initState,
      setStorage_executionEnv] using assign_kickGuyStorage evmLot σ I
      (kickLocalsWithId_get_id σ I) (kickLocalsWithId_get_bids σ I)
  have hprefix :
      ExecBlock config { contract := contract, locals := kickLocals I } evm0
        ([ .require (.binary .eq (.env .callvalue) (.intLit 0)),
          .require kickAuthGuard,
          .require kickKicksGuard ] ++ kickStoragePrefixStmts)
        .reverted := by
    simp only [kickStoragePrefixStmts, checkedAdd48Into, List.cons_append, List.nil_append]
    refine ExecBlock.consNormal (ExecStmt.requireTrue ?_) ?_
    · exact evalCallvalueEq_true (by simp [evm0, initState]; exact hwv)
    refine ExecBlock.consNormal (ExecStmt.requireTrue ?_) ?_
    · simpa [kickAuthGuard] using hauthEval
    refine ExecBlock.consNormal (ExecStmt.requireTrue ?_) ?_
    · simpa [kickKicksGuard] using hkicksEval
    refine ExecBlock.consNormal (ExecStmt.letDecl hidEval) ?_
    refine ExecBlock.consNormal (ExecStmt.assign (hperm := Or.inr hperm) hidVar hassignKicks) ?_
    refine ExecBlock.consNormal (ExecStmt.assign (hperm := Or.inr (by simpa only [evmKicks, evm0, initState, setStorage_executionEnv] using hperm)) hbidVar hassignBid) ?_
    refine ExecBlock.consNormal (ExecStmt.assign (hperm := Or.inr (by simpa only [evmKicks, evmBid, evm0, initState, setStorage_executionEnv] using hperm)) hlotVarId hassignLot) ?_
    refine ExecBlock.consNormal (ExecStmt.assign (hperm := Or.inr (by simpa only [evmKicks, evmBid, evmLot, evm0, initState, setStorage_executionEnv] using hperm)) hsender hassignGuy) ?_
    refine ExecBlock.consNormal (ExecStmt.letDecl hletEnd) ?_
    exact ExecBlock.consRevert (ExecStmt.requireFalse hge)
  have hblock :
      ExecBlock config { contract := contract, locals := kickLocals I } evm0
        kickTransition.body .reverted := by
    have hjoined :
        ExecBlock config { contract := contract, locals := kickLocals I } evm0
          (([ .require (.binary .eq (.env .callvalue) (.intLit 0)),
            .require kickAuthGuard,
            .require kickKicksGuard ] ++ kickStoragePrefixStmts) ++
          (checkedExternalCallStmts (.storage vatRef) "flux" (.intLit 0)
            [.storage ilkRef, sender, thisAddr, .var "lot"] "_fluxRet" ++
          [ .return [.var "id"] ]))
          .reverted := by
      exact execBlock_append_term (s2 :=
        checkedExternalCallStmts (.storage vatRef) "flux" (.intLit 0)
          [.storage ilkRef, sender, thisAddr, .var "lot"] "_fluxRet" ++
        [ .return [.var "id"] ])
        hprefix (by intro f' e' h; cases h)
    simpa [kickTransition_body_eq, nonpayable, auth, kickAfterAuthStmts,
      kickAfterKicksStmts, kickStoragePrefixStmts, checkedExternalCallStmts, List.append_assoc]
      using hjoined
  exact ExecFuncBody.execBlockRevert hblock

theorem flipperKickSourceBodyVatNoCode {σ σ₀ A I} {g : UInt256}
    (hwv : I.weiValue = ⟨0⟩)
    (hauth : solcSlotWordAt (flipperCallerWardsSlot I) σ I = ⟨1⟩)
    (hkicksLt : (kickKicksWord σ I).toNat < UInt256.size - 1)
    (hfit : (kickNow48 I).toNat + (kickTauWord (kickAfterGuyMap σ I) I).toNat < 2 ^ 48)
    (hvatNoCode :
      (UInt256.ofNat
          (((initState (kickAfterTabMap σ I) σ₀ (Sat256.ofUInt256 g) A I)
            |>.lookupAccount (flipperVatAddress (kickAfterTabMap σ I) I)).option 0
            (fun acc => acc.code.size))).toNat = 0)
    (hperm : I.perm = true) :
    let evm0 := initState σ σ₀ (Sat256.ofUInt256 g) A I
    ExecTransitionBody config contract evm0 (kickLocals I) kickTransition.body .reverted := by
  intro evm0
  let evmKicks := evm0.setStorage (evm0.storage.store ⟨6⟩ (kickIdWord σ I))
  let evmBid := evmKicks.setStorage (evmKicks.storage.store (bidBaseOfWord (kickIdWord σ I)) (kickBid I))
  let evmLot := evmBid.setStorage (evmBid.storage.store (bidSlotOfWord (kickIdWord σ I) ⟨1⟩) (kickLot I))
  let evmGuy := evmLot.setStorage (evmLot.storage.store (bidPackedSlotOfWord (kickIdWord σ I)) (setAddressOffset0Word
      (evmLot.storage.load (bidPackedSlotOfWord (kickIdWord σ I)))
      (solcSourceWord I)))
  let evmEnd := evmGuy.setStorage (evmGuy.storage.store (bidPackedSlotOfWord (kickIdWord σ I)) (setUint48Offset26Word
      (evmGuy.storage.load (bidPackedSlotOfWord (kickIdWord σ I)))
      (kickEndNewWord (kickAfterGuyMap σ I) I)))
  let evmUsr := evmEnd.setStorage (evmEnd.storage.store (bidSlotOfWord (kickIdWord σ I) ⟨3⟩) (setAddressOffset0Word
      (evmEnd.storage.load (bidSlotOfWord (kickIdWord σ I) ⟨3⟩))
      (kickUsrKey I)))
  let evmGal := evmUsr.setStorage (evmUsr.storage.store (bidSlotOfWord (kickIdWord σ I) ⟨4⟩) (setAddressOffset0Word
      (evmUsr.storage.load (bidSlotOfWord (kickIdWord σ I) ⟨4⟩))
      (kickGalKey I)))
  let evmTab := evmGal.setStorage (evmGal.storage.store (bidSlotOfWord (kickIdWord σ I) ⟨5⟩) (kickTab I))
  have hevmtab : evmTab = { evm0 with accountMap := kickAfterTabMap σ I } := by
    simpa [evm0, evmKicks, evmBid, evmLot, evmGuy, evmEnd, evmUsr, evmGal, evmTab] using
      (flipperKickSourceTabState_eq (σ := σ)
        (σ₀ := σ₀) (A := A) (I := I) (g := g))
  have hprefix :
      ExecBlock config { contract := contract, locals := kickLocals I } evm0
        ([ .require (.binary .eq (.env .callvalue) (.intLit 0)),
          .require kickAuthGuard,
          .require kickKicksGuard ] ++ kickStoragePrefixStmts)
        (.ok { contract := contract, locals := kickLocalsWithEnd σ I } evmTab) := by
    simpa [evm0, evmKicks, evmBid, evmLot, evmGuy, evmEnd, evmUsr, evmGal, evmTab] using
      flipperKickSourcePrefix (hperm := by assumption) (σ := σ) (σ₀ := σ₀)
        (A := A) (I := I) (g := g) hwv hauth hkicksLt hfit
  have hvat :
      evalExpr? config { contract := contract, locals := kickLocalsWithEnd σ I } evmTab
        (.storage vatRef) =
        .ok (.address (flipperVatAddress evmTab.accountMap evmTab.executionEnv)) := by
    exact evalExpr_flipperStorageVatOfLocals (kickLocalsWithEnd_get_vat σ I)
  have hguardVat :
      evalExpr? config { contract := contract, locals := kickLocalsWithEnd σ I } evmTab
        (.binary .gt (.extCodeSize (.storage vatRef)) (.intLit 0)) = .ok (.bool false) := by
    apply evalExpr_flipperVatCodeGuard_false_ofLocals hvat
    rw [hevmtab]
    simpa [evm0, initState] using hvatNoCode
  have hvatBlock :
      ExecBlock config { contract := contract, locals := kickLocalsWithEnd σ I } evmTab
        (checkedExternalCallStmts (.storage vatRef) "flux" (.intLit 0)
          [.storage ilkRef, sender, thisAddr, .var "lot"] "_fluxRet")
        .reverted := by
    simpa [checkedExternalCallStmts] using
      checkedExternalCallNoCode (cfg := config) (C := contract) (evm := evmTab)
        (locals := kickLocalsWithEnd σ I) (receiver := .storage vatRef)
        (retVar := "_fluxRet") (name := "flux") (sendVal := 0)
        (args := [.storage ilkRef, sender, thisAddr, .var "lot"]) hguardVat
  have htail :
      ExecBlock config { contract := contract, locals := kickLocalsWithEnd σ I } evmTab
        (checkedExternalCallStmts (.storage vatRef) "flux" (.intLit 0)
          [.storage ilkRef, sender, thisAddr, .var "lot"] "_fluxRet" ++
        [ .return [.var "id"] ])
        .reverted := by
    exact execBlock_append_term (s2 := [ .return [.var "id"] ])
      hvatBlock (by intro f' e' h; cases h)
  have hblock :
      ExecBlock config { contract := contract, locals := kickLocals I } evm0
        kickTransition.body .reverted := by
    have hjoined :
        ExecBlock config { contract := contract, locals := kickLocals I } evm0
          (([ .require (.binary .eq (.env .callvalue) (.intLit 0)),
            .require kickAuthGuard,
            .require kickKicksGuard ] ++ kickStoragePrefixStmts) ++
          (checkedExternalCallStmts (.storage vatRef) "flux" (.intLit 0)
            [.storage ilkRef, sender, thisAddr, .var "lot"] "_fluxRet" ++
          [ .return [.var "id"] ]))
          .reverted := by
      exact execBlock_append hprefix htail
    simpa [kickTransition_body_eq, nonpayable, auth, kickAfterAuthStmts,
      kickAfterKicksStmts, kickStoragePrefixStmts, checkedExternalCallStmts, List.append_assoc]
      using hjoined
  exact ExecFuncBody.execBlockRevert hblock

theorem flipperKickSourceBodyVatCallFailure {σ σ₀ A I} {g : UInt256}
    {evmVat : EVM.State} {outVat : ByteArray}
    (hwv : I.weiValue = ⟨0⟩)
    (hauth : solcSlotWordAt (flipperCallerWardsSlot I) σ I = ⟨1⟩)
    (hkicksLt : (kickKicksWord σ I).toNat < UInt256.size - 1)
    (hfit : (kickNow48 I).toNat + (kickTauWord (kickAfterGuyMap σ I) I).toNat < 2 ^ 48)
    (hvatCode :
      let evmTab := { initState σ σ₀ (Sat256.ofUInt256 g) A I with
        accountMap := kickAfterTabMap σ I }
      0 <
        (UInt256.ofNat
          ((evmTab.lookupAccount (flipperVatAddress evmTab.accountMap evmTab.executionEnv)).option
            0 (fun acc => acc.code.size))).toNat)
    (hcallVat :
      let evmTab := { initState σ σ₀ (Sat256.ofUInt256 g) A I with
        accountMap := kickAfterTabMap σ I }
      typedCallViaEVM config evmTab
        (EVM.address (flipperVatAddress evmTab.accountMap evmTab.executionEnv)) "flux" 0
        (kickFluxArgValsOf evmTab) (false, evmVat, outVat) true)
    (hperm : I.perm = true) :
    let evm0 := initState σ σ₀ (Sat256.ofUInt256 g) A I
    ExecTransitionBody config contract evm0 (kickLocals I) kickTransition.body .reverted := by
  intro evm0
  let evmKicks := evm0.setStorage (evm0.storage.store ⟨6⟩ (kickIdWord σ I))
  let evmBid := evmKicks.setStorage (evmKicks.storage.store (bidBaseOfWord (kickIdWord σ I)) (kickBid I))
  let evmLot := evmBid.setStorage (evmBid.storage.store (bidSlotOfWord (kickIdWord σ I) ⟨1⟩) (kickLot I))
  let evmGuy := evmLot.setStorage (evmLot.storage.store (bidPackedSlotOfWord (kickIdWord σ I)) (setAddressOffset0Word
      (evmLot.storage.load (bidPackedSlotOfWord (kickIdWord σ I)))
      (solcSourceWord I)))
  let evmEnd := evmGuy.setStorage (evmGuy.storage.store (bidPackedSlotOfWord (kickIdWord σ I)) (setUint48Offset26Word
      (evmGuy.storage.load (bidPackedSlotOfWord (kickIdWord σ I)))
      (kickEndNewWord (kickAfterGuyMap σ I) I)))
  let evmUsr := evmEnd.setStorage (evmEnd.storage.store (bidSlotOfWord (kickIdWord σ I) ⟨3⟩) (setAddressOffset0Word
      (evmEnd.storage.load (bidSlotOfWord (kickIdWord σ I) ⟨3⟩))
      (kickUsrKey I)))
  let evmGal := evmUsr.setStorage (evmUsr.storage.store (bidSlotOfWord (kickIdWord σ I) ⟨4⟩) (setAddressOffset0Word
      (evmUsr.storage.load (bidSlotOfWord (kickIdWord σ I) ⟨4⟩))
      (kickGalKey I)))
  let evmTab := evmGal.setStorage (evmGal.storage.store (bidSlotOfWord (kickIdWord σ I) ⟨5⟩) (kickTab I))
  have hevmtab : evmTab = { evm0 with accountMap := kickAfterTabMap σ I } := by
    simpa [evm0, evmKicks, evmBid, evmLot, evmGuy, evmEnd, evmUsr, evmGal, evmTab] using
      (flipperKickSourceTabState_eq (σ := σ)
        (σ₀ := σ₀) (A := A) (I := I) (g := g))
  have hprefix :
      ExecBlock config { contract := contract, locals := kickLocals I } evm0
        ([ .require (.binary .eq (.env .callvalue) (.intLit 0)),
          .require kickAuthGuard,
          .require kickKicksGuard ] ++ kickStoragePrefixStmts)
        (.ok { contract := contract, locals := kickLocalsWithEnd σ I } evmTab) := by
    simpa [evm0, evmKicks, evmBid, evmLot, evmGuy, evmEnd, evmUsr, evmGal, evmTab] using
      flipperKickSourcePrefix (hperm := by assumption) (σ := σ) (σ₀ := σ₀)
        (A := A) (I := I) (g := g) hwv hauth hkicksLt hfit
  have hvat :
      evalExpr? config { contract := contract, locals := kickLocalsWithEnd σ I } evmTab
        (.storage vatRef) =
        .ok (.address (flipperVatAddress evmTab.accountMap evmTab.executionEnv)) := by
    exact evalExpr_flipperStorageVatOfLocals (kickLocalsWithEnd_get_vat σ I)
  have hguardVat :
      evalExpr? config { contract := contract, locals := kickLocalsWithEnd σ I } evmTab
        (.binary .gt (.extCodeSize (.storage vatRef)) (.intLit 0)) = .ok (.bool true) := by
    apply evalExpr_flipperVatCodeGuard_true_ofLocals hvat
    rw [hevmtab]
    simpa [evm0] using hvatCode
  have hargsVat :
      evalExprs? config { contract := contract, locals := kickLocalsWithEnd σ I } evmTab
        [.storage ilkRef, sender, thisAddr, .var "lot"] = .ok (kickFluxArgValsOf evmTab) := by
    exact evalExprs_kickFluxArgs_ofLocals (kickLocalsWithEnd_get_ilk σ I)
      (by
        simpa [evmTab, evmGal, evmUsr, evmEnd, evmGuy, evmLot, evmBid, evmKicks,
          evm0, initState, setStorage_executionEnv] using kickLocalsWithEnd_get_lot σ I)
  have hcallVat' :
      typedCallViaEVM config evmTab
        (EVM.address (flipperVatAddress evmTab.accountMap evmTab.executionEnv)) "flux" 0
        (kickFluxArgValsOf evmTab) (false, evmVat, outVat) true := by
    rw [hevmtab]
    simpa [evm0] using hcallVat
  have hvatBlock :
      ExecBlock config { contract := contract, locals := kickLocalsWithEnd σ I } evmTab
        (checkedExternalCallStmts (.storage vatRef) "flux" (.intLit 0)
          [.storage ilkRef, sender, thisAddr, .var "lot"] "_fluxRet")
        .reverted := by
    simpa [checkedExternalCallStmts] using
      checkedExternalCallFailure (hperm := by first | exact Or.inl rfl | assumption | exact Or.inr ‹_›) (cfg := config) (C := contract) (evm := evmTab)
        (evm' := evmVat) (locals := kickLocalsWithEnd σ I) (receiver := .storage vatRef)
        (retVar := "_fluxRet") (name := "flux")
        (target := flipperVatAddress evmTab.accountMap evmTab.executionEnv) (sendVal := 0)
        (args := [.storage ilkRef, sender, thisAddr, .var "lot"])
        (argVals := kickFluxArgValsOf evmTab) (out := outVat) (perm := true)
        hguardVat hvat hargsVat hcallVat'
  have htail :
      ExecBlock config { contract := contract, locals := kickLocalsWithEnd σ I } evmTab
        (checkedExternalCallStmts (.storage vatRef) "flux" (.intLit 0)
          [.storage ilkRef, sender, thisAddr, .var "lot"] "_fluxRet" ++
        [ .return [.var "id"] ])
        .reverted := by
    exact execBlock_append_term (s2 := [ .return [.var "id"] ])
      hvatBlock (by intro f' e' h; cases h)
  have hblock :
      ExecBlock config { contract := contract, locals := kickLocals I } evm0
        kickTransition.body .reverted := by
    have hjoined :
        ExecBlock config { contract := contract, locals := kickLocals I } evm0
          (([ .require (.binary .eq (.env .callvalue) (.intLit 0)),
            .require kickAuthGuard,
            .require kickKicksGuard ] ++ kickStoragePrefixStmts) ++
          (checkedExternalCallStmts (.storage vatRef) "flux" (.intLit 0)
            [.storage ilkRef, sender, thisAddr, .var "lot"] "_fluxRet" ++
          [ .return [.var "id"] ]))
          .reverted := by
      exact execBlock_append hprefix htail
    simpa [kickTransition_body_eq, nonpayable, auth, kickAfterAuthStmts,
      kickAfterKicksStmts, kickStoragePrefixStmts, checkedExternalCallStmts, List.append_assoc]
      using hjoined
  exact ExecFuncBody.execBlockRevert hblock

theorem flipperKickSourceBodySuccess {σ σ₀ A I} {g : UInt256}
    {evmVat : EVM.State} {outVat : ByteArray}
    (hwv : I.weiValue = ⟨0⟩)
    (hauth : solcSlotWordAt (flipperCallerWardsSlot I) σ I = ⟨1⟩)
    (hkicksLt : (kickKicksWord σ I).toNat < UInt256.size - 1)
    (hfit : (kickNow48 I).toNat + (kickTauWord (kickAfterGuyMap σ I) I).toNat < 2 ^ 48)
    (hvatCode :
      let evmTab := { initState σ σ₀ (Sat256.ofUInt256 g) A I with
        accountMap := kickAfterTabMap σ I }
      0 <
        (UInt256.ofNat
          ((evmTab.lookupAccount (flipperVatAddress evmTab.accountMap evmTab.executionEnv)).option
            0 (fun acc => acc.code.size))).toNat)
    (hcallVat :
      let evmTab := { initState σ σ₀ (Sat256.ofUInt256 g) A I with
        accountMap := kickAfterTabMap σ I }
      typedCallViaEVM config evmTab
        (EVM.address (flipperVatAddress evmTab.accountMap evmTab.executionEnv)) "flux" 0
        (kickFluxArgValsOf evmTab) (true, evmVat, outVat) true)
    (hperm : I.perm = true) :
    let evm0 := initState σ σ₀ (Sat256.ofUInt256 g) A I
    ExecTransitionBody config contract evm0 (kickLocals I) kickTransition.body
      (.returned { contract := contract, locals := kickLocalsAfterFlux σ I } evmVat
        (some [.int (Int.ofNat (kickIdWord σ I).toNat)])) := by
  intro evm0
  let evmKicks := evm0.setStorage (evm0.storage.store ⟨6⟩ (kickIdWord σ I))
  let evmBid := evmKicks.setStorage (evmKicks.storage.store (bidBaseOfWord (kickIdWord σ I)) (kickBid I))
  let evmLot := evmBid.setStorage (evmBid.storage.store (bidSlotOfWord (kickIdWord σ I) ⟨1⟩) (kickLot I))
  let evmGuy := evmLot.setStorage (evmLot.storage.store (bidPackedSlotOfWord (kickIdWord σ I)) (setAddressOffset0Word
      (evmLot.storage.load (bidPackedSlotOfWord (kickIdWord σ I)))
      (solcSourceWord I)))
  let evmEnd := evmGuy.setStorage (evmGuy.storage.store (bidPackedSlotOfWord (kickIdWord σ I)) (setUint48Offset26Word
      (evmGuy.storage.load (bidPackedSlotOfWord (kickIdWord σ I)))
      (kickEndNewWord (kickAfterGuyMap σ I) I)))
  let evmUsr := evmEnd.setStorage (evmEnd.storage.store (bidSlotOfWord (kickIdWord σ I) ⟨3⟩) (setAddressOffset0Word
      (evmEnd.storage.load (bidSlotOfWord (kickIdWord σ I) ⟨3⟩))
      (kickUsrKey I)))
  let evmGal := evmUsr.setStorage (evmUsr.storage.store (bidSlotOfWord (kickIdWord σ I) ⟨4⟩) (setAddressOffset0Word
      (evmUsr.storage.load (bidSlotOfWord (kickIdWord σ I) ⟨4⟩))
      (kickGalKey I)))
  let evmTab := evmGal.setStorage (evmGal.storage.store (bidSlotOfWord (kickIdWord σ I) ⟨5⟩) (kickTab I))
  have hevmtab : evmTab = { evm0 with accountMap := kickAfterTabMap σ I } := by
    simpa [evm0, evmKicks, evmBid, evmLot, evmGuy, evmEnd, evmUsr, evmGal, evmTab] using
      (flipperKickSourceTabState_eq (σ := σ)
        (σ₀ := σ₀) (A := A) (I := I) (g := g))
  have hprefix :
      ExecBlock config { contract := contract, locals := kickLocals I } evm0
        ([ .require (.binary .eq (.env .callvalue) (.intLit 0)),
          .require kickAuthGuard,
          .require kickKicksGuard ] ++ kickStoragePrefixStmts)
        (.ok { contract := contract, locals := kickLocalsWithEnd σ I } evmTab) := by
    simpa [evm0, evmKicks, evmBid, evmLot, evmGuy, evmEnd, evmUsr, evmGal, evmTab] using
      flipperKickSourcePrefix (hperm := by assumption) (σ := σ) (σ₀ := σ₀)
        (A := A) (I := I) (g := g) hwv hauth hkicksLt hfit
  have hvat :
      evalExpr? config { contract := contract, locals := kickLocalsWithEnd σ I } evmTab
        (.storage vatRef) =
        .ok (.address (flipperVatAddress evmTab.accountMap evmTab.executionEnv)) := by
    exact evalExpr_flipperStorageVatOfLocals (kickLocalsWithEnd_get_vat σ I)
  have hguardVat :
      evalExpr? config { contract := contract, locals := kickLocalsWithEnd σ I } evmTab
        (.binary .gt (.extCodeSize (.storage vatRef)) (.intLit 0)) = .ok (.bool true) := by
    apply evalExpr_flipperVatCodeGuard_true_ofLocals hvat
    rw [hevmtab]
    simpa [evm0] using hvatCode
  have hargsVat :
      evalExprs? config { contract := contract, locals := kickLocalsWithEnd σ I } evmTab
        [.storage ilkRef, sender, thisAddr, .var "lot"] = .ok (kickFluxArgValsOf evmTab) := by
    exact evalExprs_kickFluxArgs_ofLocals (kickLocalsWithEnd_get_ilk σ I)
      (by
        simpa [evmTab, evmGal, evmUsr, evmEnd, evmGuy, evmLot, evmBid, evmKicks,
          evm0, initState, setStorage_executionEnv] using kickLocalsWithEnd_get_lot σ I)
  have hcallVat' :
      typedCallViaEVM config evmTab
        (EVM.address (flipperVatAddress evmTab.accountMap evmTab.executionEnv)) "flux" 0
        (kickFluxArgValsOf evmTab) (true, evmVat, outVat) true := by
    rw [hevmtab]
    simpa [evm0] using hcallVat
  have hdecVat : config.externalABI.decode? "flux" outVat = some [] := by
    simp [config, externalABI, decodeVoid?]
  have hvatBlock :
      ExecBlock config { contract := contract, locals := kickLocalsWithEnd σ I } evmTab
        (checkedExternalCallStmts (.storage vatRef) "flux" (.intLit 0)
          [.storage ilkRef, sender, thisAddr, .var "lot"] "_fluxRet")
        (.ok { contract := contract, locals := kickLocalsAfterFlux σ I } evmVat) := by
    simpa [checkedExternalCallStmts, kickLocalsAfterFlux] using
      checkedExternalCallSuccess (hperm := by first | exact Or.inl rfl | assumption | exact Or.inr ‹_›) (cfg := config) (C := contract) (evm := evmTab)
        (evm' := evmVat) (locals := kickLocalsWithEnd σ I) (receiver := .storage vatRef)
        (retVar := "_fluxRet") (name := "flux")
        (target := flipperVatAddress evmTab.accountMap evmTab.executionEnv) (sendVal := 0)
        (args := [.storage ilkRef, sender, thisAddr, .var "lot"])
        (argVals := kickFluxArgValsOf evmTab) (out := outVat) (perm := true) (value := [])
        hguardVat hvat hargsVat hcallVat' hdecVat
  have hidReturn :
      evalExpr? config { contract := contract, locals := kickLocalsAfterFlux σ I } evmVat
        (.var "id") = .ok (.int (Int.ofNat (kickIdWord σ I).toNat)) := by
    rw [evalExpr?]
    change EvalResult.ofOption EvalError.unboundVariable
        ((kickLocalsAfterFlux σ I).get? "id") =
      .ok (.int (Int.ofNat (kickIdWord σ I).toNat))
    rw [kickLocalsAfterFlux_get_id]
    rfl
  have hreturn :
      ExecBlock config { contract := contract, locals := kickLocalsAfterFlux σ I } evmVat
        [ .return [.var "id"] ]
        (.returned { contract := contract, locals := kickLocalsAfterFlux σ I } evmVat
          (some [.int (Int.ofNat (kickIdWord σ I).toNat)])) := by
    exact ExecBlock.consReturn (ExecStmt.return (evalExprs?_singleton hidReturn))
  have htail :
      ExecBlock config { contract := contract, locals := kickLocalsWithEnd σ I } evmTab
        (checkedExternalCallStmts (.storage vatRef) "flux" (.intLit 0)
          [.storage ilkRef, sender, thisAddr, .var "lot"] "_fluxRet" ++
        [ .return [.var "id"] ])
        (.returned { contract := contract, locals := kickLocalsAfterFlux σ I } evmVat
          (some [.int (Int.ofNat (kickIdWord σ I).toNat)])) := by
    exact execBlock_append hvatBlock hreturn
  have hblock :
      ExecBlock config { contract := contract, locals := kickLocals I } evm0
        kickTransition.body
        (.returned { contract := contract, locals := kickLocalsAfterFlux σ I } evmVat
          (some [.int (Int.ofNat (kickIdWord σ I).toNat)])) := by
    have hjoined :
        ExecBlock config { contract := contract, locals := kickLocals I } evm0
          (([ .require (.binary .eq (.env .callvalue) (.intLit 0)),
            .require kickAuthGuard,
            .require kickKicksGuard ] ++ kickStoragePrefixStmts) ++
          (checkedExternalCallStmts (.storage vatRef) "flux" (.intLit 0)
            [.storage ilkRef, sender, thisAddr, .var "lot"] "_fluxRet" ++
          [ .return [.var "id"] ]))
          (.returned { contract := contract, locals := kickLocalsAfterFlux σ I } evmVat
            (some [.int (Int.ofNat (kickIdWord σ I).toNat)])) := by
      exact execBlock_append hprefix htail
    simpa [kickTransition_body_eq, nonpayable, auth, kickAfterAuthStmts,
      kickAfterKicksStmts, kickStoragePrefixStmts, checkedExternalCallStmts, List.append_assoc]
      using hjoined
  exact ExecFuncBody.execBlockRet hblock

theorem flipperKickBodyCore {σ σ₀ A I} {g : UInt256}
    (hcode : I.code = flipperBytecode)
    (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I (flipperSelBytes 9)) :
    runtimeRefinementFor config contract σ σ₀ g A I := by
  by_cases hsz164 : 164 ≤ I.calldata.size
  · have hsz4 : 4 ≤ I.calldata.size :=
      calldata_size_ge_of_selIs I (flipperSelBytes 9) rfl hsel
    have hdispatch : dispatchMsg contract I.calldata = some kickTransition :=
      flipperDispatchKick hsel
    have hreach := flipperReachKickBody
      (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := Sat256.ofUInt256 g)
      hcode hwv hsz4 hsize hsel
    have hdecode := flipperDecode_kick_ok (I := I) hsz164
    obtain ⟨_, _, hdecoded⟩ := flipperKickX_decoded (g := Sat256.ofUInt256 g)
      hsz164 hsize hreach
    let callerSlot := flipperCallerWardsSlot I
    by_cases hauthEvm : solcSlotWordAt callerSlot σ I = ⟨1⟩
    · have hauthStele : solcSlotWordAt callerSlot σ I = ⟨1⟩ := hauthEvm
      obtain ⟨_, _, hafterAuth⟩ := flipperKickX_authOk (I := I) hauthEvm hdecoded
      by_cases hkicksLt : (kickKicksWord σ I).toNat < UInt256.size - 1
      · have hkicksWord : kickKicksWord σ I = kickKicksWord σ I := rfl
        have hidWord : kickIdWord σ I = kickIdWord σ I := by
          simp [kickIdWord, hkicksWord]
        have hkicksLtStele : (kickKicksWord σ I).toNat < UInt256.size - 1 := by
          simpa [← hkicksWord] using hkicksLt
        rcases flipperKickX_toAdd48Split hkicksLt hafterAuth with
            ⟨hperm, _, _, rd6272⟩ | ⟨hperm, hstatic⟩
        swap
        · let evm0 := initState σ σ₀ (Sat256.ofUInt256 g) A I
          have hprefix := (flipperKickSourcePrefixSplit
            (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g)
            hwv hauthStele hkicksLtStele).2 hperm
          have hjoined : ExecBlock config { contract := contract, locals := kickLocals I }
              evm0 (([.require (.binary .eq (.env .callvalue) (.intLit 0)),
                .require kickAuthGuard, .require kickKicksGuard] ++ kickStoragePrefixStmts) ++
                (checkedExternalCallStmts (.storage vatRef) "flux" (.intLit 0)
                  [.storage ilkRef, sender, thisAddr, .var "lot"] "_fluxRet" ++
                  [.return [.var "id"]])) .staticViolation :=
            execBlock_append_term hprefix (by intro _ _ h; cases h)
          have hsource : ExecTransitionBody config contract evm0 (kickLocals I)
              kickTransition.body .staticViolation := by
            apply ExecFuncBody.execBlockStatic
            simpa [kickTransition_body_eq, nonpayable, auth, kickAfterAuthStmts,
              kickAfterKicksStmts, kickStoragePrefixStmts, checkedExternalCallStmts,
              List.append_assoc] using hjoined
          exact hstatic.reEquivStaticHalt hcode hdispatch hdecode hsource
        have hAccountsKicks :
            Eq (kickAfterKicksMap σ I) (kickAfterKicksMap σ I) := rfl
        have hAccountsBid :
            Eq (kickAfterBidMap σ I) (kickAfterBidMap σ I) := by
          rfl
        have hAccountsLot :
            Eq (kickAfterLotMap σ I) (kickAfterLotMap σ I) := by
          rfl
        have hPackedAfterLot :
            solcSlotWordAt (bidPackedSlotOfWord (kickIdWord σ I))
                (kickAfterLotMap σ I) I =
              solcSlotWordAt (bidPackedSlotOfWord (kickIdWord σ I))
                (kickAfterLotMap σ I) I := by
          rfl
        have hguyStoredEq : kickGuyStoredWord σ I = kickGuyStoredWord σ I := by
          simpa [kickGuyStoredWord, hidWord] using
            congrArg (fun old => setAddressOffset0Word old (solcSourceWord I)) hPackedAfterLot
        have hAccountsGuy :
            Eq (kickAfterGuyMap σ I) (kickAfterGuyMap σ I) := by
          rfl
        have htauEq :
            kickTauWord (kickAfterGuyMap σ I) I =
              kickTauWord (kickAfterGuyMap σ I) I := by
          have hslot :
              solcSlotWordAt ⟨5⟩ (kickAfterGuyMap σ I) I =
                solcSlotWordAt ⟨5⟩ (kickAfterGuyMap σ I) I := by
            rfl
          simp [kickTauWord, flipperUint48Offset6Word, hslot]
        by_cases hfitEvm :
            (kickNow48 I).toNat + (kickTauWord (kickAfterGuyMap σ I) I).toNat <
              2 ^ 48
        · have hfitStele :
              (kickNow48 I).toNat + (kickTauWord (kickAfterGuyMap σ I) I).toNat <
                2 ^ 48 := by
            simpa [← htauEq] using hfitEvm
          obtain ⟨_, _, rd2235⟩ := flipperKickX_add48Success hfitEvm rd6272
          obtain ⟨_, _, rd2293⟩ := test_flipperKickX_toEndStore hperm rd2235
          have hendNewEq :
              kickEndNewWord (kickAfterGuyMap σ I) I =
                kickEndNewWord (kickAfterGuyMap σ I) I := by
            simp [kickEndNewWord, htauEq]
          have hPackedAfterGuy :
              solcSlotWordAt (bidPackedSlotOfWord (kickIdWord σ I))
                  (kickAfterGuyMap σ I) I =
                solcSlotWordAt (bidPackedSlotOfWord (kickIdWord σ I))
                  (kickAfterGuyMap σ I) I := rfl
          have hendStoredEq :
              kickEndStoredWord (kickIdWord σ I) (kickAfterGuyMap σ I) I =
                kickEndStoredWord (kickIdWord σ I) (kickAfterGuyMap σ I) I := by
            simpa [kickEndStoredWord, hidWord, hendNewEq] using
              congrArg
                (fun old =>
                  setUint48Offset26Word old (kickEndNewWord (kickAfterGuyMap σ I) I))
                hPackedAfterGuy
          have hendStoredEqSteleId :
              kickEndStoredWord (kickIdWord σ I) (kickAfterGuyMap σ I) I =
                kickEndStoredWord (kickIdWord σ I) (kickAfterGuyMap σ I) I := by
            simpa [hidWord] using hendStoredEq
          have hAccountsEnd :
              Eq (kickAfterEndMap σ I) (kickAfterEndMap σ I) := rfl
          obtain ⟨_, _, rd2327⟩ := test_flipperKickX_toUsrStore hperm rd2293
          have hUsrSlotAfterEnd :
              solcSlotWordAt (bidSlotOfWord (kickIdWord σ I) ⟨3⟩)
                  (kickAfterEndMap σ I) I =
                solcSlotWordAt (bidSlotOfWord (kickIdWord σ I) ⟨3⟩)
                  (kickAfterEndMap σ I) I := by
            rfl
          have husrStoredEq : kickUsrStoredWord σ I = kickUsrStoredWord σ I := by
            simpa [kickUsrStoredWord, hidWord] using
              congrArg (fun old => setAddressOffset0Word old (kickUsrKey I)) hUsrSlotAfterEnd
          have hAccountsUsr :
              Eq (kickAfterUsrMap σ I) (kickAfterUsrMap σ I) := by
            rfl
          obtain ⟨_, _, rd2346⟩ := test_flipperKickX_toGalStore hperm rd2327
          have hGalSlotAfterUsr :
              solcSlotWordAt (bidSlotOfWord (kickIdWord σ I) ⟨4⟩)
                  (kickAfterUsrMap σ I) I =
                solcSlotWordAt (bidSlotOfWord (kickIdWord σ I) ⟨4⟩)
                  (kickAfterUsrMap σ I) I := by
            rfl
          have hgalStoredEq : kickGalStoredWord σ I = kickGalStoredWord σ I := by
            simpa [kickGalStoredWord, hidWord] using
              congrArg (fun old => setAddressOffset0Word old (kickGalKey I)) hGalSlotAfterUsr
          have hAccountsGal :
              Eq (kickAfterGalMap σ I) (kickAfterGalMap σ I) := by
            rfl
          obtain ⟨_, _, rd2354⟩ := test_flipperKickX_toTabStore hperm rd2346
          have hAccountsTab :
              Eq (kickAfterTabMap σ I) (kickAfterTabMap σ I) := by
            rfl
          by_cases hvatZero :
              Reasoning.Theory.extCodeSizeWord (kickAfterTabMap σ I)
                (flipperVatTargetWord (kickAfterTabMap σ I) I) = ⟨0⟩
          · have hvatZeroStele :
                Reasoning.Theory.extCodeSizeWord (kickAfterTabMap σ I)
                    (flipperVatTargetWord (kickAfterTabMap σ I) I) = ⟨0⟩ :=
              hvatZero
            have hvatNoCode :
                (UInt256.ofNat
                  (((initState (kickAfterTabMap σ I) σ₀
                      (Sat256.ofUInt256 g) A I).lookupAccount
                    (flipperVatAddress (kickAfterTabMap σ I) I)).option 0
                    (fun acc => acc.code.size))).toNat = 0 := by
              exact flipperVatCode_zero_of_codeSize_zero
                (σ := kickAfterTabMap σ I) (σ₀ := σ₀)
                (A := A) (I := I) (g := g) hvatZeroStele
            have hbody :
                ExecTransitionBody config contract
                  (initState σ σ₀ (Sat256.ofUInt256 g) A I)
                  (kickLocals I) kickTransition.body .reverted := by
              exact flipperKickSourceBodyVatNoCode (hperm := by assumption)
                (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g)
                hwv hauthStele hkicksLtStele hfitStele hvatNoCode
            exact (test_flipperKickX_vatNoCode hvatZero rd2354)
              |>.reEquivExecutionRevert hcode hdispatch hdecode hbody
          · have hvatNeStele :
                Reasoning.Theory.extCodeSizeWord (kickAfterTabMap σ I)
                    (flipperVatTargetWord (kickAfterTabMap σ I) I) ≠ ⟨0⟩ :=
              hvatZero
            have hvatCodeStele :
                0 <
                  (UInt256.ofNat
                    (((initState (kickAfterTabMap σ I) σ₀
                        (Sat256.ofUInt256 g) A I).lookupAccount
                      (flipperVatAddress (kickAfterTabMap σ I) I)).option 0
                      (fun acc => acc.code.size))).toNat := by
              exact flipperVatCode_pos_of_codeSize_ne_zero
                (σ := kickAfterTabMap σ I) (σ₀ := σ₀)
                (A := A) (I := I) (g := g) hvatNeStele
            by_cases hdepthLt : I.depth.val < 1024
            · obtain ⟨σ_vat, zVat, outVat, A_vat, k2438, C2438, rd2438,
                  hcallVatEvmRaw, houtVat⟩ :=
                test_flipperKickX_vatPostCall
                  (σbase := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g)
                  (Acur := A) hvatZero hperm hdepthLt rd2354
              let evmTabEvm : EVM.State :=
                { initState σ σ₀ (Sat256.ofUInt256 g) A I with
                  accountMap := kickAfterTabMap σ I }
              let evmTabStele : EVM.State := evmTabEvm
              let evmVatEvm : EVM.State :=
                { evmTabEvm with
                  accountMap := σ_vat, substate := A_vat }
              have hcallVatEvm :
                  typedCallViaEVM config evmTabEvm
                    (EVM.address (flipperVatAddress (kickAfterTabMap σ I) I)) "flux" 0
                    (kickFluxArgValsOf evmTabEvm) (zVat, evmVatEvm, outVat) true := by
                simpa [evmTabEvm, evmVatEvm] using hcallVatEvmRaw
              let evmVatStele : EVM.State := evmVatEvm
              have hcallVatStele :
                  typedCallViaEVM config evmTabStele
                    (EVM.address
                      (flipperVatAddress evmTabStele.accountMap evmTabStele.executionEnv))
                    "flux" 0 (kickFluxArgValsOf evmTabStele)
                    (zVat, evmVatStele, outVat) true := by
                simpa [evmTabStele, evmTabEvm, evmVatStele, evmVatEvm, initState]
                  using hcallVatEvm
              cases zVat
              · have hcallVatSteleFalse :
                    typedCallViaEVM config evmTabStele
                      (EVM.address
                        (flipperVatAddress evmTabStele.accountMap evmTabStele.executionEnv))
                      "flux" 0 (kickFluxArgValsOf evmTabStele)
                      (false, evmVatStele, outVat) true := by
                  exact hcallVatStele
                have hbody :
                    ExecTransitionBody config contract
                      (initState σ σ₀ (Sat256.ofUInt256 g) A I)
                      (kickLocals I) kickTransition.body .reverted := by
                  exact flipperKickSourceBodyVatCallFailure (hperm := by assumption)
                    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g)
                    (evmVat := evmVatStele) (outVat := outVat)
                    hwv hauthStele hkicksLtStele hfitStele hvatCodeStele hcallVatSteleFalse
                exact (test_flipperKickX_vatCallFailure (by simpa using rd2438) houtVat)
                  |>.reEquivExecutionRevert hcode hdispatch hdecode hbody
              · obtain ⟨_, _, rd2457⟩ :=
                  test_flipperKickX_vatCallSuccessToLogStart (by simpa using rd2438)
                have hret := test_flipperKickX_logAndReturn
                  (σmem := σ) (σcall := kickAfterTabMap σ I)
                  (σacc := σ_vat) (σ := σ) hperm rd2457
                have hcallVatSteleTrue :
                    typedCallViaEVM config evmTabStele
                      (EVM.address
                        (flipperVatAddress evmTabStele.accountMap evmTabStele.executionEnv))
                      "flux" 0 (kickFluxArgValsOf evmTabStele)
                      (true, evmVatStele, outVat) true := by
                  exact hcallVatStele
                have hbody :
                    ExecTransitionBody config contract
                      (initState σ σ₀ (Sat256.ofUInt256 g) A I)
                      (kickLocals I) kickTransition.body
                      (.returned { contract := contract, locals := kickLocalsAfterFlux σ I }
                        evmVatStele
                        (some [.int (Int.ofNat (kickIdWord σ I).toNat)])) := by
                  exact flipperKickSourceBodySuccess (hperm := by assumption)
                    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g)
                    (evmVat := evmVatStele) (outVat := outVat)
                    hwv hauthStele hkicksLtStele hfitStele hvatCodeStele hcallVatSteleTrue
                exact hret.reEquivExecutionGen hcode hdispatch hdecode hbody
                  (by rfl)
                  (by
                    rw [show kickTransition.returnType = [uint256] by rfl]
                    rw [hidWord]
                    exact returnEquiv_of_encode
                      (uint256ReturnEncoding (kickIdWord σ I)))
            · have hdepthEq : I.depth = (1024 : Fin 1025) := by
                apply Fin.ext
                have hle : 1024 ≤ I.depth.val := by omega
                exact Nat.le_antisymm (Nat.le_of_lt_succ I.depth.isLt) hle
              let evmTabStele : EVM.State :=
                { initState σ σ₀ (Sat256.ofUInt256 g) A I with
                  accountMap := kickAfterTabMap σ I }
              let targetStele : EVM.Address :=
                EVM.address (flipperVatAddress evmTabStele.accountMap evmTabStele.executionEnv)
              let evmVatStele : EVM.State :=
                { evmTabStele with substate := (evmTabStele.addAccessedAccount targetStele).substate }
              have hcallVatSteleFalse :
                  typedCallViaEVM config evmTabStele targetStele "flux" 0
                    (kickFluxArgValsOf evmTabStele)
                    (false, evmVatStele, ByteArray.empty) true := by
                refine ⟨(kickVatFluxCallMem σ (kickAfterTabMap σ I) I).readWithPadding
                  128 132, ?_, ?_⟩
                · simpa [evmTabStele, kickFluxArgValsOf, initState,
                    storage_load_eq_solcSlotWord] using
                    kickVatFluxCallMem_encode σ (kickAfterTabMap σ I) I
                · exact callViaEVM.callNotMade (evm := evmTabStele) (target := targetStele)
                    (value := 0)
                    (calldata :=
                      (kickVatFluxCallMem σ (kickAfterTabMap σ I) I).readWithPadding
                        128 132)
                    (A' := (evmTabStele.addAccessedAccount targetStele).substate)
                    (evm' := evmVatStele)
                    rfl rfl
                    (by
                      intro hcan
                      exact hcan.2 (by simpa [evmTabStele, initState] using hdepthEq))
              have hbody :
                  ExecTransitionBody config contract
                    (initState σ σ₀ (Sat256.ofUInt256 g) A I)
                    (kickLocals I) kickTransition.body .reverted := by
                simpa [evmTabStele, targetStele, evmVatStele] using
                  (flipperKickSourceBodyVatCallFailure (hperm := by assumption)
                    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g)
                    (evmVat := evmVatStele) (outVat := ByteArray.empty)
                    hwv hauthStele hkicksLtStele hfitStele hvatCodeStele hcallVatSteleFalse)
              exact (test_flipperKickX_vatCallDepthLimit hvatZero hdepthEq rd2354)
                |>.reEquivExecutionRevert hcode hdispatch hdecode hbody
        · have hoverEvm :
              2 ^ 48 ≤
                (kickNow48 I).toNat + (kickTauWord (kickAfterGuyMap σ I) I).toNat := by
            omega
          have hoverStele :
              2 ^ 48 ≤
                (kickNow48 I).toNat + (kickTauWord (kickAfterGuyMap σ I) I).toNat := by
            simpa [← htauEq] using hoverEvm
          have hbody :
              ExecTransitionBody config contract
                (initState σ σ₀ (Sat256.ofUInt256 g) A I)
                (kickLocals I) kickTransition.body .reverted := by
            exact flipperKickSourceBodyAdd48Overflow (hperm := by assumption)
              (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g)
              hwv hauthStele hkicksLtStele hoverStele
          exact (flipperKickX_add48Overflow hoverEvm rd6272)
            |>.reEquivExecutionRevert hcode hdispatch hdecode hbody
      · have hmaxEvm : UInt256.size - 1 ≤ (kickKicksWord σ I).toNat := by
          omega
        have hkicksWord : kickKicksWord σ I = kickKicksWord σ I := rfl
        have hmaxStele : UInt256.size - 1 ≤ (kickKicksWord σ I).toNat := by
          simpa [← hkicksWord] using hmaxEvm
        have hbody :
            ExecTransitionBody config contract
              (initState σ σ₀ (Sat256.ofUInt256 g) A I)
              (kickLocals I) kickTransition.body .reverted := by
          rw [kickTransition_body_eq]
          exact flipperKickSourceBodyKicksOverflow
            (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g)
            hwv hauthStele hmaxStele
        exact (flipperKickX_kicksOverflow hmaxEvm hafterAuth)
          |>.reEquivExecutionRevert hcode hdispatch hdecode hbody
    · have hauthStele : solcSlotWordAt callerSlot σ I ≠ ⟨1⟩ := by
        intro hstele
        exact hauthEvm hstele
      have hbody :
          ExecTransitionBody config contract
            (initState σ σ₀ (Sat256.ofUInt256 g) A I)
            (kickLocals I) kickTransition.body .reverted := by
        rw [kickTransition_body_eq]
        exact flipperKickSourceBodyAuthReverts
          (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g)
          hwv hauthStele
      exact (flipperKickX_authRevert (I := I) hauthEvm hdecoded)
        |>.reEquivExecutionRevert hcode hdispatch hdecode hbody
  · have hsz4 : 4 ≤ I.calldata.size :=
      calldata_size_ge_of_selIs I (flipperSelBytes 9) rfl hsel
    have hshort : I.calldata.size < 164 := by omega
    have hdispatch : dispatchMsg contract I.calldata = some kickTransition :=
      flipperDispatchKick hsel
    have hreach := flipperReachKickBody
      (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := Sat256.ofUInt256 g)
      hcode hwv hsz4 hsize hsel
    exact (flipperKickX_shortarg (g := Sat256.ofUInt256 g) hsz4 hsize hshort hreach)
      |>.reEquivDecodingFailed hcode hdispatch (flipperDecode_kick_none_short hsz4 hshort)

end Benchmarks.Dss.Flipper
