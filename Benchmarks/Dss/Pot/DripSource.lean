import Benchmarks.Dss.Pot.DripCommon

/-!
# MakerDAO/Sky DSS Pot `drip()` — Stele-source-side `ExecTransitionBody` leaf lemmas

For each control-flow leaf of `dripTransition.body`, a fact
`ExecTransitionBody config contract evm0 ∅ dripTransition.body <result>` where
`evm0 = initState σ σ₀ (Sat256.ofUInt256 g) A I`.

The `_rpow` result is supplied to the leaves as a hypothesis `hrpow` (the core obtains it from
`rpowFunctionCoupled`); the checked-arithmetic `_rmul`/`_sub`/`_mul` bodies are discharged with the
`Arith.lean` `ExecFuncBody` lemmas; and the external `vat.suck` call is supplied as a
`typedCallViaEVM` hypothesis.  The two storage `assign`s (`chi := tmp` slot 4, `rho := now` slot 7)
mutate the EVM state, so the later `Pie`/`vat`/`vow` reads are threaded through the twice-stored
state and reduced back to the original words with the storage-store/load preservation lemmas.
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace Benchmarks.Dss.Pot

/-! ## Threaded value words (functions of `σ`, `I`, and the given `pow`) -/

/-- `now - rho` (the second `_rpow` argument), well-defined once `now ≥ rho`. -/
abbrev dripSubNowRho (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.sub (dripNowWord I) (dripRhoWord σ I)

/-- `tmp = _rmul(pow, chi) = (pow * chi) / ONE`. -/
abbrev dripTmpVal (σ : AccountMap) (I : ExecutionEnv) (pow : UInt256) : UInt256 :=
  UInt256.div (pow * dripChiWord σ I) potRay

/-- `chi_ = _sub(tmp, chi) = tmp - chi`. -/
abbrev dripChiDeltaVal (σ : AccountMap) (I : ExecutionEnv) (pow : UInt256) : UInt256 :=
  UInt256.sub (dripTmpVal σ I pow) (dripChiWord σ I)

/-- `rad = _mul(Pie, chi_) = Pie * chi_`. -/
abbrev dripRadVal (σ : AccountMap) (I : ExecutionEnv) (pow : UInt256) : UInt256 :=
  dripPieWord σ I * dripChiDeltaVal σ I pow

/-! ## Threaded locals frames -/

abbrev dripPowFrameLocals (pow : UInt256) : Store :=
  (∅ : Store).insert "pow" (.int (Int.ofNat pow.toNat))

abbrev dripTmpFrameLocals (σ : AccountMap) (I : ExecutionEnv) (pow : UInt256) : Store :=
  (dripPowFrameLocals pow).insert "tmp" (.int (Int.ofNat (dripTmpVal σ I pow).toNat))

abbrev dripChiDeltaFrameLocals (σ : AccountMap) (I : ExecutionEnv) (pow : UInt256) : Store :=
  (dripTmpFrameLocals σ I pow).insert "chi_" (.int (Int.ofNat (dripChiDeltaVal σ I pow).toNat))

abbrev dripRadFrameLocals (σ : AccountMap) (I : ExecutionEnv) (pow : UInt256) : Store :=
  (dripChiDeltaFrameLocals σ I pow).insert "rad" (.int (Int.ofNat (dripRadVal σ I pow).toNat))

abbrev dripSuckFrameLocals (σ : AccountMap) (I : ExecutionEnv) (pow : UInt256) : Store :=
  (dripRadFrameLocals σ I pow).insert "_suckRet" .unit

/-! ## Threaded EVM states (the two scalar stores mutate storage) -/

/-- After `chi := tmp` (slot 4). -/
def dripEvmChi (evm0 : EVM.State) (tmp : UInt256) : EVM.State :=
  evm0.setStorage (evm0.storage.store ⟨4⟩ tmp)

/-- After `chi := tmp` then `rho := now` (slot 7). -/
def dripEvmRho (evm0 : EVM.State) (tmp now : UInt256) : EVM.State :=
  (dripEvmChi evm0 tmp).setStorage
    ((dripEvmChi evm0 tmp).storage.store ⟨7⟩ now)

/-! ## Frame `get?` projections -/

theorem dripSuckFrameLocals_get_tmp (σ : AccountMap) (I : ExecutionEnv) (pow : UInt256) :
    (dripSuckFrameLocals σ I pow).get? "tmp" =
      some (.int (Int.ofNat (dripTmpVal σ I pow).toNat)) := by
  simp only [dripSuckFrameLocals, dripRadFrameLocals, dripChiDeltaFrameLocals, dripTmpFrameLocals,
    dripPowFrameLocals]
  rw [store_get_ne _ _ (by decide), store_get_ne _ _ (by decide), store_get_ne _ _ (by decide),
    store_get_self]

/-! ## Storage reads on the twice-stored state -/

theorem dripEvmRho_executionEnv {σ σ₀ A I} {g tmp now : UInt256} :
    (dripEvmRho (initState σ σ₀ (Sat256.ofUInt256 g) A I) tmp now).executionEnv = I := by
  simp only [dripEvmRho, dripEvmChi, setStorage_executionEnv, initState]

theorem dripEvmRho_σ₀ {σ σ₀ A I} {g tmp now : UInt256} :
    (dripEvmRho (initState σ σ₀ (Sat256.ofUInt256 g) A I) tmp now).σ₀ = σ₀ := by
  simp only [dripEvmRho, dripEvmChi, setStorage_σ₀, initState]

theorem dripEvmRho_substate {σ σ₀ A I} {g tmp now : UInt256} :
    (dripEvmRho (initState σ σ₀ (Sat256.ofUInt256 g) A I) tmp now).substate = A := by
  simp only [dripEvmRho, dripEvmChi, setStorage_substate, initState]

theorem dripEvmRho_accountMap {σ σ₀ A I} {g tmp now : UInt256} :
    (dripEvmRho (initState σ σ₀ (Sat256.ofUInt256 g) A I) tmp now).accountMap =
      sstoreAccountMap I.codeOwner (sstoreAccountMap I.codeOwner σ ⟨4⟩ tmp) ⟨7⟩ now := by
  simp only [dripEvmRho, setStorage_storage_store_accountMap, dripEvmChi,
    setStorage_executionEnv, initState]

/-- The `chi := tmp`/`rho := now` stores don't touch slots `≠ 4, 7`, so a later read there is still
`solcSlotWordAt slot σ I`. -/
theorem dripEvmRho_load {σ σ₀ A I} {g : UInt256} {tmp now : UInt256} (slot : UInt256)
    (h4 : slot ≠ (⟨4⟩ : UInt256)) (h7 : slot ≠ (⟨7⟩ : UInt256)) :
    (dripEvmRho (initState σ σ₀ (Sat256.ofUInt256 g) A I) tmp now).storage.load
        slot = solcSlotWordAt slot σ I := by
  rw [storage_load_eq_solcSlotWord, dripEvmRho_accountMap, dripEvmRho_executionEnv]
  show solcSlotWordAt slot _ I = _
  rw [solcSlotWordAt_sstore_ne _ _ _ _ _ h7, solcSlotWordAt_sstore_ne _ _ _ _ _ h4]

/-! ## Stele-side scalar storage reads (parameterized over the locals frame) -/

theorem evalExpr_potDsrOfLocals {evm : EVM.State} {locals : Store}
    (hbase : locals.get? "dsr" = none) :
    evalExpr? config { contract := contract, locals := locals } evm (.storage dsrRef) =
      .ok (.int (Int.ofNat (evm.storage.load ⟨3⟩).toNat)) :=
  evalExpr_storage_scalar_value (hbackend := rfl) (slot := dsrRef)
    (er := ({ base := "dsr", steps := [] } : EvaledStorageRef))
    (t := .int uint256Int) (loc := wordLoc ⟨3⟩)
    hbase
    (by simp [dsrRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
    (by simp [storageTypeAt?, contract, storageDecls, uint256St])
    (by rfl)
    (storageLocLoad_uint256 evm.storage ⟨3⟩)

theorem evalExpr_potChiOfLocals {evm : EVM.State} {locals : Store}
    (hbase : locals.get? "chi" = none) :
    evalExpr? config { contract := contract, locals := locals } evm (.storage chiRef) =
      .ok (.int (Int.ofNat (evm.storage.load ⟨4⟩).toNat)) :=
  evalExpr_storage_scalar_value (hbackend := rfl) (slot := chiRef)
    (er := ({ base := "chi", steps := [] } : EvaledStorageRef))
    (t := .int uint256Int) (loc := wordLoc ⟨4⟩)
    hbase
    (by simp [chiRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
    (by simp [storageTypeAt?, contract, storageDecls, uint256St])
    (by rfl)
    (storageLocLoad_uint256 evm.storage ⟨4⟩)

theorem evalExpr_potPieOfLocals {evm : EVM.State} {locals : Store}
    (hbase : locals.get? "Pie" = none) :
    evalExpr? config { contract := contract, locals := locals } evm (.storage PieRef) =
      .ok (.int (Int.ofNat (evm.storage.load ⟨2⟩).toNat)) :=
  evalExpr_storage_scalar_value (hbackend := rfl) (slot := PieRef)
    (er := ({ base := "Pie", steps := [] } : EvaledStorageRef))
    (t := .int uint256Int) (loc := wordLoc ⟨2⟩)
    hbase
    (by simp [PieRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
    (by simp [storageTypeAt?, contract, storageDecls, uint256St])
    (by rfl)
    (storageLocLoad_uint256 evm.storage ⟨2⟩)

/-! ## Stele-side address storage reads -/

theorem evalExpr_potVatOfLocals {evm : EVM.State} {locals : Store}
    (hbase : locals.get? "vat" = none) :
    evalExpr? config { contract := contract, locals := locals } evm (.storage vatRef) =
      .ok (.address (AccountAddress.ofNat
        (UInt256.land (evm.storage.load ⟨5⟩)
          solcAddrMask).toNat)) :=
  evalExpr_storage_scalar_value (hbackend := rfl) (slot := vatRef)
    (er := ({ base := "vat", steps := [] } : EvaledStorageRef))
    (t := .address) (loc := addrLoc ⟨5⟩)
    hbase
    (by simp [vatRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
    (by simp [storageTypeAt?, contract, storageDecls, addrSt])
    (by rfl)
    (storageLocLoad_address_offset0 evm.storage ⟨5⟩)

theorem evalExpr_potVowOfLocals {evm : EVM.State} {locals : Store}
    (hbase : locals.get? "vow" = none) :
    evalExpr? config { contract := contract, locals := locals } evm (.storage vowRef) =
      .ok (.address (AccountAddress.ofNat
        (UInt256.land (evm.storage.load ⟨6⟩)
          solcAddrMask).toNat)) :=
  evalExpr_storage_scalar_value (hbackend := rfl) (slot := vowRef)
    (er := ({ base := "vow", steps := [] } : EvaledStorageRef))
    (t := .address) (loc := addrLoc ⟨6⟩)
    hbase
    (by simp [vowRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
    (by simp [storageTypeAt?, contract, storageDecls, addrSt])
    (by rfl)
    (storageLocLoad_address_offset0 evm.storage ⟨6⟩)

/-! ## Stele-side scalar storage writes (`chi := tmp`, `rho := now`) -/

theorem evalStorageRef_drip_chi (evm : EVM.State) {locals : Store} :
    evalStorageRef config { contract := contract, locals := locals } evm chiRef =
      .ok ({ base := "chi", steps := [] } : EvaledStorageRef) := by
  simp [evalStorageRef, evalStorageRefSteps, chiRef, EvalResult.bind, pure, bind]

theorem evalStorageRef_drip_rho (evm : EVM.State) {locals : Store} :
    evalStorageRef config { contract := contract, locals := locals } evm rhoRef =
      .ok ({ base := "rho", steps := [] } : EvaledStorageRef) := by
  simp [evalStorageRef, evalStorageRefSteps, rhoRef, EvalResult.bind, pure, bind]

theorem dripAssignChi (evm : EVM.State) {locals : Store} (tmp : UInt256)
    (hbase : locals.get? "chi" = none) :
    assignStorageRef? config { contract := contract, locals := locals } evm
        .storage chiRef (.int (Int.ofNat tmp.toNat)) =
      .ok ({ contract := contract, locals := locals },
        evm.setStorage (evm.storage.store ⟨4⟩ tmp)) := by
  apply assignStorageRef_storage_scalar (hbackend := rfl) (ty := uint256St) (loc := wordLoc ⟨4⟩) (hleaf := by first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    hbase (evalStorageRef_drip_chi evm)
    (by simp [storageTypeAt?, contract, storageDecls, uint256St]) (by rfl)
  exact storageLocStore_plain (storageLocStore_uint256 evm.storage ⟨4⟩ tmp)

theorem dripAssignRho (evm : EVM.State) {locals : Store} (now : UInt256)
    (hbase : locals.get? "rho" = none) :
    assignStorageRef? config { contract := contract, locals := locals } evm
        .storage rhoRef (.int (Int.ofNat now.toNat)) =
      .ok ({ contract := contract, locals := locals },
        evm.setStorage (evm.storage.store ⟨7⟩ now)) := by
  apply assignStorageRef_storage_scalar (hbackend := rfl) (ty := uint256St) (loc := wordLoc ⟨7⟩) (hleaf := by first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    hbase (evalStorageRef_drip_rho evm)
    (by simp [storageTypeAt?, contract, storageDecls, uint256St]) (by rfl)
  exact storageLocStore_plain (storageLocStore_uint256 evm.storage ⟨7⟩ now)

end Benchmarks.Dss.Pot
