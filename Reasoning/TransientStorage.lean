import Reasoning.Storage
import Reasoning.SteleBody

/-!
# Transient storage reasoning

Scalar read and write helpers for the executing account's transient slot map. The pure
Solidity encoding and word lemmas are shared with persistent storage.
-/

open Ethereum Ethereum.EVM Stele ABI

namespace Reasoning.Theory

/-- The executing account's transient word in an account map. -/
abbrev codeOwnerTransientWord (ee : ExecutionEnv) (σ : AccountMap)
    (slot : UInt256) : UInt256 :=
  σ.get? ee.codeOwner |>.option ⟨0⟩ (fun acc => acc.tstorage.getD slot ⟨0⟩)

theorem codeOwnerTransientWord_initState {σ σ₀ A I} {g : Sat256}
    (slot : UInt256) :
    Stele.EVM.transientLoad (initState σ σ₀ g A I) I.codeOwner slot =
      codeOwnerTransientWord I σ slot := by
  simp [Stele.EVM.transientLoad, initState, State.lookupAccount,
    Account.lookupTransientStorage, codeOwnerTransientWord]

/-! ## The executing account's transient map -/

theorem setTransient_of_get? {evm : EVM.State} {acc : Account}
    (hacc : evm.accountMap.get? evm.executionEnv.codeOwner = some acc) (s : SlotMap) :
    evm.setTransient s =
      evm.setAccount evm.executionEnv.codeOwner { acc with tstorage := s } := by
  simp [EVM.State.setTransient, State.lookupAccount, -Std.ExtTreeMap.get?_eq_getElem?, hacc,
    Option.option]

theorem setTransient_of_get?_none {evm : EVM.State}
    (hmissing : evm.accountMap.get? evm.executionEnv.codeOwner = none) (s : SlotMap) :
    evm.setTransient s = evm := by
  simp [EVM.State.setTransient, State.lookupAccount, -Std.ExtTreeMap.get?_eq_getElem?,
    hmissing, Option.option]

theorem transient_of_get? {evm : EVM.State} {acc : Account}
    (hacc : evm.accountMap.get? evm.executionEnv.codeOwner = some acc) :
    evm.transient = acc.tstorage := by
  simp [EVM.State.transient, State.lookupAccount, -Std.ExtTreeMap.get?_eq_getElem?, hacc,
    Option.option]

@[simp] theorem setTransient_executionEnv (evm : EVM.State) (s : SlotMap) :
    (evm.setTransient s).executionEnv = evm.executionEnv := by
  unfold EVM.State.setTransient
  cases evm.lookupAccount evm.executionEnv.codeOwner <;> simp [Option.option, State.setAccount]

@[simp] theorem setTransient_substate (evm : EVM.State) (s : SlotMap) :
    (evm.setTransient s).substate = evm.substate := by
  unfold EVM.State.setTransient
  cases evm.lookupAccount evm.executionEnv.codeOwner <;> simp [Option.option, State.setAccount]

@[simp] theorem setTransient_σ₀ (evm : EVM.State) (s : SlotMap) :
    (evm.setTransient s).σ₀ = evm.σ₀ := by
  unfold EVM.State.setTransient
  cases evm.lookupAccount evm.executionEnv.codeOwner <;> simp [Option.option, State.setAccount]

@[simp] theorem setTransient_setTransient (evm : EVM.State) (s₁ s₂ : SlotMap) :
    (evm.setTransient s₁).setTransient s₂ =
      evm.setTransient s₂ := by
  cases hacc : evm.accountMap.get? evm.executionEnv.codeOwner with
  | none => rw [setTransient_of_get?_none hacc, setTransient_of_get?_none hacc]
  | some acc =>
      have hacc' : (evm.setTransient s₁).accountMap.get?
          (evm.setTransient s₁).executionEnv.codeOwner =
            some { acc with tstorage := s₁ } := by
        rw [setTransient_of_get? hacc]
        simp [State.setAccount]
      rw [setTransient_of_get? hacc', setTransient_of_get? hacc,
        setTransient_of_get? hacc]
      simp [State.setAccount, extTreeMap_insert_insert_self]

@[simp] theorem setTransient_transient (evm : EVM.State) :
    evm.setTransient evm.transient = evm := by
  cases hacc : evm.accountMap.get? evm.executionEnv.codeOwner with
  | none => exact setTransient_of_get?_none hacc _
  | some acc =>
      rw [setTransient_of_get? hacc, transient_of_get? hacc]
      have hmap : evm.accountMap.insert evm.executionEnv.codeOwner
          { acc with tstorage := acc.tstorage } = evm.accountMap := by
        apply Std.ExtTreeMap.ext_getElem?
        intro k
        by_cases hk : evm.executionEnv.codeOwner = k
        · subst hk
          simp only [Std.ExtTreeMap.getElem?_insert_self]
          rw [← Std.ExtTreeMap.get?_eq_getElem?, hacc]
        · have hcmp : compare evm.executionEnv.codeOwner k ≠ .eq := by
            intro h; exact hk (Std.LawfulEqCmp.eq_of_compare h)
          simp [Std.ExtTreeMap.getElem?_insert, hcmp]
      simp only [State.setAccount, hmap]

/-! ## Transient words in the account map -/


theorem transientStore_executionEnv (evm : EVM.State) (addr : AccountAddress)
    (slot val : UInt256) :
    (Stele.EVM.transientStore evm addr slot val).executionEnv = evm.executionEnv := by
  simp only [Stele.EVM.transientStore, State.lookupAccount]
  cases evm.accountMap.get? addr <;> simp [Option.option, State.setAccount, Account.updateTransientStorage]

theorem transientStore_accountMap (evm : EVM.State) (addr : AccountAddress)
    (slot val : UInt256) :
    (Stele.EVM.transientStore evm addr slot val).accountMap =
      tstoreAccountMap addr evm.accountMap slot val := by
  unfold Stele.EVM.transientStore tstoreAccountMap State.lookupAccount
  cases h : evm.accountMap.get? addr with
  | none => simp [Option.option]
  | some acc => simp [Option.option, State.setAccount, Account.updateTransientStorage]


theorem transientStore_σ₀ (evm : EVM.State) (addr : AccountAddress) (slot val : UInt256) :
    (Stele.EVM.transientStore evm addr slot val).σ₀ = evm.σ₀ := by
  simp only [Stele.EVM.transientStore, State.lookupAccount]
  cases evm.accountMap.get? addr <;> simp [Option.option, State.setAccount]

namespace EVMStateEquiv

theorem transientLoad {evm₁ evm₂ : EVM.State} (h : EVMStateEquiv evm₁ evm₂)
    {addr₁ addr₂ : AccountAddress} (haddr : addr₁ = addr₂) (slot : UInt256) :
    Stele.EVM.transientLoad evm₁ addr₁ slot = Stele.EVM.transientLoad evm₂ addr₂ slot := by
  subst addr₂
  simp [Stele.EVM.transientLoad, State.lookupAccount,
    Account.lookupTransientStorage, h.accountMap]

theorem transientStore {evm₁ evm₂ : EVM.State} (h : EVMStateEquiv evm₁ evm₂)
    {addr₁ addr₂ : AccountAddress} (haddr : addr₁ = addr₂) (slot : UInt256)
    {val₁ val₂ : UInt256} (hval : val₁ = val₂) :
    EVMStateEquiv (Stele.EVM.transientStore evm₁ addr₁ slot val₁)
      (Stele.EVM.transientStore evm₂ addr₂ slot val₂) := by
  subst addr₂
  subst val₂
  refine ⟨?_, ?_⟩
  · rw [transientStore_executionEnv, transientStore_executionEnv]
    exact h.executionEnv
  · simpa [transientStore_accountMap] using
      congrArg (fun accounts => tstoreAccountMap addr₁ accounts slot val₁) h.accountMap

end EVMStateEquiv


/-! ## Scalar `.transient` reads and writes

The transient backend is a Solidity backend (`solidityTransientStorage!` expands to
`solidityStorageBackend`), applied to `EVM.State.transient`. -/

/-- Resolve a transient reference from the transient declarations. -/
theorem resolveTransientStorageRef?_ok {cfg : Config} {stele : Frame} {evm : EVM.State}
    {slot : StorageRef} {er : EvaledStorageRef} {ty : StorageType}
    (her : evalTransientStorageRef cfg stele evm slot = .ok er)
    (hty : storageTypeAt? stele.contract.transient er = some ty) :
    resolveTransientStorageRef? cfg stele evm slot = .ok (er, ty) := by
  simp [resolveTransientStorageRef?, her, hty, EvalResult.ofOption,
    EvalResult.bind, bind, pure]

/-- A scalar transient read collapses to a single `storageLocLoad` on the transient map. -/
theorem evalExpr_transient_scalar {cfg : Config} {layout : StorageLayout}
    {stele : Frame} {evm : EVM.State} {slot : StorageRef}
    {er : EvaledStorageRef} {t : ABI.ElemType} {loc : StorageLoc}
    (her : evalTransientStorageRef cfg stele evm slot = .ok er)
    (hty : storageTypeAt? stele.contract.transient er = some (.elem t))
    (hbackend : cfg.transientBackend = solidityStorageBackend layout)
    (hloc : layout er = some (.leaf loc)) :
    evalExpr? cfg stele evm (.transient slot) =
      .ok (storageLocLoad evm.transient loc) := by
  rw [evalExpr?]
  simp only [resolveTransientStorageRef?_ok her hty, bind, EvalResult.bind, hbackend,
    solidityStorageBackend_read_elem layout er t _ loc hloc]

/-- A scalar transient read with an already-normalized value. -/
theorem evalExpr_transient_scalar_value {cfg : Config} {layout : StorageLayout}
    {stele : Frame} {evm : EVM.State} {slot : StorageRef}
    {er : EvaledStorageRef} {t : ABI.ElemType} {loc : StorageLoc} {value : Value}
    (her : evalTransientStorageRef cfg stele evm slot = .ok er)
    (hty : storageTypeAt? stele.contract.transient er = some (.elem t))
    (hbackend : cfg.transientBackend = solidityStorageBackend layout)
    (hloc : layout er = some (.leaf loc))
    (hload : storageLocLoad evm.transient loc = value) :
    evalExpr? cfg stele evm (.transient slot) = .ok value := by
  rw [evalExpr_transient_scalar her hty hbackend hloc]
  exact congrArg EvalResult.ok hload

/-- A scalar transient assignment collapses to a single `storageLocStore` on the transient map,
    whose result becomes the executing account's transient map. -/
theorem assignStorageRef_transient_scalar_value {cfg : Config} {layout : StorageLayout}
    {stele : Frame} {evm evm' : EVM.State} {slot : StorageRef}
    {er : EvaledStorageRef} {ty : StorageType} {loc : StorageLoc} {value : Value}
    (her : evalTransientStorageRef cfg stele evm slot = .ok er)
    (hty : storageTypeAt? stele.contract.transient er = some ty)
    (hbackend : cfg.transientBackend = solidityStorageBackend layout)
    (hloc : layout er = some (.leaf loc))
    (hleaf : (∃ t, ty = .elem t) ∨ (∃ name, ty = .contract name))
    (hstore : (storageLocStore evm.transient loc value).map
      evm.setTransient = some evm') :
    assignStorageRef? cfg stele evm .transient slot value = .ok (stele, evm') := by
  cases hs : storageLocStore evm.transient loc value with
  | none => rw [hs] at hstore; cases hstore
  | some s' =>
      rw [hs] at hstore
      cases hstore
      rcases hleaf with ⟨t, rfl⟩ | ⟨name, rfl⟩
      · simp [assignStorageRef?, resolveTransientStorageRef?_ok her hty, hbackend,
          solidityStorageBackend, solidityWriteStorage?, solidityLeafLoc?_of_leaf hloc, hs,
          EvalResult.ofOption, EvalResult.bind, bind, pure]
      · simp [assignStorageRef?, resolveTransientStorageRef?_ok her hty, hbackend,
          solidityStorageBackend, solidityWriteStorage?, solidityLeafLoc?_of_leaf hloc, hs,
          EvalResult.ofOption, EvalResult.bind, bind, pure]

theorem assignStorageRef_transient_scalar {cfg : Config} {layout : StorageLayout}
    {stele : Frame} {evm evm' : EVM.State} {slot : StorageRef}
    {er : EvaledStorageRef} {ty : StorageType} {loc : StorageLoc} {n : Int}
    (her : evalTransientStorageRef cfg stele evm slot = .ok er)
    (hty : storageTypeAt? stele.contract.transient er = some ty)
    (hbackend : cfg.transientBackend = solidityStorageBackend layout)
    (hloc : layout er = some (.leaf loc))
    (hleaf : (∃ t, ty = .elem t) ∨ (∃ name, ty = .contract name))
    (hstore : (storageLocStore evm.transient loc (.int n)).map
      evm.setTransient = some evm') :
    assignStorageRef? cfg stele evm .transient slot (.int n) = .ok (stele, evm') :=
  assignStorageRef_transient_scalar_value her hty hbackend hloc hleaf hstore

end Reasoning.Theory
