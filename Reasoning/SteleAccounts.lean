import Reasoning.ExternalCall
import Reasoning.SteleEffects

/-!
# A Stele execution keeps every account

Nothing that `Effects` covers removes an account: a storage assignment rewrites the storage of an
account that exists, a message call keeps every account (`callViaEVM_account_exists`), and an
`emit` only appends a log.  So a statement or block that runs to its end keeps every account
(`ExecStmt.keepsAccounts`, `ExecBlock.keepsAccounts`).

A proof needs this when the bytecode emits a value that it holds on the stack and the
specification reads the same value back from storage.  A write to an absent account is lost, so
the two values agree only if the executing account still exists after the calls made before.

The result is for the Solidity storage backend.  `stele_effects` proves the condition on the body
for a concrete contract.
-/

namespace Reasoning.Theory

open Stele Ethereum Ethereum.EVM

variable {fork : Ethereum.Fork}

/-- Every account of `evm` is an account of `evm'`. -/
def KeepsAccounts (evm evm' : EVM.State) : Prop :=
  ∀ a, (∃ acc, evm.accountMap.get? a = some acc) → ∃ acc, evm'.accountMap.get? a = some acc

/-! ## Storage writes -/

theorem KeepsAccounts.refl (evm : EVM.State) : KeepsAccounts evm evm := fun _ h => h

theorem KeepsAccounts.trans {x y z : EVM.State} (h : KeepsAccounts x y) (h' : KeepsAccounts y z) :
    KeepsAccounts x z := fun a ha => h' a (h a ha)

theorem keepsAccounts_storageStore (evm : EVM.State) (a : AccountAddress) (slot word : UInt256) :
    KeepsAccounts evm (Stele.EVM.storageStore evm a slot word) :=
  fun _ ha => storageStore_account_exists a slot word ha

/-- What ran before a successful `bind`. -/
theorem EvalResult.bind_eq_ok {α β : Type} {x : EvalResult α} {f : α → EvalResult β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | ok a => exact ⟨a, rfl, h⟩
  | revert => cases h
  | error e => cases h

theorem EvalResult.ofOption_eq_ok {α : Type} {e : EvalError} {x : Option α} {a : α}
    (h : EvalResult.ofOption e x = .ok a) : x = some a := by
  cases x with
  | none => cases h
  | some b => cases h; rfl

theorem keepsAccounts_storageLocStore {evm evm' : EVM.State} {loc : StorageLoc} {value : Value}
    (h : storageLocStore evm loc value = some evm') : KeepsAccounts evm evm' := by
  obtain ⟨w, rfl⟩ := storageLocStore_some h
  exact keepsAccounts_storageStore _ _ _ _

theorem keepsAccounts_clearSolidityBytesDataWordsFrom (evm : EVM.State) (baseSlot : UInt256)
    (idx n : ℕ) : KeepsAccounts evm (clearSolidityBytesDataWordsFrom evm baseSlot idx n) := by
  induction n generalizing evm idx with
  | zero => exact .refl _
  | succ n ih => exact (keepsAccounts_storageStore _ _ _ _).trans (ih _ _)

theorem keepsAccounts_writeSolidityBytesDataWordsFrom (evm : EVM.State) (baseSlot : UInt256)
    (bytes : ByteArray) (idx n : ℕ) :
    KeepsAccounts evm (writeSolidityBytesDataWordsFrom evm baseSlot bytes idx n) := by
  induction n generalizing evm idx with
  | zero => exact .refl _
  | succ n ih => exact (keepsAccounts_storageStore _ _ _ _).trans (ih _ _)

theorem keepsAccounts_prepareBytesWrite {layout : StorageLayout} {er : EvaledStorageRef}
    {newLen : ℕ} {evm evm' : EVM.State}
    (h : solidityStateResultToEval (solidityPrepareBytesWrite? layout er newLen evm) = .ok evm') :
    KeepsAccounts evm evm' := by
  unfold solidityPrepareBytesWrite? at h
  split at h
  · simp only [solidityStateResultToEval, EvalResult.ok.injEq] at h
    subst h
    split_ifs <;>
      first
        | exact keepsAccounts_storageStore _ _ _ _
        | exact (keepsAccounts_storageStore _ _ _ _).trans
            (keepsAccounts_clearSolidityBytesDataWordsFrom _ _ _ _)
        | exact ((keepsAccounts_storageStore _ _ _ _).trans
            (keepsAccounts_clearSolidityBytesDataWordsFrom _ _ _ _)).trans
            (keepsAccounts_clearSolidityBytesDataWordsFrom _ _ _ _)
  · cases h
  · cases h

theorem keepsAccounts_writeBytesValue {layout : StorageLayout} {er : EvaledStorageRef}
    {bytes : ByteArray} {evm evm' : EVM.State}
    (h : solidityStateResultToEval (solidityWriteBytesValue? layout er bytes evm) = .ok evm') :
    KeepsAccounts evm evm' := by
  unfold solidityWriteBytesValue? at h
  split at h
  · split at h <;> simp only [solidityStateResultToEval, EvalResult.ok.injEq] at h <;> subst h <;>
      refine KeepsAccounts.trans ?_ (keepsAccounts_storageStore _ _ _ _)
    · split_ifs
      · exact .refl _
      · exact keepsAccounts_clearSolidityBytesDataWordsFrom _ _ _ _
    · refine KeepsAccounts.trans ?_ (keepsAccounts_writeSolidityBytesDataWordsFrom _ _ _ _ _)
      split_ifs
      · exact .refl _
      · exact keepsAccounts_clearSolidityBytesDataWordsFrom _ _ _ _
  · cases h
  · cases h

mutual

theorem keepsAccounts_clearStorage {layout : StorageLayout} {evm evm' : EVM.State}
    {er : EvaledStorageRef} {ty : StorageType}
    (h : solidityClearStorage? layout evm er ty = .ok evm') : KeepsAccounts evm evm' := by
  match ty with
  | .elem _ | .contract _ =>
    rw [solidityClearStorage?] at h
    obtain ⟨_, -, h⟩ := EvalResult.bind_eq_ok h
    exact keepsAccounts_storageLocStore (EvalResult.ofOption_eq_ok h)
  | .mapping _ _ => rw [solidityClearStorage?] at h; cases h; exact .refl _
  | .struct _ fields => rw [solidityClearStorage?] at h; exact keepsAccounts_clearFields h
  | .tuple types => rw [solidityClearStorage?] at h; exact keepsAccounts_clearTuple h
  | .array elem count => rw [solidityClearStorage?] at h; exact keepsAccounts_clearArray h
  | .dynamicArray elem =>
    rw [solidityClearStorage?] at h
    obtain ⟨_, -, h⟩ := EvalResult.bind_eq_ok h
    obtain ⟨_, h₁, h⟩ := EvalResult.bind_eq_ok h
    obtain ⟨_, -, h⟩ := EvalResult.bind_eq_ok h
    exact (keepsAccounts_clearArray h₁).trans
      (keepsAccounts_storageLocStore (EvalResult.ofOption_eq_ok h))
  | .bytes | .string =>
    rw [solidityClearStorage?] at h; exact keepsAccounts_prepareBytesWrite h
termination_by (sizeOf ty, 0)

theorem keepsAccounts_clearFields {layout : StorageLayout} {evm evm' : EVM.State}
    {er : EvaledStorageRef} {fields : List (Ident × StorageType)}
    (h : solidityClearFields? layout evm er fields = .ok evm') : KeepsAccounts evm evm' := by
  match fields with
  | [] => rw [solidityClearFields?] at h; cases h; exact .refl _
  | (name, ty) :: rest =>
    rw [solidityClearFields?] at h
    obtain ⟨_, h₁, h⟩ := EvalResult.bind_eq_ok h
    exact (keepsAccounts_clearStorage h₁).trans (keepsAccounts_clearFields h)
termination_by (sizeOf fields, 0)

theorem keepsAccounts_clearTuple {layout : StorageLayout} {evm evm' : EVM.State}
    {er : EvaledStorageRef} {index : ℕ} {types : List StorageType}
    (h : solidityClearTuple? layout evm er index types = .ok evm') : KeepsAccounts evm evm' := by
  match types with
  | [] => rw [solidityClearTuple?] at h; cases h; exact .refl _
  | ty :: rest =>
    rw [solidityClearTuple?] at h
    obtain ⟨_, h₁, h⟩ := EvalResult.bind_eq_ok h
    exact (keepsAccounts_clearStorage h₁).trans (keepsAccounts_clearTuple h)
termination_by (sizeOf types, 0)

theorem keepsAccounts_clearArray {layout : StorageLayout} {evm evm' : EVM.State}
    {er : EvaledStorageRef} {elem : StorageType} {count : ℕ}
    (h : solidityClearArray? layout evm er elem count = .ok evm') : KeepsAccounts evm evm' := by
  match count with
  | 0 => rw [solidityClearArray?] at h; cases h; exact .refl _
  | count + 1 =>
    rw [solidityClearArray?] at h
    obtain ⟨_, h₁, h⟩ := EvalResult.bind_eq_ok h
    exact (keepsAccounts_clearStorage h₁).trans (keepsAccounts_clearArray h)
termination_by (sizeOf elem, count)

end

mutual

theorem keepsAccounts_writeStorage {layout : StorageLayout} {evm evm' : EVM.State}
    {er : EvaledStorageRef} {ty : StorageType} {value : Value}
    (h : solidityWriteStorage? layout evm er ty value = .ok evm') : KeepsAccounts evm evm' := by
  unfold solidityWriteStorage? at h
  split at h
  · obtain ⟨_, -, h⟩ := EvalResult.bind_eq_ok h
    exact keepsAccounts_storageLocStore (EvalResult.ofOption_eq_ok h)
  · obtain ⟨_, -, h⟩ := EvalResult.bind_eq_ok h
    exact keepsAccounts_storageLocStore (EvalResult.ofOption_eq_ok h)
  · split_ifs at h
    exact keepsAccounts_writeFields h
  · exact keepsAccounts_writeTuple h
  · split_ifs at h
    exact keepsAccounts_writeArray h
  · obtain ⟨_, h₁, h⟩ := EvalResult.bind_eq_ok h
    obtain ⟨_, h₂, h⟩ := EvalResult.bind_eq_ok h
    obtain ⟨_, -, h⟩ := EvalResult.bind_eq_ok h
    exact ((keepsAccounts_clearStorage h₁).trans (keepsAccounts_writeArray h₂)).trans
      (keepsAccounts_storageLocStore (EvalResult.ofOption_eq_ok h))
  · exact keepsAccounts_writeBytesValue h
  · exact keepsAccounts_writeBytesValue h
  · cases h
termination_by (sizeOf ty, 0)

theorem keepsAccounts_writeFields {layout : StorageLayout} {evm evm' : EVM.State}
    {er : EvaledStorageRef} {types : List (Ident × StorageType)} {values : List (Ident × Value)}
    (h : solidityWriteFields? layout evm er types values = .ok evm') : KeepsAccounts evm evm' := by
  match types, values with
  | [], [] => rw [solidityWriteFields?] at h; cases h; exact .refl _
  | (name, ty) :: rest, (actual, value) :: values =>
    rw [solidityWriteFields?] at h
    split_ifs at h
    obtain ⟨_, h₁, h⟩ := EvalResult.bind_eq_ok h
    exact (keepsAccounts_writeStorage h₁).trans (keepsAccounts_writeFields h)
  | [], _ :: _ => simp [solidityWriteFields?] at h
  | _ :: _, [] => simp [solidityWriteFields?] at h
termination_by (sizeOf types, 0)

theorem keepsAccounts_writeTuple {layout : StorageLayout} {evm evm' : EVM.State}
    {er : EvaledStorageRef} {index : ℕ} {types : List StorageType} {values : List Value}
    (h : solidityWriteTuple? layout evm er index types values = .ok evm') :
    KeepsAccounts evm evm' := by
  match types, values with
  | [], [] => rw [solidityWriteTuple?] at h; cases h; exact .refl _
  | ty :: rest, value :: values =>
    rw [solidityWriteTuple?] at h
    obtain ⟨_, h₁, h⟩ := EvalResult.bind_eq_ok h
    exact (keepsAccounts_writeStorage h₁).trans (keepsAccounts_writeTuple h)
  | [], _ :: _ => simp [solidityWriteTuple?] at h
  | _ :: _, [] => simp [solidityWriteTuple?] at h
termination_by (sizeOf types, 0)

theorem keepsAccounts_writeArray {layout : StorageLayout} {evm evm' : EVM.State}
    {er : EvaledStorageRef} {elem : StorageType} {index : ℕ} {values : List Value}
    (h : solidityWriteArray? layout evm er elem index values = .ok evm') :
    KeepsAccounts evm evm' := by
  match values with
  | [] => rw [solidityWriteArray?] at h; cases h; exact .refl _
  | value :: rest =>
    rw [solidityWriteArray?] at h
    obtain ⟨_, h₁, h⟩ := EvalResult.bind_eq_ok h
    exact (keepsAccounts_writeStorage h₁).trans (keepsAccounts_writeArray h)
termination_by (sizeOf elem, sizeOf values)

end

/-- An assignment to a storage reference keeps every account. -/
theorem keepsAccounts_assignStorageRef {cfg : Config} {layout : StorageLayout}
    (hbackend : cfg.storageBackend = solidityStorageBackend layout)
    {stele stele' : Frame} {evm evm' : EVM.State} {slot : StorageRef} {value : Value}
    (h : assignStorageRef? cfg stele evm .storage slot value = .ok (stele', evm')) :
    KeepsAccounts evm evm' := by
  unfold assignStorageRef? at h
  obtain ⟨⟨er, ty⟩, -, h⟩ := EvalResult.bind_eq_ok h
  obtain ⟨evm'', hwrite, h⟩ := EvalResult.bind_eq_ok h
  cases h
  rw [hbackend] at hwrite
  exact keepsAccounts_writeStorage hwrite

/-! ## Executions -/

theorem keepsAccounts_rules {cfg : Config} {layout : StorageLayout}
    (hbackend : cfg.storageBackend = solidityStorageBackend layout) (contract : ContractDecl) :
    EffectRules fork cfg contract [] (fun _ => True) (fun _ => True) KeepsAccounts where
  refl := .refl
  trans := .trans
  assign _ _ _ h := keepsAccounts_assignStorageRef hbackend h
  typedCall h _ := typedCallViaEVM_account_exists h
  rawCall _ _ _ h _ := callViaEVM_account_exists h
  emit _ h := h

theorem Effects.internalCall_of_lookup {contract : ContractDecl} {W : StorageRef → Prop}
    {D : Expr → Prop} {name retVar : Ident} {args : List Expr} {callee : CallableDecl}
    (hlookup : lookupCallable? contract name = some callee)
    (hbody : EffectsBlock contract [] W D callee.body) :
    Effects contract [] W D (.internalCall name args retVar) := by
  refine .internalCall List.not_mem_nil (fun _ _ _ _ => List.not_mem_nil) fun c hc => ?_
  rw [hlookup] at hc
  cases hc
  exact hbody

/-- Proves `Effects` and `EffectsBlock` for a concrete body, when they ask nothing of local
names, references and calldata.  The body of an internal call is checked in turn. -/
macro "stele_effects" : tactic =>
  `(tactic| repeat' first
    | exact List.not_mem_nil
    | exact True.intro
    | refine Effects.internalCall_of_lookup rfl ?_
    | constructor)

/-- A statement that runs to its end keeps every account. -/
theorem ExecStmt.keepsAccounts {cfg : Config} {layout : StorageLayout}
    {stele stele' : Frame} {evm evm' : EVM.State} {stmt : Stmt}
    (h : ExecStmt fork cfg stele evm stmt (.ok stele' evm'))
    (hbackend : cfg.storageBackend = solidityStorageBackend layout)
    (hstmt : Effects stele.contract [] (fun _ => True) (fun _ => True) stmt) :
    KeepsAccounts evm evm' :=
  (ExecStmt.effects (keepsAccounts_rules hbackend _) h rfl (fun _ hb => nomatch hb) hstmt).2.2

/-- A block that runs to its end keeps every account. -/
theorem ExecBlock.keepsAccounts {cfg : Config} {layout : StorageLayout}
    {stele stele' : Frame} {evm evm' : EVM.State} {body : List Stmt}
    (h : ExecBlock fork cfg stele evm body (.ok stele' evm'))
    (hbackend : cfg.storageBackend = solidityStorageBackend layout)
    (hbody : EffectsBlock stele.contract [] (fun _ => True) (fun _ => True) body) :
    KeepsAccounts evm evm' :=
  (ExecBlock.effects (keepsAccounts_rules hbackend _) h rfl (fun _ hb => nomatch hb) hbody).2.2

end Reasoning.Theory
