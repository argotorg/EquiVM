import EVM.Supply

/-!
# Message calls do not remove accounts

`Theta_account_exists`: an account that exists before a message call exists after it.

The proof is by induction on the call depth, together with the same statement for contract
creation.  A run of code changes the account map through `Act` steps (`EVM.Frame`): each writes
accounts, or is a nested call or creation one level deeper.
-/

namespace CallDepth

open Ethereum Ethereum.EVM Ethereum.EVM.DepthLocality

attribute [-simp] Std.ExtTreeMap.get?_eq_getElem?

variable {fork : Fork} {a : AccountAddress}

/-- Writing an account keeps every account. -/
theorem account_exists_insert {σ : AccountMap} (k : AccountAddress) (new : Account)
    (h : ∃ acc, σ.get? a = some acc) : ∃ acc, (σ.insert k new).get? a = some acc := by
  by_cases hk : a = k
  · subst hk
    exact ⟨new, get?_insert_self σ a new⟩
  · obtain ⟨acc, hacc⟩ := h
    refine ⟨acc, ?_⟩
    rw [Std.ExtTreeMap.get?_eq_getElem?] at hacc ⊢
    simpa [Std.ExtTreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq, Ne.symm hk] using hacc

theorem account_exists_sendEth {σ : AccountMap} (r s : AccountAddress) (v : UInt256)
    (h : ∃ acc, σ.get? a = some acc) : ∃ acc, (sendEth r s v true σ).get? a = some acc := by
  have hcredit : ∃ acc, (creditMap r v σ).get? a = some acc := by
    unfold creditMap
    split
    · split
      · exact account_exists_insert _ _ h
      · exact h
    · exact account_exists_insert _ _ h
  rw [sendEth_eq]
  unfold debitMap
  split
  · exact hcredit
  · exact account_exists_insert _ _ hcredit

theorem account_exists_sendEthCreate {σ : AccountMap} (r s : AccountAddress) (v : UInt256)
    (h : ∃ acc, σ.get? a = some acc) : ∃ acc, (sendEthCreate r s v true σ).get? a = some acc := by
  cases hs : σ.get? s with
  | none => rwa [sendEthCreate_true_get?_none r s v σ hs]
  | some ac =>
    rw [sendEthCreate_true_get?_some r s v σ ac hs]
    exact account_exists_insert _ _ (account_exists_insert _ _ h)

/-- Message calls at depth `k` or deeper keep the account `a`. -/
def KeepsΘ (a : AccountAddress) (k : ℕ) : Prop :=
  ∀ (fork : Fork) (σ σ₀ : AccountMap) (A : Substate) (s o r : AccountAddress) (c : ToExecute)
    (g p v v' : UInt256) (d : ByteArray) (e : Fin 1025) (H : BlockHeader)
    (blobVersionedHashes : List ByteArray) (blocks : ProcessedBlocks) (w : Bool)
    (σ' : AccountMap) (g' : UInt256) (A' : Substate) (z : Bool) (out : ByteArray),
    k ≤ e.val → (∃ acc, σ.get? a = some acc) →
    Θ fork σ σ₀ A s o r c g p v v' d e H blobVersionedHashes blocks w = (σ', g', A', z, out) →
    ∃ acc, σ'.get? a = some acc

/-- Contract creations at depth `k` or deeper keep the account `a`. -/
def KeepsΛ (a : AccountAddress) (k : ℕ) : Prop :=
  ∀ (fork : Fork) (σ σ₀ : AccountMap) (A : Substate) (s o : AccountAddress)
    (g p v : UInt256) (i : ByteArray) (e : Fin 1025) (ζ : Option ByteArray) (H : BlockHeader)
    (blobVersionedHashes : List ByteArray) (blocks : ProcessedBlocks) (w : Bool)
    (new : AccountAddress) (σ' : AccountMap) (g' : UInt256) (A' : Substate) (z : Bool)
    (out : ByteArray),
    k ≤ e.val → (∃ acc, σ.get? a = some acc) →
    Lambda fork σ σ₀ A s o g p v i e ζ H blobVersionedHashes blocks w =
      (new, σ', g', A', z, out) →
    ∃ acc, σ'.get? a = some acc

/-- A run of code at depth `e` keeps the account `a`, if the calls and creations one level deeper
do. -/
theorem account_exists_of_acts {c : AccountAddress} {e : ℕ} {H : BlockHeader} {σ σ' : AccountMap}
    (hΘ : KeepsΘ a (e + 1)) (hΛ : KeepsΛ a (e + 1)) (h : Acts fork c e H σ σ')
    (ha : ∃ acc, σ.get? a = some acc) : ∃ acc, σ'.get? a = some acc := by
  induction h with
  | refl => exact ha
  | tail _ hstep ih =>
    cases hstep with
    | store _ => exact account_exists_insert _ _ ih
    | transfer _ => exact account_exists_sendEth _ _ _ ih
    | fresh _ _ _ _ => exact account_exists_insert _ _ (account_exists_insert _ _ ih)
    | call he _ _ _ hcall =>
      exact hΘ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (le_of_eq he.symm) ih hcall
    | create he _ _ hcreate =>
      exact hΛ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (le_of_eq he.symm)
        (account_exists_insert _ _ ih) hcreate

theorem keeps_all (a : AccountAddress) : ∀ k, KeepsΘ a (1025 - k) ∧ KeepsΛ a (1025 - k) := by
  intro k
  induction k with
  | zero =>
    constructor
    · intro fork σ σ₀ A s o r c g p v v' d e H bvh blocks w σ' g' A' z out he
      have := e.isLt
      omega
    · intro fork σ σ₀ A s o g p v i e ζ H bvh blocks w new σ' g' A' z out he
      have := e.isLt
      omega
  | succ k ih =>
    have hΘ : ∀ e : Fin 1025, 1025 - (k + 1) ≤ e.val → KeepsΘ a (e.val + 1) :=
      fun e he fork σ σ₀ A s o r c g p v v' d e' H bvh blocks w σ' g' A' z out he' =>
        ih.1 fork σ σ₀ A s o r c g p v v' d e' H bvh blocks w σ' g' A' z out (by omega)
    have hΛ : ∀ e : Fin 1025, 1025 - (k + 1) ≤ e.val → KeepsΛ a (e.val + 1) :=
      fun e he fork σ σ₀ A s o g p v i e' ζ H bvh blocks w new σ' g' A' z out he' =>
        ih.2 fork σ σ₀ A s o g p v i e' ζ H bvh blocks w new σ' g' A' z out (by omega)
    constructor
    · intro fork σ σ₀ A s o r c g p v v' d e H bvh blocks w σ' g' A' z out he ha h
      rcases Theta_result h with rfl | rfl | ⟨code, g'', A'', out', hXi⟩
      · exact ha
      · exact account_exists_sendEth _ _ _ ha
      · exact account_exists_of_acts (hΘ e he) (hΛ e he) (acts_of_Xi hXi)
          (account_exists_sendEth _ _ _ ha)
    · intro fork σ σ₀ A s o g p v i e ζ H bvh blocks w new σ' g' A' z out he ha h
      rcases Lambda_result h with rfl | ⟨code, AStar, σ'', g'', A'', ret, hXi, -, rfl⟩
      · exact ha
      · exact account_exists_insert _ _ (account_exists_of_acts (hΘ e he) (hΛ e he) (acts_of_Xi hXi)
          (account_exists_sendEthCreate _ _ _ ha))

/-- **A message call keeps every account.** -/
theorem Theta_account_exists {σ σ₀ σ' : AccountMap} {A A' : Substate} {s o r : AccountAddress}
    {c : ToExecute} {g g' p v v' : UInt256} {d out : ByteArray} {e : Fin 1025}
    {H : BlockHeader} {blobVersionedHashes : List ByteArray} {blocks : ProcessedBlocks}
    {w z : Bool}
    (h : Θ fork σ σ₀ A s o r c g p v v' d e H blobVersionedHashes blocks w =
      (σ', g', A', z, out))
    (ha : ∃ acc, σ.get? a = some acc) : ∃ acc, σ'.get? a = some acc :=
  (keeps_all a 1025).1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _) ha h

end CallDepth
