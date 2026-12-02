import Proofs.CallDepth.Invariant
import Reasoning.EVMWord
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Balances

`balOf σ x` is the balance of the account `x` in wei, and `totalEth σ` the sum of all balances.
This file says how a value transfer (`sendEth`, the first step of a message call) changes them:

* `balOf_sendEth`: the recipient gains the value and the sender loses it;
* `totalEth_sendEth`: the total does not change.

Balances are 256-bit words, and the transfer adds and subtracts modulo `2^256`.  Both statements
therefore need that the sender holds the value and that the recipient's balance does not wrap.
The second follows when the total is below `2^256` (`balOf_add_lt_of_total`).

The second half of the file is the induction on the call depth for invariants that read the
balance of the account as well as its storage (`HoldsB`, `CallsKeep`, `calls_keep`).  It uses
two facts about the EVM, stated here as `EthConserved` and `BalanceLocality` and proved in
`Proofs.CallDepth.Supply` and `Proofs.CallDepth.BalanceLocality`.
-/

namespace CallDepth

open Ethereum Ethereum.EVM Stele Reasoning.Theory
open scoped BigOperators

attribute [-simp] Std.ExtTreeMap.get?_eq_getElem?

/-- The balance of `x` in `σ`, in wei. -/
def balOf (σ : AccountMap) (x : AccountAddress) : ℕ :=
  (σ.getD x default).balance.toNat

/-- The sum of the balances of all accounts. -/
def totalEth (σ : AccountMap) : ℕ :=
  ∑ x : AccountAddress, balOf σ x

theorem getD_eq_of_get?_none {σ : AccountMap} {x : AccountAddress} (h : σ.get? x = none) :
    σ.getD x default = default := by
  simp [Std.ExtTreeMap.getD_eq_getD_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?, h]

theorem getD_eq_of_get?_some {σ : AccountMap} {x : AccountAddress} {acc : Account}
    (h : σ.get? x = some acc) : σ.getD x default = acc := by
  simp [Std.ExtTreeMap.getD_eq_getD_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?, h]

theorem getD_insert_self (σ : AccountMap) (k : AccountAddress) (acc : Account) :
    (σ.insert k acc).getD k default = acc := by
  simp [Std.ExtTreeMap.getD_eq_getD_getElem?]

theorem getD_insert_ne (σ : AccountMap) {k x : AccountAddress} (acc : Account) (h : x ≠ k) :
    (σ.insert k acc).getD x default = σ.getD x default := by
  simp [Std.ExtTreeMap.getD_eq_getD_getElem?, Std.ExtTreeMap.getElem?_insert,
    Std.LawfulEqCmp.compare_eq_iff_eq, Ne.symm h]

theorem balOf_of_get?_none {σ : AccountMap} {x : AccountAddress} (h : σ.get? x = none) :
    balOf σ x = 0 := by
  unfold balOf
  rw [getD_eq_of_get?_none h]
  rfl

theorem balOf_insert_self (σ : AccountMap) (k : AccountAddress) (acc : Account) :
    balOf (σ.insert k acc) k = acc.balance.toNat := by
  unfold balOf
  rw [getD_insert_self]

theorem balOf_insert_ne (σ : AccountMap) {k x : AccountAddress} (acc : Account) (h : x ≠ k) :
    balOf (σ.insert k acc) x = balOf σ x := by
  unfold balOf
  rw [getD_insert_ne σ acc h]

/-- Two different accounts together hold at most the total. -/
theorem balOf_add_le_total (σ : AccountMap) {x y : AccountAddress} (h : x ≠ y) :
    balOf σ x + balOf σ y ≤ totalEth σ := by
  unfold totalEth
  have hx : x ∈ (Finset.univ : Finset AccountAddress) := Finset.mem_univ x
  have hy : y ∈ (Finset.univ : Finset AccountAddress).erase x :=
    Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ y⟩
  rw [← Finset.add_sum_erase _ _ hx, ← Finset.add_sum_erase _ _ hy]
  omega

/-- When the total is below `2^256`, a transfer the sender can afford does not wrap the
recipient's balance. -/
theorem balOf_add_lt_of_total {σ : AccountMap} {r s : AccountAddress} {v : UInt256}
    (htotal : totalEth σ < UInt256.size) (hv : v.toNat ≤ balOf σ s) (h : r ≠ s) :
    balOf σ r + v.toNat < UInt256.size := by
  have := balOf_add_le_total σ h
  omega

/-! ## The value transfer -/

/-- The first half of `sendEth`: `r` is credited. -/
def creditMap (r : AccountAddress) (v : UInt256) (σ : AccountMap) : AccountMap :=
  match σ.get? r with
  | none =>
    if (v != UInt256.ofNat 0) = true then σ.insert r { (default : Account) with balance := v }
    else σ
  | some acc => σ.insert r { acc with balance := acc.balance + v }

/-- The second half of `sendEth`: `s` is debited. -/
def debitMap (s : AccountAddress) (v : UInt256) (σ : AccountMap) : AccountMap :=
  match σ.get? s with
  | none => σ
  | some acc => σ.insert s { acc with balance := acc.balance - v }

theorem sendEth_eq (r s : AccountAddress) (v : UInt256) (σ : AccountMap) :
    sendEth r s v true σ = debitMap s v (creditMap r v σ) := by
  unfold sendEth creditMap debitMap
  rfl

theorem balOf_creditMap (r : AccountAddress) (v : UInt256) (σ : AccountMap)
    (x : AccountAddress) :
    balOf (creditMap r v σ) x =
      if x = r then (balOf σ r + v.toNat) % UInt256.size else balOf σ x := by
  unfold creditMap
  cases hr : σ.get? r with
  | none =>
    simp only
    by_cases hv0 : (v != UInt256.ofNat 0) = true
    · rw [if_pos hv0]
      by_cases hx : x = r
      · subst hx
        rw [if_pos rfl, balOf_insert_self, balOf_of_get?_none hr, Nat.zero_add]
        exact (Nat.mod_eq_of_lt v.val.isLt).symm
      · rw [if_neg hx, balOf_insert_ne σ _ hx]
    · rw [if_neg hv0]
      by_cases hx : x = r
      · subst hx
        have hv : v = UInt256.ofNat 0 := by simpa using hv0
        rw [if_pos rfl, balOf_of_get?_none hr, hv]
        rfl
      · rw [if_neg hx]
  | some acc =>
    simp only
    by_cases hx : x = r
    · subst hx
      rw [if_pos rfl, balOf_insert_self]
      show (acc.balance + v).toNat = _
      rw [uadd_toNat]
      unfold balOf
      rw [getD_eq_of_get?_some hr]
    · rw [if_neg hx, balOf_insert_ne σ _ hx]

theorem balOf_debitMap (s : AccountAddress) (v : UInt256) (σ : AccountMap)
    (hv : v.toNat ≤ balOf σ s) (x : AccountAddress) :
    balOf (debitMap s v σ) x = if x = s then balOf σ s - v.toNat else balOf σ x := by
  unfold debitMap
  cases hs : σ.get? s with
  | none =>
    simp only
    by_cases hx : x = s
    · subst hx
      rw [if_pos rfl, balOf_of_get?_none hs]
      omega
    · rw [if_neg hx]
  | some acc =>
    simp only
    have hbal : balOf σ s = acc.balance.toNat := by
      unfold balOf
      rw [getD_eq_of_get?_some hs]
    by_cases hx : x = s
    · subst hx
      rw [if_pos rfl, balOf_insert_self, hbal]
      exact usub_toNat (by rw [← hbal]; exact hv)
    · rw [if_neg hx, balOf_insert_ne σ _ hx]

/-- Crediting and debiting the same account leaves its balance alone, also when the credit
wraps. -/
theorem balOf_debit_credit_self (s : AccountAddress) (v : UInt256) (σ : AccountMap)
    (hv : v.toNat ≤ balOf σ s) (x : AccountAddress) :
    balOf (debitMap s v (creditMap s v σ)) x = balOf σ x := by
  by_cases hx : x = s
  · subst hx
    cases hs : σ.get? x with
    | none =>
      have hv0 : v = UInt256.ofNat 0 := by
        rw [balOf_of_get?_none hs] at hv
        apply u256_inj
        have : v.toNat = 0 := by omega
        rw [this]
        rfl
      subst hv0
      have hc : creditMap x (UInt256.ofNat 0) σ = σ := by
        unfold creditMap
        rw [hs]
        rfl
      rw [hc]
      unfold debitMap
      rw [hs]
    | some acc =>
      have hc : creditMap x v σ = σ.insert x { acc with balance := acc.balance + v } := by
        unfold creditMap
        rw [hs]
      rw [hc]
      unfold debitMap
      have hget : (σ.insert x { acc with balance := acc.balance + v }).get? x =
          some { acc with balance := acc.balance + v } := by
        rw [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_insert_self]
      rw [hget]
      simp only
      rw [balOf_insert_self]
      have hcancel : acc.balance + v - v = acc.balance := by
        cases hb : acc.balance with
        | mk b =>
          cases v with
          | mk w =>
            show UInt256.mk (b + w - w) = UInt256.mk b
            rw [add_sub_cancel_right]
      rw [hcancel]
      unfold balOf
      rw [getD_eq_of_get?_some hs]
  · have h₁ : balOf (creditMap s v σ) x = balOf σ x := by
      rw [balOf_creditMap, if_neg hx]
    unfold debitMap
    split
    · exact h₁
    · rw [balOf_insert_ne _ _ hx]
      exact h₁

/-- **Balances after a value transfer.**  The sender `s` holds the value, and the balance of the
recipient `r` does not wrap. -/
theorem balOf_sendEth {r s : AccountAddress} {v : UInt256} {σ : AccountMap}
    (hv : v.toNat ≤ balOf σ s) (hno : r ≠ s → balOf σ r + v.toNat < UInt256.size)
    (x : AccountAddress) :
    balOf (sendEth r s v true σ) x =
      if r = s then balOf σ x
      else if x = r then balOf σ x + v.toNat
      else if x = s then balOf σ x - v.toNat
      else balOf σ x := by
  rw [sendEth_eq]
  by_cases hrs : r = s
  · subst hrs
    rw [if_pos rfl]
    exact balOf_debit_credit_self r v σ hv x
  · rw [if_neg hrs]
    have hs' : balOf (creditMap r v σ) s = balOf σ s := by
      rw [balOf_creditMap, if_neg (Ne.symm hrs)]
    rw [balOf_debitMap s v _ (by rw [hs']; exact hv)]
    by_cases hxs : x = s
    · subst hxs
      rw [if_pos rfl, hs', if_neg (Ne.symm hrs), if_pos rfl]
    · rw [if_neg hxs, balOf_creditMap]
      by_cases hxr : x = r
      · subst hxr
        rw [if_pos rfl, if_pos rfl, Nat.mod_eq_of_lt (hno hrs)]
      · rw [if_neg hxr, if_neg hxr, if_neg hxs]

/-- Moving `v` from `x` to `y` leaves a sum unchanged. -/
theorem sum_transfer_eq {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℕ) {x y : α}
    (hxy : x ≠ y) (v : ℕ) (hv : v ≤ f x) :
    (∑ a, Function.update (Function.update f x (f x - v)) y (f y + v) a) = ∑ a, f a := by
  have hx' : x ∈ (Finset.univ : Finset α) \ {y} :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hxy]⟩
  rw [Finset.sum_update_of_mem (Finset.mem_univ y), Finset.sum_update_of_mem hx']
  have hRy : (∑ a, f a) = f y + ∑ a ∈ (Finset.univ : Finset α) \ {y}, f a := by
    rw [← Finset.sum_update_of_mem (Finset.mem_univ y) f (f y), Function.update_eq_self]
  have hRx : (∑ a ∈ (Finset.univ : Finset α) \ {y}, f a)
      = f x + ∑ a ∈ ((Finset.univ : Finset α) \ {y}) \ {x}, f a := by
    rw [← Finset.sum_update_of_mem hx' f (f x), Function.update_eq_self]
  rw [hRy, hRx]
  omega

/-- **A value transfer does not change the total.** -/
theorem totalEth_sendEth {r s : AccountAddress} {v : UInt256} {σ : AccountMap}
    (hv : v.toNat ≤ balOf σ s) (hno : r ≠ s → balOf σ r + v.toNat < UInt256.size) :
    totalEth (sendEth r s v true σ) = totalEth σ := by
  unfold totalEth
  by_cases hrs : r = s
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [balOf_sendEth hv hno, if_pos hrs]
  · rw [← sum_transfer_eq (balOf σ) (Ne.symm hrs) v.toNat hv]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [balOf_sendEth hv hno, if_neg hrs]
    by_cases hxr : x = r
    · subst hxr
      rw [if_pos rfl, Function.update_self]
    · rw [if_neg hxr, Function.update_of_ne hxr]
      by_cases hxs : x = s
      · subst hxs
        rw [if_pos rfl, Function.update_self]
      · rw [if_neg hxs, Function.update_of_ne hxs]

/-! ## What a message call returns -/

section Theta

variable {fork : Fork}

/-- The account map a call to a precompiled contract returns. -/
theorem Theta_precompiled_accountMap_eq
    (σ σ₀ : AccountMap) (A : Substate) (s o r pc : AccountAddress) (g p v v' : UInt256)
    (d : ByteArray) (e : Fin 1025) (H : BlockHeader) (blobVersionedHashes : List ByteArray)
    (blocks : ProcessedBlocks) (w : Bool) :
    (Θ fork σ σ₀ A s o r (.Precompiled pc) g p v v' d e H blobVersionedHashes blocks w).1 =
      (if (Ξ_PRECOMPILE fork pc (sendEth r s v true σ) g A
          { codeOwner := r, sender := o, source := s, weiValue := v', calldata := d,
            code := default, gasPrice := p.toNat, header := H, depth := e, perm := w,
            blobVersionedHashes := blobVersionedHashes, blocks := blocks }).1 ==
          (∅ : AccountMap) then σ
        else (Ξ_PRECOMPILE fork pc (sendEth r s v true σ) g A
          { codeOwner := r, sender := o, source := s, weiValue := v', calldata := d,
            code := default, gasPrice := p.toNat, header := H, depth := e, perm := w,
            blobVersionedHashes := blobVersionedHashes, blocks := blocks }).1) := by
  unfold Θ sendEth
  simp
  rfl

/-- The success flag of a call to a precompiled contract. -/
theorem Theta_precompiled_flag
    (σ σ₀ : AccountMap) (A : Substate) (s o r pc : AccountAddress) (g p v v' : UInt256)
    (d : ByteArray) (e : Fin 1025) (H : BlockHeader) (blobVersionedHashes : List ByteArray)
    (blocks : ProcessedBlocks) (w : Bool) :
    (Θ fork σ σ₀ A s o r (.Precompiled pc) g p v v' d e H blobVersionedHashes blocks w).2.2.2.1 =
      (if (Ξ_PRECOMPILE fork pc (sendEth r s v true σ) g A
          { codeOwner := r, sender := o, source := s, weiValue := v', calldata := d,
            code := default, gasPrice := p.toNat, header := H, depth := e, perm := w,
            blobVersionedHashes := blobVersionedHashes, blocks := blocks }).1 ==
          (∅ : AccountMap) then false else true) := by
  unfold Θ sendEth
  simp
  rfl

/-- The success flag of a call that runs code. -/
theorem Theta_code_flag
    (σ σ₀ : AccountMap) (A : Substate) (s o r : AccountAddress) (code : ByteArray)
    (g p v v' : UInt256) (d : ByteArray) (e : Fin 1025) (H : BlockHeader)
    (blobVersionedHashes : List ByteArray) (blocks : ProcessedBlocks) (w : Bool) :
    (Θ fork σ σ₀ A s o r (.Code code) g p v v' d e H blobVersionedHashes blocks w).2.2.2.1 =
      (if (thetaXiResult A
        (Ξ fork (sendEth r s v true σ) σ₀ g A
          { codeOwner := r, sender := o, gasPrice := p.toNat, calldata := d,
            source := s, weiValue := v', depth := e, perm := w,
            code := code, header := H, blobVersionedHashes := blobVersionedHashes,
            blocks := blocks })).1 == (∅ : AccountMap) then false else true) := by
  unfold Θ sendEth thetaXiResult
  simp
  rfl

/-- **A message call that fails returns the initial account map.** -/
theorem Theta_accountMap_of_false {σ σ₀ σ' : AccountMap} {A A' : Substate}
    {s o r : AccountAddress} {c : ToExecute} {g g' p v v' : UInt256} {d out : ByteArray}
    {e : Fin 1025} {H : BlockHeader} {blobVersionedHashes : List ByteArray}
    {blocks : ProcessedBlocks} {w : Bool}
    (h : Θ fork σ σ₀ A s o r c g p v v' d e H blobVersionedHashes blocks w =
      (σ', g', A', false, out)) : σ' = σ := by
  have h1 : (Θ fork σ σ₀ A s o r c g p v v' d e H blobVersionedHashes blocks w).1 = σ' := by
    rw [h]
  have hz : (Θ fork σ σ₀ A s o r c g p v v' d e H blobVersionedHashes blocks w).2.2.2.1 =
      false := by rw [h]
  cases c with
  | Precompiled pc =>
    rw [Theta_precompiled_flag] at hz
    rw [Theta_precompiled_accountMap_eq] at h1
    split at hz
    · rename_i hempty
      rw [if_pos hempty] at h1
      exact h1.symm
    · cases hz
  | Code code =>
    rw [Theta_code_flag] at hz
    rw [Theta_code_accountMap] at h1
    unfold thetaXiAccountMap at h1
    split at hz
    · rename_i hempty
      simp only at h1
      rw [if_pos hempty] at h1
      exact h1.symm
    · cases hz

/-- The account map a call to a precompiled contract returns: the map after the transfer, or the
initial one when the precompiled contract fails. -/
theorem Theta_precompiled_accountMap
    (σ σ₀ : AccountMap) (A : Substate) (s o r pc : AccountAddress) (g p v v' : UInt256)
    (d : ByteArray) (e : Fin 1025) (H : BlockHeader) (blobVersionedHashes : List ByteArray)
    (blocks : ProcessedBlocks) (w : Bool) :
    (Θ fork σ σ₀ A s o r (.Precompiled pc) g p v v' d e H blobVersionedHashes blocks w).1 = σ ∨
      (Θ fork σ σ₀ A s o r (.Precompiled pc) g p v v' d e H blobVersionedHashes blocks w).1 =
        sendEth r s v true σ := by
  rw [Theta_precompiled_accountMap_eq]
  rcases precompiled_result_accountMap_empty_or_self (fork := fork) pc (sendEth r s v true σ) g A
      { codeOwner := r, sender := o, source := s, weiValue := v', calldata := d,
        code := default, gasPrice := p.toNat, header := H, depth := e, perm := w,
        blobVersionedHashes := blobVersionedHashes, blocks := blocks } with hempty | hself
  · left
    rw [hempty]
    rfl
  · rw [hself]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl

end Theta

/-! ## Invariants that read the balance -/

section Framework

variable {fork : Fork} {ι : Type} {a : AccountAddress} {code : ByteArray} {H : BlockHeader}
  {T : ℕ} {Q : ι → Storage → ℕ → Prop}

/-- In `σ`, the account `a` has code `code`, and its storage and its balance satisfy `Q`. -/
def HoldsB (a : AccountAddress) (code : ByteArray) (Q : Storage → ℕ → Prop) (σ : AccountMap) :
    Prop :=
  (σ.getD a default).code = code ∧ Q (σ.getD a default).storage (balOf σ a)

/-- `Q` is kept when the balance grows. -/
def BalMono (Q : Storage → ℕ → Prop) : Prop :=
  ∀ (st : Storage) (b b' : ℕ), b ≤ b' → Q st b → Q st b'

/-- The balance of `a` once the sender `s` of a call has been debited the value `v`: the call
takes the value from `a` when `a` is the sender. -/
def debitedBal (a s : AccountAddress) (v : UInt256) (σ : AccountMap) : ℕ :=
  if s = a then balOf σ a - v.toNat else balOf σ a

theorem debitedBal_le (a s : AccountAddress) (v : UInt256) (σ : AccountMap) :
    debitedBal a s v σ ≤ balOf σ a := by
  unfold debitedBal
  split <;> omega

/-- One change of the account `a` during a message call with block header `H`, started in a state
whose total balance is at most `T`:

* a change that keeps the nonce, code and storage of `a` and does not lower its balance;
* any change, when `a` holds no code;
* a value transfer that the sender can afford, from another account or of value zero;
* a complete message call to `a`, at depth at least `dmin`, in the same block, from another
  account that can afford the value, with calldata shorter than `2^256` bytes.

In the last two the total balance is still at most `T`. -/
inductive Change (a : AccountAddress) (H : BlockHeader) (T : ℕ) (dmin : ℕ) :
    AccountMap → AccountMap → Prop where
  | unchanged {σ σ' : AccountMap} : unchanged a σ σ' → Change a H T dmin σ σ'
  | codeless {σ σ' : AccountMap} : (σ.getD a default).code.size = 0 → Change a H T dmin σ σ'
  | credit {σ : AccountMap} {r s : AccountAddress} {v : UInt256} :
      (s ≠ a ∨ v = ⟨0⟩) → v.toNat ≤ balOf σ s → totalEth σ ≤ T →
      Change a H T dmin σ (sendEth r s v true σ)
  | own {σ σ₀ σ' : AccountMap} {A A' : Substate} {s o : AccountAddress} {g g' p v : UInt256}
      {d out : ByteArray} {e : Fin 1025} {blobVersionedHashes : List ByteArray}
      {blocks : ProcessedBlocks} {w z : Bool} {fork : Fork} :
      dmin ≤ e.val → d.size < UInt256.size → s ≠ a → v.toNat ≤ balOf σ s → totalEth σ ≤ T →
      Θ fork σ σ₀ A s o a (toExecute fork σ a) g p v v d e H blobVersionedHashes blocks w =
        (σ', g', A', z, out) →
      Change a H T dmin σ σ'

/-- A sequence of `Change` steps. -/
def Changes (a : AccountAddress) (H : BlockHeader) (T : ℕ) (dmin : ℕ) :
    AccountMap → AccountMap → Prop :=
  Relation.ReflTransGen (Change a H T dmin)

/-- **Locality with balances.**  A message call at depth `e` that is not sent to `a` returns the
initial account map, or changes `a` only through `Change` steps after the value transfer; the
runs of the code of `a` among them are at depth `e + 1` or deeper.  The sender can afford the
value and the total balance is at most `T < 2^256`.  Proved in
`Proofs.CallDepth.BalanceLocality` (`balanceLocality`). -/
def BalanceLocality : Prop :=
  ∀ (a : AccountAddress) (H : BlockHeader) (T : ℕ), T < UInt256.size →
    ∀ (fork : Fork) (σ σ₀ : AccountMap) (A : Substate) (s o r : AccountAddress) (c : ToExecute)
      (g p v v' : UInt256) (d : ByteArray) (e : Fin 1025) (blobVersionedHashes : List ByteArray)
      (blocks : ProcessedBlocks) (w : Bool) (σ' : AccountMap) (g' : UInt256) (A' : Substate)
      (z : Bool) (out : ByteArray),
      r ≠ a → totalEth σ ≤ T → v.toNat ≤ balOf σ s →
      Θ fork σ σ₀ A s o r c g p v v' d e H blobVersionedHashes blocks w = (σ', g', A', z, out) →
      σ' = σ ∨ Changes a H T (e.val + 1) (sendEth r s v true σ) σ'

/-- **Message calls do not create ether.**  If the sender can afford the value and the total
balance is below `2^256`, the total balance after the call is at most the one before.  Proved
in `Proofs.CallDepth.Supply` (`ethConserved`). -/
def EthConserved : Prop :=
  ∀ (fork : Fork) (σ σ₀ : AccountMap) (A : Substate) (s o r : AccountAddress) (c : ToExecute)
    (g p v v' : UInt256) (d : ByteArray) (e : Fin 1025) (H : BlockHeader)
    (blobVersionedHashes : List ByteArray) (blocks : ProcessedBlocks) (w : Bool)
    (σ' : AccountMap) (g' : UInt256) (A' : Substate) (z : Bool) (out : ByteArray),
    v.toNat ≤ balOf σ s → totalEth σ < UInt256.size →
    Θ fork σ σ₀ A s o r c g p v v' d e H blobVersionedHashes blocks w = (σ', g', A', z, out) →
    totalEth σ' ≤ totalEth σ

/-- Every message call at depth `depth` or deeper, in the block `H`, keeps each `Q i`.  The call
starts in a state whose total balance is at most `T`, and its sender can afford the value.  `Q i`
is assumed of the storage of `a` and of its balance after the sender has been debited: when `a`
itself sends the value, of its balance without the value. -/
def CallsKeep (a : AccountAddress) (code : ByteArray) (H : BlockHeader) (T : ℕ)
    (Q : ι → Storage → ℕ → Prop) (depth : ℕ) : Prop :=
  ∀ (i : ι) (fork : Fork) (σ σ₀ : AccountMap) (A : Substate) (s o r : AccountAddress)
    (g p v : UInt256) (d : ByteArray) (e : Fin 1025) (blobVersionedHashes : List ByteArray)
    (blocks : ProcessedBlocks) (w : Bool) (σ' : AccountMap) (g' : UInt256) (A' : Substate)
    (z : Bool) (out : ByteArray),
    depth ≤ e.val →
    (r = a → d.size < UInt256.size) →
    totalEth σ ≤ T →
    v.toNat ≤ balOf σ s →
    (σ.getD a default).code = code →
    Q i (σ.getD a default).storage (debitedBal a s v σ) →
    Θ fork σ σ₀ A s o r (toExecute fork σ r) g p v v d e H blobVersionedHashes blocks w =
      (σ', g', A', z, out) →
    HoldsB a code (Q i) σ'

theorem CallsKeep.mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (hc : CallsKeep a code H T Q d₁) :
    CallsKeep a code H T Q d₂ :=
  fun i fork σ σ₀ A s o r g p v d e bvh blocks w σ' g' A' z out he =>
    hc i fork σ σ₀ A s o r g p v d e bvh blocks w σ' g' A' z out (Nat.le_trans h he)

/-- A run of `code` in the account `a`, in the block `H`, keeps each `Q i`, provided the calls
one level deeper keep every `Q j`.  The run starts after the value of the call has been credited:
the balance of `a` is `b₀` plus the value, and `Q i` holds of the storage and of `b₀`. -/
def OwnRunsKeep (a : AccountAddress) (code : ByteArray) (H : BlockHeader) (T : ℕ)
    (Q : ι → Storage → ℕ → Prop) : Prop :=
  ∀ (i : ι) (fork : Fork) (σ σ₀ : AccountMap) (g : UInt256) (A : Substate) (I : ExecutionEnv)
    (b₀ : ℕ) (σ' : AccountMap) (g' : UInt256) (A' : Substate) (out : ByteArray),
    I.code = code →
    I.codeOwner = a →
    I.calldata.size < UInt256.size →
    I.header = H →
    totalEth σ ≤ T →
    (σ.getD a default).code = code →
    balOf σ a = b₀ + I.weiValue.toNat →
    Q i (σ.getD a default).storage b₀ →
    CallsKeep a code H T Q (I.depth.val + 1) →
    Ξ fork σ σ₀ g A I = .ok (.success (σ', g', A') out) →
    HoldsB a code (Q i) σ'

/-- `HoldsB` along a sequence of changes of `a`, if the message calls to `a` in it keep it. -/
theorem holdsB_of_changes (hcode0 : code.size ≠ 0) (hT : T < UInt256.size)
    {P : Storage → ℕ → Prop} (hmono : BalMono P) {dmin : ℕ}
    (hown : ∀ (σ σ₀ σ' : AccountMap) (A A' : Substate) (s o : AccountAddress)
      (g g' p v : UInt256) (d out : ByteArray) (e : Fin 1025)
      (blobVersionedHashes : List ByteArray) (blocks : ProcessedBlocks) (w z : Bool)
      (fork : Fork),
      dmin ≤ e.val → d.size < UInt256.size → s ≠ a → v.toNat ≤ balOf σ s → totalEth σ ≤ T →
      HoldsB a code P σ →
      Θ fork σ σ₀ A s o a (toExecute fork σ a) g p v v d e H blobVersionedHashes blocks w =
        (σ', g', A', z, out) →
      HoldsB a code P σ')
    {σ σ' : AccountMap} (hσ : HoldsB a code P σ) (h : Changes a H T dmin σ σ') :
    HoldsB a code P σ' := by
  induction h with
  | refl => exact hσ
  | @tail σ₁ σ₂ _ hstep ih =>
    have hσ₁ : HoldsB a code P σ₁ := ih
    cases hstep with
    | unchanged hu =>
      cases hu with
      | null hnone =>
        exfalso; apply hcode0
        rw [← hσ₁.1, getD_eq_of_get?_none hnone]; rfl
      | empty acc hsome _ hsize _ =>
        exfalso; apply hcode0
        rw [← hσ₁.1, getD_eq_of_get?_some hsome]; exact hsize
      | present acc acc' hsome hsome' _ hc hs _ hb =>
        have h₁ := getD_eq_of_get?_some hsome
        have h₂ := getD_eq_of_get?_some hsome'
        refine ⟨?_, ?_⟩
        · rw [h₂, ← hc, ← h₁]; exact hσ₁.1
        · have hQ := hσ₁.2
          unfold balOf at hQ ⊢
          rw [h₁] at hQ
          rw [h₂, ← hs]
          exact hmono _ _ _ hb hQ
    | codeless hnocode =>
      exfalso; apply hcode0
      rw [← hσ₁.1]; exact hnocode
    | @credit r s v hs hv htot =>
      have hno : r ≠ s → balOf σ₁ r + v.toNat < UInt256.size :=
        fun hrs => balOf_add_lt_of_total (lt_of_le_of_lt htot hT) hv hrs
      refine ⟨?_, ?_⟩
      · rw [← sendEth_accountCodeStateEq r s v true σ₁ a]; exact hσ₁.1
      · rw [← (sendEth_accountStorageStateEq r s v true σ₁ a).1]
        refine hmono _ _ _ ?_ hσ₁.2
        rw [balOf_sendEth hv hno a]
        split
        · exact le_refl _
        · split
          · omega
          · rcases hs with hs | hzero
            · rw [if_neg (Ne.symm hs)]
            · subst hzero
              split
              · exact le_of_eq (Nat.sub_zero _).symm
              · exact le_refl _
    | own hd hsize hs hv htot hΘ =>
      exact hown _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hsize hs hv htot hσ₁ hΘ

/-- **Call-depth induction with balances.**  If every run of `code` in the account `a` keeps each
`Q i` whenever the calls one level deeper keep every `Q j`, then every message call keeps each
`Q i`.  The fact about the EVM it uses, locality with balances, is taken as a hypothesis here;
it is proved in `Proofs.CallDepth.BalanceLocality` (`balanceLocality`). -/
theorem calls_keep (hloc : BalanceLocality) (hcode0 : code.size ≠ 0)
    (hcode23 : code.size ≠ 23) (hT : T < UInt256.size) (hmono : ∀ i, BalMono (Q i))
    (hown : OwnRunsKeep a code H T Q) : CallsKeep a code H T Q 0 := by
  have key : ∀ k, CallsKeep a code H T Q (1025 - k) := by
    intro k
    induction k with
    | zero =>
      intro i fork σ σ₀ A s o r g p v d e bvh blocks w σ' g' A' z out he
      have := e.isLt
      omega
    | succ k ih =>
      intro i fork σ σ₀ A s o r g p v d e bvh blocks w σ' g' A' z out he hsize htot hv hcode hQ hΘ
      by_cases hdeep : 1025 - k ≤ e.val
      · exact ih i fork σ σ₀ A s o r g p v d e bvh blocks w σ' g' A' z out hdeep hsize htot hv
          hcode hQ hΘ
      · have hrely : CallsKeep a code H T Q (e.val + 1) := ih.mono (by omega)
        have htotlt : totalEth σ < UInt256.size := lt_of_le_of_lt htot hT
        have hno : r ≠ s → balOf σ r + v.toNat < UInt256.size :=
          fun hrs => balOf_add_lt_of_total htotlt hv hrs
        -- nothing happened: the balance of `a` is at least the debited one
        have hsame : HoldsB a code (Q i) σ :=
          ⟨hcode, hmono i _ _ _ (debitedBal_le a s v σ) hQ⟩
        by_cases hr : r = a
        · subst hr
          have hσ'eq : σ' = (Θ fork σ σ₀ A s o r (toExecute fork σ r) g p v v d e H bvh
              blocks w).1 := by rw [hΘ]
          -- the state after the transfer
          have hcode₁ : ((sendEth r s v true σ).getD r default).code = code := by
            rw [← sendEth_accountCodeStateEq r s v true σ r]; exact hcode
          have hbal₁ : balOf (sendEth r s v true σ) r = debitedBal r s v σ + v.toNat := by
            rw [balOf_sendEth hv hno r]
            unfold debitedBal
            by_cases hrs : r = s
            · subst hrs
              rw [if_pos rfl, if_pos rfl]
              omega
            · rw [if_neg hrs, if_pos rfl, if_neg (Ne.symm hrs)]
          have hQ₁ : Q i ((sendEth r s v true σ).getD r default).storage
              (debitedBal r s v σ) := by
            rw [← (sendEth_accountStorageStateEq r s v true σ r).1]; exact hQ
          have hholds₁ : HoldsB r code (Q i) (sendEth r s v true σ) :=
            ⟨hcode₁, by
              rw [hbal₁]
              exact hmono i _ _ _ (Nat.le_add_right _ _) hQ₁⟩
          rcases toExecute_of_holds (fork := fork) (P := fun _ => True) hcode0 hcode23
              ⟨hcode, trivial⟩ with hpre | hrun
          · rw [hpre] at hσ'eq
            rcases Theta_precompiled_accountMap (fork := fork) σ σ₀ A s o r r g p v v d e H bvh
                blocks w with h | h
            · rw [hσ'eq, h]; exact hsame
            · rw [hσ'eq, h]; exact hholds₁
          · rw [hrun] at hσ'eq
            rw [hσ'eq, Theta_code_accountMap]
            cases hΞ : Ξ fork (sendEth r s v true σ) σ₀ g A
                { codeOwner := r, sender := o, gasPrice := p.toNat, calldata := d,
                  source := s, weiValue := v, depth := e, perm := w,
                  code := code, header := H, blobVersionedHashes := bvh,
                  blocks := blocks } with
            | error err => simpa [thetaXiAccountMap, thetaXiResult] using hsame
            | ok result =>
              cases result with
              | revert gr outr => simpa [thetaXiAccountMap, thetaXiResult] using hsame
              | success res outs =>
                rcases res with ⟨σ'', g'', A''⟩
                by_cases hempty : (σ'' == (∅ : AccountMap)) = true
                · simpa [thetaXiAccountMap, thetaXiResult, hempty] using hsame
                · have h'' : HoldsB r code (Q i) σ'' :=
                    hown i fork _ σ₀ g A _ (debitedBal r s v σ) σ'' g'' A'' outs rfl rfl
                      (hsize rfl) rfl
                      (by rw [totalEth_sendEth hv hno]; exact htot) hcode₁ hbal₁ hQ₁ hrely hΞ
                  simpa [thetaXiAccountMap, thetaXiResult, hempty] using h''
        · rcases hloc a H T hT fork σ σ₀ A s o r (toExecute fork σ r) g p v v d e bvh blocks w
              σ' g' A' z out hr htot hv hΘ with rfl | hch
          · exact hsame
          · have hholds₁ : HoldsB a code (Q i) (sendEth r s v true σ) := by
              refine ⟨?_, ?_⟩
              · rw [← sendEth_accountCodeStateEq r s v true σ a]; exact hcode
              · rw [← (sendEth_accountStorageStateEq r s v true σ a).1]
                have hb : balOf (sendEth r s v true σ) a = debitedBal a s v σ := by
                  rw [balOf_sendEth hv hno a]
                  unfold debitedBal
                  by_cases hrs : r = s
                  · subst hrs
                    rw [if_pos rfl, if_neg hr]
                  · rw [if_neg hrs, if_neg (Ne.symm hr)]
                    by_cases hsa : s = a
                    · rw [if_pos hsa.symm, if_pos hsa]
                    · rw [if_neg (Ne.symm hsa), if_neg hsa]
                rw [hb]
                exact hQ
            refine holdsB_of_changes hcode0 hT (hmono i) ?_ hholds₁ hch
            intro σ₁ σ₀₁ σ₁' A₁ A₁' s₁ o₁ g₁ g₁' p₁ v₁ d₁ out₁ e₁ bvh₁ blocks₁ w₁ z₁ fork₁
              hd hsz hs₁ hv₁ htot₁ hσ₁ hΘ₁
            refine hrely i fork₁ σ₁ σ₀₁ A₁ s₁ o₁ a g₁ p₁ v₁ d₁ e₁ bvh₁ blocks₁ w₁ σ₁' g₁' A₁' z₁
              out₁ hd (fun _ => hsz) htot₁ hv₁ hσ₁.1 ?_ hΘ₁
            unfold debitedBal
            rw [if_neg hs₁]
            exact hσ₁.2
  simpa using key 1025

end Framework

end CallDepth
