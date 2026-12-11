import EVM.AccountLocality
import Ethereum.Theory.StaticStorage
import Reasoning.EVMWord
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Accounts and balances

`balOf σ x` is the balance of the account `x` in wei, and `totalEth σ` the sum of all balances.
This file says how a value transfer (`sendEth`, the first step of a message call) changes them:

* `balOf_sendEth`: the recipient gains the value and the sender loses it;
* `totalEth_sendEth`: the total does not change.

Balances are 256-bit words, and the transfer adds and subtracts modulo `2^256`.  Both statements
therefore need that the sender holds the value and that the recipient's balance does not wrap.
The second follows when the total is below `2^256` (`balOf_add_lt_of_total`).

The file also has the values of the storage slots of an account (`slotsOf`), and what a message
call returns: its account map and its success flag, for a call to a precompiled contract and for
a call that runs code.
-/

namespace CallDepth

open Ethereum Ethereum.EVM Reasoning.Theory
open scoped BigOperators

attribute [-simp] Std.ExtTreeMap.get?_eq_getElem?

/-- The balance of `x` in `σ`, in wei. -/
def balOf (σ : AccountMap) (x : AccountAddress) : ℕ :=
  (σ.getD x default).balance.toNat

/-- The sum of the balances of all accounts. -/
def totalEth (σ : AccountMap) : ℕ :=
  ∑ x : AccountAddress, balOf σ x

/-- The values of the storage slots of the account `a` in `σ`. -/
def slotsOf (σ : AccountMap) (a : AccountAddress) : UInt256 → UInt256 :=
  fun k => (σ.getD a default).storage.getD k ⟨0⟩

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

/-- The balance transfer that starts a contract creation changes no code and no storage. -/
theorem sendEthCreate_code_storage (a' s : AccountAddress) (v : UInt256) (z : Bool)
    (σ : AccountMap) (q : AccountAddress) :
    ((sendEthCreate a' s v z σ).getD q default).code = (σ.getD q default).code ∧
      ((sendEthCreate a' s v z σ).getD q default).storage = (σ.getD q default).storage := by
  unfold sendEthCreate
  cases z with
  | false => simp
  | true =>
    simp only [if_true]
    cases hs : σ.get? s with
    | none => simp
    | some ac =>
      simp only
      have h₁s := accountStorageStateEq_insert_preserve σ s { ac with balance := ac.balance - v }
        (by rw [getD_eq_of_get?_some hs]) (by rw [getD_eq_of_get?_some hs])
      have h₁c := accountCodeStateEq_insert_preserve σ s { ac with balance := ac.balance - v }
        (by rw [getD_eq_of_get?_some hs])
      set σ₁ := σ.insert s { ac with balance := ac.balance - v } with hσ₁
      have h₂s := accountStorageStateEq_insert_preserve σ₁ a'
        { (σ.getD a' default) with
          nonce := (σ.getD a' default).nonce + ⟨1⟩
          balance := v + (σ.getD a' default).balance }
        (by exact (h₁s a').1) (by exact (h₁s a').2)
      have h₂c := accountCodeStateEq_insert_preserve σ₁ a'
        { (σ.getD a' default) with
          nonce := (σ.getD a' default).nonce + ⟨1⟩
          balance := v + (σ.getD a' default).balance }
        (by exact h₁c a')
      exact ⟨((h₁c q).trans (h₂c q)).symm, ((h₁s q).1.trans (h₂s q).1).symm⟩

/-! ## What a message call returns -/

section Theta

variable {fork : Fork}

/-- The account map a call returns when it runs `code` (not a precompiled contract): that of the
run of `code` after the balance transfer, or the initial one when the run does not succeed. -/
theorem Theta_code_accountMap
    (σ σ₀ : AccountMap) (A : Substate) (s o r : AccountAddress) (code : ByteArray)
    (g p v v' : UInt256) (d : ByteArray) (e : Fin 1025) (H : BlockHeader)
    (blobVersionedHashes : List ByteArray) (blocks : ProcessedBlocks) (w : Bool) :
    (Θ fork σ σ₀ A s o r (.Code code) g p v v' d e H blobVersionedHashes blocks w).1 =
      thetaXiAccountMap σ A
        (Ξ fork (sendEth r s v true σ) σ₀ g A
          { codeOwner := r, sender := o, gasPrice := p.toNat, calldata := d,
            source := s, weiValue := v', depth := e, perm := w,
            code := code, header := H, blobVersionedHashes := blobVersionedHashes,
            blocks := blocks }) := by
  unfold Θ sendEth thetaXiAccountMap thetaXiResult
  simp
  rfl

/-- Code that is not 23 bytes long is not an EIP-7702 delegation designator: an account that holds
it runs it. -/
theorem delegatedCode_of_size_ne {code : ByteArray} (hcode23 : code.size ≠ 23) (σ : AccountMap) :
    delegatedCode fork σ code = code := by
  unfold delegatedCode delegationTarget?
  simp [hcode23]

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
    rw [DepthLocality.precompiled_Theta_accountMap_eq] at h1
    dsimp only at h1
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
  rw [DepthLocality.precompiled_Theta_accountMap_eq]
  dsimp only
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

end CallDepth
