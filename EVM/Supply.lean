import EVM.Frame

/-!
# Message calls do not create ether

`ethConserved : EthConserved`: if the sender of a message call can afford the value and the
total balance of all accounts is below `2^256`, the total balance after the call is at most the
total balance before.  It can be lower: `SELFDESTRUCT` to oneself, in the transaction that
created the contract, burns the balance.

The proof is by induction on the call depth, together with the same statement for contract
creation.  A run of code changes the account map through `Act` steps (`EVM.Frame`), and
no step raises the total:

* a write to the running account keeps or lowers its balance;
* a transfer that the sender can afford moves value; the recipient's balance does not wrap,
  because the total is below `2^256`;
* a nested call or creation is one level deeper.

The statement for a creation assumes that the nonce of the creator is not zero.  The interpreter
raises it before it calls `Lambda`.  It is needed for the case where the address of the new
contract is the address of the creator: `Lambda` then credits the value without debiting it, but
it also fails, because an account with a nonzero nonce is already there, and returns the initial
account map.
-/

namespace CallDepth

open Ethereum Ethereum.EVM Ethereum.EVM.DepthLocality Reasoning.Theory
open scoped BigOperators

attribute [-simp] Std.ExtTreeMap.get?_eq_getElem?

/-- **Message calls do not create ether.**  If the sender can afford the value and the total
balance is below `2^256`, the total balance after the call is at most the one before.  Proved
by `ethConserved`. -/
def EthConserved : Prop :=
  ∀ (fork : Fork) (σ σ₀ : AccountMap) (A : Substate) (s o r : AccountAddress) (c : ToExecute)
    (g p v v' : UInt256) (d : ByteArray) (e : Fin 1025) (H : BlockHeader)
    (blobVersionedHashes : List ByteArray) (blocks : ProcessedBlocks) (w : Bool)
    (σ' : AccountMap) (g' : UInt256) (A' : Substate) (z : Bool) (out : ByteArray),
    v.toNat ≤ balOf σ s → totalEth σ < UInt256.size →
    Θ fork σ σ₀ A s o r c g p v v' d e H blobVersionedHashes blocks w = (σ', g', A', z, out) →
    totalEth σ' ≤ totalEth σ

variable {fork : Fork}

/-! ## What a message call and a contract creation return -/

/-- **What a message call returns**: the initial account map, or the map after the value
transfer (a precompiled contract), or the map of a successful run of code that started after the
value transfer. -/
theorem Theta_result {σ σ₀ σ' : AccountMap} {A A' : Substate} {s o r : AccountAddress}
    {c : ToExecute} {g g' p v v' : UInt256} {d out : ByteArray} {e : Fin 1025}
    {H : BlockHeader} {blobVersionedHashes : List ByteArray} {blocks : ProcessedBlocks}
    {w z : Bool}
    (h : Θ fork σ σ₀ A s o r c g p v v' d e H blobVersionedHashes blocks w =
      (σ', g', A', z, out)) :
    σ' = σ ∨ σ' = sendEth r s v true σ ∨
      ∃ (code : ByteArray) (g'' : UInt256) (A'' : Substate) (out' : ByteArray),
        Ξ fork (sendEth r s v true σ) σ₀ g A
          { codeOwner := r, sender := o, gasPrice := p.toNat, calldata := d,
            source := s, weiValue := v', depth := e, perm := w,
            code := code, header := H, blobVersionedHashes := blobVersionedHashes,
            blocks := blocks } = .ok (.success (σ', g'', A'') out') := by
  have h1 : (Θ fork σ σ₀ A s o r c g p v v' d e H blobVersionedHashes blocks w).1 = σ' := by
    rw [h]
  cases c with
  | Precompiled pc =>
    rcases Theta_precompiled_accountMap (fork := fork) σ σ₀ A s o r pc g p v v' d e H
        blobVersionedHashes blocks w with h2 | h2
    · exact Or.inl (h1.symm.trans h2)
    · exact Or.inr (Or.inl (h1.symm.trans h2))
  | Code code =>
    rw [Theta_code_accountMap] at h1
    cases hΞ : Ξ fork (sendEth r s v true σ) σ₀ g A
        { codeOwner := r, sender := o, gasPrice := p.toNat, calldata := d,
          source := s, weiValue := v', depth := e, perm := w,
          code := code, header := H, blobVersionedHashes := blobVersionedHashes,
          blocks := blocks } with
    | error err =>
      rw [hΞ] at h1
      left
      simpa [thetaXiAccountMap, thetaXiResult] using h1.symm
    | ok result =>
      cases result with
      | revert gr outr =>
        rw [hΞ] at h1
        left
        simpa [thetaXiAccountMap, thetaXiResult] using h1.symm
      | success res outs =>
        rcases res with ⟨σ'', g'', A''⟩
        rw [hΞ] at h1
        by_cases hempty : (σ'' == (∅ : AccountMap)) = true
        · left
          simpa [thetaXiAccountMap, thetaXiResult, hempty] using h1.symm
        · right; right
          have hσ : σ'' = σ' := by simpa [thetaXiAccountMap, thetaXiResult, hempty] using h1
          subst hσ
          exact ⟨code, g'', A'', outs, hΞ⟩

/-- **What a contract creation returns**: the initial account map, or the map of a successful
run of the initialisation code, with the returned code stored.  The run starts after the value
has moved to the new address `a` and the nonce of `a` has been raised
(`sendEthCreate a s v true σ`).  In the second case the account at `a` had no code and nonce
zero. -/
theorem Lambda_result {σ σ₀ σ' : AccountMap} {A A' : Substate} {s o a : AccountAddress}
    {g g' p v : UInt256} {i out : ByteArray} {e : Fin 1025} {ζ : Option ByteArray}
    {H : BlockHeader} {blobVersionedHashes : List ByteArray} {blocks : ProcessedBlocks}
    {w z : Bool}
    (h : Lambda fork σ σ₀ A s o g p v i e ζ H blobVersionedHashes blocks w =
      (a, σ', g', A', z, out)) :
    σ' = σ ∨
      ∃ (code : ByteArray) (AStar : Substate) (σ'' : AccountMap) (g'' : UInt256)
        (A'' : Substate) (ret : ByteArray),
        Ξ fork (sendEthCreate a s v true σ) σ₀ g AStar
          { codeOwner := a, sender := o, source := s, weiValue := v, calldata := default,
            code := code, gasPrice := p.toNat, header := H, depth := e, perm := w,
            blobVersionedHashes := blobVersionedHashes, blocks := blocks } =
          .ok (.success (σ'', g'', A'') ret) ∧
        (∀ ac, σ.get? a = some ac → ac.code = ByteArray.empty ∧ ac.nonce = ⟨0⟩) ∧
        σ' = σ''.insert a { σ''.getD a default with code := ret } := by
  unfold Lambda at h
  simp at h
  split at h <;> rename_i hXi
  · simp at h
    rcases h with ⟨ha, hσ, hg, hA, hz, ho⟩
    exact Or.inl hσ.symm
  · simp at h
    rcases h with ⟨ha, hσ, hg, hA, hz, ho⟩
    exact Or.inl hσ.symm
  · rename_i σStarStar gStarStar AStarStar returnedData
    simp at h
    rcases h with ⟨ha, hσ, hg, hA, hz, ho⟩
    rw [ha] at hXi
    split_ifs at hσ with hfinal
    · exact Or.inl hσ.symm
    · try rw [ha] at hfinal
      try rw [ha] at hσ
      clear hA hg hz ho
      refine Or.inr ⟨_, _, σStarStar, gStarStar, AStarStar, returnedData, hXi, ?_, hσ.symm⟩
      intro ac hac
      rw [hac] at hfinal
      simp at hfinal
      exact hfinal.1

/-! ## Totals -/

theorem get?_insert_self (σ : AccountMap) (k : AccountAddress) (acc : Account) :
    (σ.insert k acc).get? k = some acc := by
  simp [Std.ExtTreeMap.get?_eq_getElem?]

theorem get?_getD (σ : AccountMap) (x : AccountAddress) :
    (σ.get? x).getD default = σ.getD x default := by
  cases h : σ.get? x with
  | none => rw [getD_eq_of_get?_none h]; rfl
  | some acc => rw [getD_eq_of_get?_some h]; rfl

/-- A write that does not raise the balance of the account does not raise the total. -/
theorem totalEth_insert_le {σ : AccountMap} {k : AccountAddress} {new : Account}
    (h : new.balance.toNat ≤ balOf σ k) : totalEth (σ.insert k new) ≤ totalEth σ := by
  unfold totalEth
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : x = k
  · subst hx
    rw [balOf_insert_self]
    exact h
  · rw [balOf_insert_ne σ new hx]

/-- A write that keeps the balance of the account keeps the total. -/
theorem totalEth_insert_eq {σ : AccountMap} {k : AccountAddress} {new : Account}
    (h : new.balance.toNat = balOf σ k) : totalEth (σ.insert k new) = totalEth σ := by
  unfold totalEth
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x = k
  · subst hx
    rw [balOf_insert_self]
    exact h
  · rw [balOf_insert_ne σ new hx]

/-- Two maps whose balances differ by a transfer of `v` from `x` to `y` have the same total. -/
theorem totalEth_eq_of_transfer {σ σ' : AccountMap} {x y : AccountAddress} (hxy : x ≠ y)
    (v : ℕ) (hv : v ≤ balOf σ x) (hx : balOf σ' x = balOf σ x - v)
    (hy : balOf σ' y = balOf σ y + v)
    (hrest : ∀ z, z ≠ x → z ≠ y → balOf σ' z = balOf σ z) :
    totalEth σ' = totalEth σ := by
  unfold totalEth
  rw [← sum_transfer_eq (balOf σ) hxy v hv]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hzy : z = y
  · subst hzy
    rw [Function.update_self]
    exact hy
  · rw [Function.update_of_ne hzy]
    by_cases hzx : z = x
    · subst hzx
      rw [Function.update_self]
      exact hx
    · rw [Function.update_of_ne hzx]
      exact hrest z hzx hzy

/-- A nonce below `2^64 - 1`, raised by one, is not zero. -/
theorem nonce_succ_ne_zero {n : UInt256} (h : n.toNat < 2 ^ 64 - 1) : n + ⟨1⟩ ≠ ⟨0⟩ := by
  intro heq
  have h1 := congrArg UInt256.toNat heq
  rw [uadd_toNat] at h1
  have h2 : (⟨1⟩ : UInt256).toNat = 1 := rfl
  have h3 : (⟨0⟩ : UInt256).toNat = 0 := rfl
  have hsz : (2 : ℕ) ^ 64 ≤ UInt256.size := by decide
  rw [h2, h3, Nat.mod_eq_of_lt (by omega)] at h1
  omega

/-- The start of a contract creation keeps the total: the value moves from the creator to the
new address.  The two are different, because the creator has a nonzero nonce and the creation
goes on only when the account at the new address has nonce zero. -/
theorem totalEth_sendEthCreate {σ : AccountMap} {a s : AccountAddress} {v : UInt256}
    (hnonce : ∀ ac, σ.get? s = some ac → ac.nonce ≠ ⟨0⟩)
    (hF : ∀ ac, σ.get? a = some ac → ac.code = ByteArray.empty ∧ ac.nonce = ⟨0⟩)
    (hv : v.toNat ≤ balOf σ s) (htotal : totalEth σ < UInt256.size) :
    totalEth (sendEthCreate a s v true σ) = totalEth σ := by
  cases hs : σ.get? s with
  | none => rw [sendEthCreate_true_get?_none a s v σ hs]
  | some ac =>
    have hsa : s ≠ a := fun h => by
      subst h
      exact hnonce ac hs (hF ac hs).2
    rw [sendEthCreate_true_get?_some a s v σ ac hs]
    refine totalEth_eq_of_transfer hsa v.toNat hv ?_ ?_ ?_
    · rw [balOf_insert_ne _ _ hsa, balOf_insert_self, balOf_of_get?_some hs]
      exact usub_toNat (by rw [← balOf_of_get?_some hs]; exact hv)
    · rw [balOf_insert_self]
      show (v + (σ.getD a default).balance).toNat = _
      have hlt := balOf_add_lt_of_total htotal hv (Ne.symm hsa)
      unfold balOf at hlt ⊢
      rw [uadd_toNat, Nat.mod_eq_of_lt (by omega)]
      omega
    · intro z hzs hza
      rw [balOf_insert_ne _ _ hza, balOf_insert_ne _ _ hzs]

/-! ## The induction -/

/-- Message calls at depth `k` or deeper do not create ether. -/
def SupplyΘ (k : ℕ) : Prop :=
  ∀ (fork : Fork) (σ σ₀ : AccountMap) (A : Substate) (s o r : AccountAddress) (c : ToExecute)
    (g p v v' : UInt256) (d : ByteArray) (e : Fin 1025) (H : BlockHeader)
    (blobVersionedHashes : List ByteArray) (blocks : ProcessedBlocks) (w : Bool)
    (σ' : AccountMap) (g' : UInt256) (A' : Substate) (z : Bool) (out : ByteArray),
    k ≤ e.val → v.toNat ≤ balOf σ s → totalEth σ < UInt256.size →
    Θ fork σ σ₀ A s o r c g p v v' d e H blobVersionedHashes blocks w = (σ', g', A', z, out) →
    totalEth σ' ≤ totalEth σ

/-- Contract creations at depth `k` or deeper, by a creator whose nonce is not zero, do not
create ether. -/
def SupplyΛ (k : ℕ) : Prop :=
  ∀ (fork : Fork) (σ σ₀ : AccountMap) (A : Substate) (s o : AccountAddress)
    (g p v : UInt256) (i : ByteArray) (e : Fin 1025) (ζ : Option ByteArray) (H : BlockHeader)
    (blobVersionedHashes : List ByteArray) (blocks : ProcessedBlocks) (w : Bool)
    (a : AccountAddress) (σ' : AccountMap) (g' : UInt256) (A' : Substate) (z : Bool)
    (out : ByteArray),
    k ≤ e.val → (∀ ac, σ.get? s = some ac → ac.nonce ≠ ⟨0⟩) → v.toNat ≤ balOf σ s →
    totalEth σ < UInt256.size →
    Lambda fork σ σ₀ A s o g p v i e ζ H blobVersionedHashes blocks w =
      (a, σ', g', A', z, out) →
    totalEth σ' ≤ totalEth σ

theorem SupplyΘ.mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (hs : SupplyΘ k₁) : SupplyΘ k₂ :=
  fun fork σ σ₀ A s o r c g p v v' d e H bvh blocks w σ' g' A' z out he =>
    hs fork σ σ₀ A s o r c g p v v' d e H bvh blocks w σ' g' A' z out (Nat.le_trans h he)

theorem SupplyΛ.mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (hs : SupplyΛ k₁) : SupplyΛ k₂ :=
  fun fork σ σ₀ A s o g p v i e ζ H bvh blocks w a σ' g' A' z out he =>
    hs fork σ σ₀ A s o g p v i e ζ H bvh blocks w a σ' g' A' z out (Nat.le_trans h he)

/-- One step of a run of code at depth `e` does not raise the total, if the calls and creations
one level deeper do not. -/
theorem supply_of_act {c : AccountAddress} {e : ℕ} {H : BlockHeader} {σ σ' : AccountMap}
    (hΘ : SupplyΘ (e + 1)) (hΛ : SupplyΛ (e + 1)) (h : Act fork c e H σ σ')
    (htotal : totalEth σ < UInt256.size) : totalEth σ' ≤ totalEth σ := by
  cases h with
  | store hle => exact totalEth_insert_le hle
  | @transfer r v hv =>
    exact le_of_eq (totalEth_sendEth hv fun hrs => balOf_add_lt_of_total htotal hv hrs)
  | @fresh r old new new' hr hc hnew hnew' =>
    have hcr : c ≠ r := fun h => by
      subst h
      rw [hr] at hc
      cases hc
    have hbc := balOf_of_get?_some hc
    refine le_of_eq (totalEth_eq_of_transfer hcr old.balance.toNat (le_of_eq hbc.symm) ?_ ?_ ?_)
    · rw [balOf_insert_self, hnew', hbc]
      show (0 : ℕ) = _
      omega
    · rw [balOf_insert_ne _ _ (Ne.symm hcr), balOf_insert_self, hnew, balOf_of_get?_none hr]
      omega
    · intro z hzc hzr
      rw [balOf_insert_ne _ _ hzc, balOf_insert_ne _ _ hzr]
  | @call σ₀ _ A A' s o r t g g' p v v' d out e' bvh blocks w z he hsize hv hkind hΘeq =>
    exact hΘ fork σ σ₀ A s o r _ g p v v' d e' H bvh blocks w σ' g' A' z out
      (le_of_eq he.symm) hv htotal hΘeq
  | @create σ₀ _ A A' o a g g' p v i out e' ζ bvh blocks w z he hv hnonce hΛeq =>
    have hbal : ({ (σ.get? c).getD default with
        nonce := ((σ.get? c).getD default).nonce + ⟨1⟩ } : Account).balance.toNat =
        balOf σ c := by
      show ((σ.get? c).getD default).balance.toNat = _
      rw [get?_getD]
      rfl
    have hstar := totalEth_insert_eq hbal
    have hle := hΛ fork _ σ₀ A c o g p v i e' ζ H bvh blocks w a σ' g' A' z out
      (le_of_eq he.symm)
      (by
        intro ac hac
        rw [get?_insert_self] at hac
        cases hac
        exact nonce_succ_ne_zero hnonce)
      (by rw [balOf_insert_self, hbal]; exact hv)
      (by rw [hstar]; exact htotal) hΛeq
    rw [hstar] at hle
    exact hle

/-- A run of code at depth `e` does not raise the total, if the calls and creations one level
deeper do not. -/
theorem supply_of_acts {c : AccountAddress} {e : ℕ} {H : BlockHeader} {σ σ' : AccountMap}
    (hΘ : SupplyΘ (e + 1)) (hΛ : SupplyΛ (e + 1)) (h : Acts fork c e H σ σ')
    (htotal : totalEth σ < UInt256.size) : totalEth σ' ≤ totalEth σ := by
  induction h with
  | refl => exact le_refl _
  | tail _ hstep ih =>
    exact le_trans (supply_of_act hΘ hΛ hstep (lt_of_le_of_lt ih htotal)) ih

theorem supply_all : ∀ k, SupplyΘ (1025 - k) ∧ SupplyΛ (1025 - k) := by
  intro k
  induction k with
  | zero =>
    constructor
    · intro fork σ σ₀ A s o r c g p v v' d e H bvh blocks w σ' g' A' z out he
      have := e.isLt
      omega
    · intro fork σ σ₀ A s o g p v i e ζ H bvh blocks w a σ' g' A' z out he
      have := e.isLt
      omega
  | succ k ih =>
    constructor
    · intro fork σ σ₀ A s o r c g p v v' d e H bvh blocks w σ' g' A' z out he hv htotal hΘ
      by_cases hdeep : 1025 - k ≤ e.val
      · exact ih.1 fork σ σ₀ A s o r c g p v v' d e H bvh blocks w σ' g' A' z out hdeep hv
          htotal hΘ
      · have hΘ' : SupplyΘ (e.val + 1) := ih.1.mono (by omega)
        have hΛ' : SupplyΛ (e.val + 1) := ih.2.mono (by omega)
        have hsend : totalEth (sendEth r s v true σ) = totalEth σ :=
          totalEth_sendEth hv fun hrs => balOf_add_lt_of_total htotal hv hrs
        rcases Theta_result hΘ with rfl | rfl | ⟨code, g'', A'', out', hXi⟩
        · exact le_refl _
        · exact le_of_eq hsend
        · have hacts : Acts fork r e.val H (sendEth r s v true σ) σ' := acts_of_Xi hXi
          exact le_trans (supply_of_acts hΘ' hΛ' hacts (by rw [hsend]; exact htotal))
            (le_of_eq hsend)
    · intro fork σ σ₀ A s o g p v i e ζ H bvh blocks w a σ' g' A' z out he hnonce hv htotal hΛ
      by_cases hdeep : 1025 - k ≤ e.val
      · exact ih.2 fork σ σ₀ A s o g p v i e ζ H bvh blocks w a σ' g' A' z out hdeep hnonce hv
          htotal hΛ
      · have hΘ' : SupplyΘ (e.val + 1) := ih.1.mono (by omega)
        have hΛ' : SupplyΛ (e.val + 1) := ih.2.mono (by omega)
        rcases Lambda_result hΛ with rfl | ⟨code, AStar, σ'', g'', A'', ret, hXi, hF, rfl⟩
        · exact le_refl _
        · have hstart := totalEth_sendEthCreate hnonce hF hv htotal
          have hacts : Acts fork a e.val H (sendEthCreate a s v true σ) σ'' := acts_of_Xi hXi
          have h2 := supply_of_acts hΘ' hΛ' hacts (by rw [hstart]; exact htotal)
          have h1 : totalEth (σ''.insert a { σ''.getD a default with code := ret }) =
              totalEth σ'' := totalEth_insert_eq rfl
          rw [h1]
          exact le_trans h2 (le_of_eq hstart)

/-- **Message calls do not create ether.** -/
theorem ethConserved : EthConserved := by
  intro fork σ σ₀ A s o r c g p v v' d e H bvh blocks w σ' g' A' z out hv htotal hΘ
  have h := (supply_all 1025).1
  exact h fork σ σ₀ A s o r c g p v v' d e H bvh blocks w σ' g' A' z out (Nat.zero_le _) hv
    htotal hΘ

end CallDepth
