import Proofs.CallDepth.Invariant
import EVM.BalanceLocality

/-!
# Invariants that read the balance

The induction on the call depth for invariants that read the balance of the account as well as
its storage (`HoldsB`, `CallsKeep`, `calls_keep`).  `calls_keep` takes locality with balances as
a hypothesis (`BalanceLocality`), which `EVM.BalanceLocality` proves (`balanceLocality`).
-/

namespace CallDepth

open Ethereum Ethereum.EVM Stele Reasoning.Theory
open scoped BigOperators

attribute [-simp] Std.ExtTreeMap.get?_eq_getElem?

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
it is proved in `EVM.BalanceLocality` (`balanceLocality`). -/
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
