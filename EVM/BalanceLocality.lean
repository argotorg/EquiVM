import EVM.Supply

/-!
# Locality with balances

`balanceLocality : BalanceLocality`: a message call at depth `e` that is not sent to the account
`a` returns the initial account map, or changes `a` only through `Change` steps after the value
transfer:

* a change that keeps the nonce, code and storage of `a` and does not lower its balance;
* any change, when `a` holds no code;
* a value transfer that the sender can afford, from another account or of value zero;
* a complete message call to `a`, at depth `e + 1` or deeper, in the same block, from another
  account that can afford the value.

The proof is by induction on the call depth, together with a statement for contract creation.
A run of code in an account other than `a` changes the account map through `Act` steps
(`EVM.Frame`), and each of them is one of the changes above, or a nested call or creation.  The
total balance stays at most `T` along the run, because message calls do not create ether
(`EVM.Supply`).
-/

namespace CallDepth

open Ethereum Ethereum.EVM Ethereum.EVM.DepthLocality Reasoning.Theory

attribute [-simp] Std.ExtTreeMap.get?_eq_getElem?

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
value and the total balance is at most `T < 2^256`.  Proved by `balanceLocality`. -/
def BalanceLocality : Prop :=
  ∀ (a : AccountAddress) (H : BlockHeader) (T : ℕ), T < UInt256.size →
    ∀ (fork : Fork) (σ σ₀ : AccountMap) (A : Substate) (s o r : AccountAddress) (c : ToExecute)
      (g p v v' : UInt256) (d : ByteArray) (e : Fin 1025) (blobVersionedHashes : List ByteArray)
      (blocks : ProcessedBlocks) (w : Bool) (σ' : AccountMap) (g' : UInt256) (A' : Substate)
      (z : Bool) (out : ByteArray),
      r ≠ a → totalEth σ ≤ T → v.toNat ≤ balOf σ s →
      Θ fork σ σ₀ A s o r c g p v v' d e H blobVersionedHashes blocks w = (σ', g', A', z, out) →
      σ' = σ ∨ Changes a H T (e.val + 1) (sendEth r s v true σ) σ'

variable {fork : Fork} {acc : AccountAddress} {H : BlockHeader} {T : ℕ}

/-- A larger minimum depth is a stronger statement. -/
theorem Change.mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) {σ σ' : AccountMap}
    (hc : Change acc H T d₂ σ σ') : Change acc H T d₁ σ σ' := by
  cases hc with
  | unchanged hu => exact .unchanged hu
  | codeless h0 => exact .codeless h0
  | credit hs hv htot => exact .credit hs hv htot
  | own hd hsize hs hv htot hΘ => exact .own (Nat.le_trans h hd) hsize hs hv htot hΘ

/-- A larger minimum depth is a stronger statement. -/
theorem Changes.mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) {σ σ' : AccountMap}
    (hc : Changes acc H T d₂ σ σ') : Changes acc H T d₁ σ σ' :=
  Relation.ReflTransGen.mono (fun _ _ => Change.mono h) hc

/-- The start of a contract creation does not change an account that is neither the creator nor
the new address. -/
theorem unchanged_sendEthCreate {σ : AccountMap} {a s : AccountAddress} (v : UInt256)
    (ha : acc ≠ a) (hs : acc ≠ s) : unchanged acc σ (sendEthCreate a s v true σ) := by
  cases hget : σ.get? s with
  | none =>
    rw [sendEthCreate_true_get?_none a s v σ hget]
    exact unchanged_rfl acc σ
  | some ac =>
    rw [sendEthCreate_true_get?_some a s v σ ac hget]
    exact unchanged_trans acc σ _ _
      (unchanged_insert_of_different_core acc s σ _ hs)
      (unchanged_insert_of_different_core acc a _ _ ha)

/-- Message calls at depth `k` or deeper that are not sent to `acc` change it only through
`Change` steps. -/
def LocΘ (acc : AccountAddress) (H : BlockHeader) (T : ℕ) (k : ℕ) : Prop :=
  ∀ (fork : Fork) (σ σ₀ : AccountMap) (A : Substate) (s o r : AccountAddress) (c : ToExecute)
    (g p v v' : UInt256) (d : ByteArray) (e : Fin 1025) (blobVersionedHashes : List ByteArray)
    (blocks : ProcessedBlocks) (w : Bool) (σ' : AccountMap) (g' : UInt256) (A' : Substate)
    (z : Bool) (out : ByteArray),
    k ≤ e.val → r ≠ acc → totalEth σ ≤ T → v.toNat ≤ balOf σ s →
    Θ fork σ σ₀ A s o r c g p v v' d e H blobVersionedHashes blocks w = (σ', g', A', z, out) →
    σ' = σ ∨ Changes acc H T (e.val + 1) (sendEth r s v true σ) σ'

/-- Contract creations at depth `k` or deeper, by a creator other than `acc` whose nonce is not
zero, change `acc` only through `Change` steps. -/
def LocΛ (acc : AccountAddress) (H : BlockHeader) (T : ℕ) (k : ℕ) : Prop :=
  ∀ (fork : Fork) (σ σ₀ : AccountMap) (A : Substate) (s o : AccountAddress)
    (g p v : UInt256) (i : ByteArray) (e : Fin 1025) (ζ : Option ByteArray)
    (blobVersionedHashes : List ByteArray) (blocks : ProcessedBlocks) (w : Bool)
    (a : AccountAddress) (σ' : AccountMap) (g' : UInt256) (A' : Substate) (z : Bool)
    (out : ByteArray),
    k ≤ e.val → s ≠ acc → (∀ ac, σ.get? s = some ac → ac.nonce ≠ ⟨0⟩) → totalEth σ ≤ T →
    v.toNat ≤ balOf σ s →
    Lambda fork σ σ₀ A s o g p v i e ζ H blobVersionedHashes blocks w =
      (a, σ', g', A', z, out) →
    Changes acc H T (e.val + 1) σ σ'

theorem LocΘ.mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (hl : LocΘ acc H T k₁) : LocΘ acc H T k₂ :=
  fun fork σ σ₀ A s o r c g p v v' d e bvh blocks w σ' g' A' z out he =>
    hl fork σ σ₀ A s o r c g p v v' d e bvh blocks w σ' g' A' z out (Nat.le_trans h he)

theorem LocΛ.mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (hl : LocΛ acc H T k₁) : LocΛ acc H T k₂ :=
  fun fork σ σ₀ A s o g p v i e ζ bvh blocks w a σ' g' A' z out he =>
    hl fork σ σ₀ A s o g p v i e ζ bvh blocks w a σ' g' A' z out (Nat.le_trans h he)

/-- One step of a run of code at depth `e`, in an account other than `acc`. -/
theorem changes_of_act {c : AccountAddress} {e : ℕ} {σ σ' : AccountMap}
    (hc : c ≠ acc) (hΘ : LocΘ acc H T (e + 1)) (hΛ : LocΛ acc H T (e + 1))
    (h : Act fork c e H σ σ') (htot : totalEth σ ≤ T) :
    Changes acc H T (e + 1) σ σ' := by
  cases h with
  | @store new hle =>
    exact Relation.ReflTransGen.single
      (.unchanged (unchanged_insert_of_different_core acc c σ new (Ne.symm hc)))
  | @transfer r v hv =>
    exact Relation.ReflTransGen.single (.credit (Or.inl hc) hv htot)
  | @fresh r old new new' hr hcget hnew hnew' =>
    have h1 : unchanged acc σ (σ.insert r new) := by
      by_cases har : acc = r
      · subst har
        exact unchanged.null hr
      · exact unchanged_insert_of_different_core acc r σ new har
    exact Relation.ReflTransGen.single
      (.unchanged (unchanged_trans acc σ _ _ h1
        (unchanged_insert_of_different_core acc c _ new' (Ne.symm hc))))
  | @call σ₀ _ A A' s o r t g g' p v v' d out e' bvh blocks w z he hsize hv hkind hΘeq =>
    -- the call is sent to `acc`: `acc` runs its own code
    by_cases hr : r = acc
    · rcases hkind with ⟨hs, hrt, hvv⟩ | ⟨hrc, -⟩
      · subst hs hrt hvv hr
        exact Relation.ReflTransGen.single
          (.own (le_of_eq he.symm) hsize hc hv htot hΘeq)
      · exact absurd (hrc.symm.trans hr) hc
    · -- the call is sent to another account
      have hcredit : s ≠ acc ∨ v = ⟨0⟩ := by
        rcases hkind with ⟨hs, -, -⟩ | ⟨-, hs | hzero⟩
        · exact Or.inl (hs ▸ hc)
        · exact Or.inl (hs ▸ hc)
        · exact Or.inr hzero
      rcases hΘ fork σ σ₀ A s o r _ g p v v' d e' bvh blocks w σ' g' A' z out
          (le_of_eq he.symm) hr htot hv hΘeq with rfl | hch
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (.credit hcredit hv htot)
          (Changes.mono (by omega) hch)
  | @create σ₀ _ A A' o a g g' p v i out e' ζ bvh blocks w z he hv hnonce hΛeq =>
    have hbal : ({ (σ.get? c).getD default with
        nonce := ((σ.get? c).getD default).nonce + ⟨1⟩ } : Account).balance.toNat =
        balOf σ c := by
      show ((σ.get? c).getD default).balance.toNat = _
      rw [get?_getD]
      rfl
    have hstar := totalEth_insert_eq hbal
    have hch := hΛ fork _ σ₀ A c o g p v i e' ζ bvh blocks w a σ' g' A' z out
      (le_of_eq he.symm) hc
      (by
        intro ac hac
        rw [get?_insert_self] at hac
        cases hac
        exact nonce_succ_ne_zero hnonce)
      (by rw [hstar]; exact htot)
      (by rw [balOf_insert_self, hbal]; exact hv) hΛeq
    exact Relation.ReflTransGen.head
      (.unchanged (unchanged_insert_of_different_core acc c σ _ (Ne.symm hc)))
      (Changes.mono (by omega) hch)

/-- A run of code at depth `e`, in an account other than `acc`. -/
theorem changes_of_acts (hT : T < UInt256.size) {c : AccountAddress} {e : ℕ}
    {σ σ' : AccountMap} (hc : c ≠ acc) (hΘ : LocΘ acc H T (e + 1))
    (hΛ : LocΛ acc H T (e + 1)) (h : Acts fork c e H σ σ') (htot : totalEth σ ≤ T) :
    Changes acc H T (e + 1) σ σ' := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail σ₁ σ₂ hpre hstep ih =>
    have htot₁ : totalEth σ₁ ≤ T :=
      le_trans
        (supply_of_acts ((supply_all 1025).1.mono (Nat.zero_le _))
          ((supply_all 1025).2.mono (Nat.zero_le _)) hpre (lt_of_le_of_lt htot hT))
        htot
    exact Relation.ReflTransGen.trans ih (changes_of_act hc hΘ hΛ hstep htot₁)

theorem loc_all (hT : T < UInt256.size) :
    ∀ k, LocΘ acc H T (1025 - k) ∧ LocΛ acc H T (1025 - k) := by
  intro k
  induction k with
  | zero =>
    constructor
    · intro fork σ σ₀ A s o r c g p v v' d e bvh blocks w σ' g' A' z out he
      have := e.isLt
      omega
    · intro fork σ σ₀ A s o g p v i e ζ bvh blocks w a σ' g' A' z out he
      have := e.isLt
      omega
  | succ k ih =>
    constructor
    · intro fork σ σ₀ A s o r c g p v v' d e bvh blocks w σ' g' A' z out he hr htot hv hΘeq
      by_cases hdeep : 1025 - k ≤ e.val
      · exact ih.1 fork σ σ₀ A s o r c g p v v' d e bvh blocks w σ' g' A' z out hdeep hr htot
          hv hΘeq
      · have hΘ' : LocΘ acc H T (e.val + 1) := ih.1.mono (by omega)
        have hΛ' : LocΛ acc H T (e.val + 1) := ih.2.mono (by omega)
        have htotlt : totalEth σ < UInt256.size := lt_of_le_of_lt htot hT
        have hsend : totalEth (sendEth r s v true σ) = totalEth σ :=
          totalEth_sendEth hv fun hrs => balOf_add_lt_of_total htotlt hv hrs
        rcases Theta_result hΘeq with rfl | rfl | ⟨code, g'', A'', out', hXi⟩
        · exact Or.inl rfl
        · exact Or.inr Relation.ReflTransGen.refl
        · have hacts : Acts fork r e.val H (sendEth r s v true σ) σ' := acts_of_Xi hXi
          exact Or.inr (changes_of_acts hT hr hΘ' hΛ' hacts (by rw [hsend]; exact htot))
    · intro fork σ σ₀ A s o g p v i e ζ bvh blocks w a σ' g' A' z out he hs hnonce htot hv
        hΛeq
      by_cases hdeep : 1025 - k ≤ e.val
      · exact ih.2 fork σ σ₀ A s o g p v i e ζ bvh blocks w a σ' g' A' z out hdeep hs hnonce
          htot hv hΛeq
      · have hΘ' : LocΘ acc H T (e.val + 1) := ih.1.mono (by omega)
        have hΛ' : LocΛ acc H T (e.val + 1) := ih.2.mono (by omega)
        have htotlt : totalEth σ < UInt256.size := lt_of_le_of_lt htot hT
        rcases Lambda_result hΛeq with rfl | ⟨code, AStar, σ'', g'', A'', ret, hXi, hF, rfl⟩
        · exact Relation.ReflTransGen.refl
        · by_cases ha : a = acc
          · -- the new address is `acc`: the creation goes on only when `acc` holds no code
            subst ha
            refine Relation.ReflTransGen.single (.codeless ?_)
            cases hget : σ.get? a with
            | none =>
              rw [getD_eq_of_get?_none hget]
              rfl
            | some ac =>
              rw [getD_eq_of_get?_some hget, (hF ac hget).1]
              rfl
          · have hstart := totalEth_sendEthCreate hnonce hF hv htotlt
            have hacts : Acts fork a e.val H (sendEthCreate a s v true σ) σ'' :=
              acts_of_Xi hXi
            have h2 := changes_of_acts hT ha hΘ' hΛ' hacts (by rw [hstart]; exact htot)
            exact (Relation.ReflTransGen.head
              (.unchanged (unchanged_sendEthCreate v (Ne.symm ha) (Ne.symm hs))) h2).tail
              (.unchanged (unchanged_insert_of_different_core acc a σ'' _ (Ne.symm ha)))

/-- **Locality with balances.** -/
theorem balanceLocality : BalanceLocality := by
  intro a H T hT fork σ σ₀ A s o r c g p v v' d e bvh blocks w σ' g' A' z out hr htot hv hΘ
  exact (loc_all hT 1025).1 fork σ σ₀ A s o r c g p v v' d e bvh blocks w σ' g' A' z out
    (Nat.zero_le _) hr htot hv hΘ

end CallDepth
