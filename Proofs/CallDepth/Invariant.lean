import Proofs.CallDepth.AccountLocality
import Ethereum.Theory.StaticStorage
import Stele.Refine

/-!
# Contract invariants by induction on the call depth

A contract invariant is a property `P` of the storage of the account `a` that holds the contract's
code.  This file reduces "every message call preserves `P`" to "every run of the contract's own
code preserves `P`, provided the calls it makes do":

* `Holds a code P σ`: in the account map `σ`, the account `a` has code `code` and its storage
  satisfies `P`;
* `CallsPreserve a code P depth`: every message call at depth `depth` or deeper preserves
  `Holds`, whoever it is sent to and whatever code the recipient holds, under every fork;
* `calls_preserve`: `CallsPreserve a code P 0`, given that a run of `code` in the account `a` at
  depth `e` preserves `Holds` whenever `CallsPreserve a code P (e + 1)` (`OwnCodePreserves`);
* `calls_preserve_of_refinement`: the same, with the run of the code replaced by a run of the Stele
  specification it refines.

`calls_preserve_all` and `calls_preserve_all_of_refinement` are the same for a family of
properties `P i`: a run of the code preserves each member, provided the calls it makes preserve
every member.  A contract that breaks an invariant while it calls other code, and restores it
afterwards, needs this: what holds during the call is another member of the family.

The induction is on the call depth.  A call at depth `e` that is not sent to `a` changes the
storage of `a` only through runs of the code of `a` at depth `e + 1` or deeper
(`Proofs.CallDepth.AccountLocality`).  A call sent to `a` runs `code`, which refines the
specification, and the calls the specification makes are at depth `e + 1`.
-/

namespace CallDepth

open Ethereum Ethereum.EVM Stele

variable {fork : Fork}

attribute [-simp] Std.ExtTreeMap.get?_eq_getElem?

/-- In `σ`, the account `a` has code `code` and its storage satisfies `P`. -/
def Holds (a : AccountAddress) (code : ByteArray) (P : Storage → Prop) (σ : AccountMap) : Prop :=
  (σ.getD a default).code = code ∧ P (σ.getD a default).storage

/-- `Holds` only reads the code and the storage of `a`. -/
theorem Holds.congr {a : AccountAddress} {code : ByteArray} {P : Storage → Prop}
    {σ σ' : AccountMap} (h : Holds a code P σ)
    (hcode : (σ.getD a default).code = (σ'.getD a default).code)
    (hstorage : (σ.getD a default).storage = (σ'.getD a default).storage) :
    Holds a code P σ' :=
  ⟨hcode ▸ h.1, hstorage ▸ h.2⟩

theorem Holds.of_storageEq_codeEq {a : AccountAddress} {code : ByteArray} {P : Storage → Prop}
    {σ σ' : AccountMap} (h : Holds a code P σ)
    (hstorage : accountStorageStateEq σ σ') (hcode : accountCodeStateEq σ σ') :
    Holds a code P σ' :=
  h.congr (hcode a) (hstorage a).1

/-- Every message call at depth `depth` or deeper preserves `Holds`.  The call runs the code of
its recipient `r`.  When the recipient is `a` itself, the calldata is shorter than `2^256`
bytes (this is the case for every call the EVM makes). -/
def CallsPreserve (a : AccountAddress) (code : ByteArray) (P : Storage → Prop)
    (depth : ℕ) : Prop :=
  ∀ (fork : Fork) (σ σ₀ : AccountMap) (A : Substate) (s o r : AccountAddress) (g p v v' : UInt256)
    (d : ByteArray) (e : Fin 1025) (H : BlockHeader) (blobVersionedHashes : List ByteArray)
    (blocks : ProcessedBlocks) (w : Bool) (σ' : AccountMap) (g' : UInt256) (A' : Substate)
    (z : Bool) (out : ByteArray),
    depth ≤ e.val →
    (r = a → d.size < UInt256.size) →
    Holds a code P σ →
    Θ fork σ σ₀ A s o r (toExecute fork σ r) g p v v' d e H blobVersionedHashes blocks w =
      (σ', g', A', z, out) →
    Holds a code P σ'

theorem CallsPreserve.mono {a : AccountAddress} {code : ByteArray} {P : Storage → Prop}
    {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (hc : CallsPreserve a code P d₁) :
    CallsPreserve a code P d₂ :=
  fun fork σ σ₀ A s o r g p v v' d e H bvh blocks w σ' g' A' z out he =>
    hc fork σ σ₀ A s o r g p v v' d e H bvh blocks w σ' g' A' z out (Nat.le_trans h he)

/-- A run of `code` in the account `a` preserves `Holds`, provided the calls one level deeper
do.  This is what a proof about one contract has to provide. -/
def OwnCodePreserves (a : AccountAddress) (code : ByteArray)
    (P : Storage → Prop) : Prop :=
  ∀ (fork : Fork) (σ σ₀ : AccountMap) (g : UInt256) (A : Substate) (I : ExecutionEnv)
    (σ' : AccountMap) (g' : UInt256) (A' : Substate) (out : ByteArray),
    I.code = code →
    I.codeOwner = a →
    I.calldata.size < UInt256.size →
    Holds a code P σ →
    CallsPreserve a code P (I.depth.val + 1) →
    Ξ fork σ σ₀ g A I = .ok (.success (σ', g', A') out) →
    Holds a code P σ'

section Locality

variable {a : AccountAddress} {code : ByteArray} {P : Storage → Prop}

theorem getD_eq_of_get?_none {σ : AccountMap} {x : AccountAddress} (h : σ.get? x = none) :
    σ.getD x default = default := by
  simp [Std.ExtTreeMap.getD_eq_getD_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?, h]

theorem getD_eq_of_get?_some {σ : AccountMap} {x : AccountAddress} {acc : Account}
    (h : σ.get? x = some acc) : σ.getD x default = acc := by
  simp [Std.ExtTreeMap.getD_eq_getD_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?, h]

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

/-- `Holds` is preserved along a sequence of changes of `a`, if it is preserved by the runs of the
code of `a` in it. -/
theorem holds_of_changes (hcode : code.size ≠ 0) {dmin : ℕ}
    (hown : ∀ (σ σ₀ σ' : AccountMap) (A A' : Substate) (s o : AccountAddress)
      (g g' p v v' : UInt256) (d o' : ByteArray) (e : Fin 1025) (H : BlockHeader)
      (blobVersionedHashes : List ByteArray) (blocks : ProcessedBlocks) (w z : Bool) (fork : Fork),
      dmin ≤ e.val → d.size < UInt256.size → Holds a code P σ →
      Θ fork σ σ₀ A s o a (toExecute fork σ a) g p v v' d e H blobVersionedHashes blocks w =
        (σ', g', A', z, o') →
      Holds a code P σ')
    {σ σ' : AccountMap} (hσ : Holds a code P σ)
    (h : DepthLocality.account_changes_consistent dmin a σ σ') : Holds a code P σ' := by
  induction h with
  | refl => exact hσ
  | @tail σ₁ σ₂ _ hstep ih =>
    have hσ₁ : Holds a code P σ₁ := ih
    cases hstep with
    | unchanged hu =>
      cases hu with
      | null hnone =>
        exfalso; apply hcode
        rw [← hσ₁.1, getD_eq_of_get?_none hnone]; rfl
      | empty acc hsome _ hsize _ =>
        exfalso; apply hcode
        rw [← hσ₁.1, getD_eq_of_get?_some hsome]; exact hsize
      | present acc acc' hsome hsome' _ hc hs _ _ =>
        refine hσ₁.congr ?_ ?_
        · rw [getD_eq_of_get?_some hsome, getD_eq_of_get?_some hsome']; exact hc
        · rw [getD_eq_of_get?_some hsome, getD_eq_of_get?_some hsome']; exact hs
    | init_dead hdead =>
      exfalso; apply hcode
      unfold account_dead at hdead
      cases hget : σ₁.get? a with
      | none => rw [← hσ₁.1, getD_eq_of_get?_none hget]; rfl
      | some acc =>
        rw [hget] at hdead
        rw [← hσ₁.1, getD_eq_of_get?_some hget]; exact hdead.2.1
    | call_prelude =>
      exact hσ₁.of_storageEq_codeEq (sendEth_accountStorageStateEq _ _ _ _ _)
        (sendEth_accountCodeStateEq _ _ _ _ _)
    | create_prelude =>
      rename_i a' s v z
      have h := sendEthCreate_code_storage a' s v z σ₁ a
      exact hσ₁.congr h.1.symm h.2.symm
    | by_own_code_from_start hd hsize hΘ =>
      exact hown _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hsize hσ₁ hΘ

end Locality

section Induction

variable {a : AccountAddress} {code : ByteArray} {P : Storage → Prop}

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
theorem delegatedCode_of_size_ne (hcode23 : code.size ≠ 23) (σ : AccountMap) :
    delegatedCode fork σ code = code := by
  unfold delegatedCode delegationTarget?
  simp [hcode23]

/-- What a call to `a` runs: a precompiled contract, or `code`. -/
theorem toExecute_of_holds (hcode0 : code.size ≠ 0) (hcode23 : code.size ≠ 23)
    {σ : AccountMap} (hσ : Holds a code P σ) :
    toExecute fork σ a = .Precompiled a ∨ toExecute fork σ a = .Code code := by
  unfold toExecute
  by_cases hpre : a ∈ π fork
  · left; simp [hpre]
  · right
    cases hget : σ.get? a with
    | none =>
      exfalso; apply hcode0
      rw [← hσ.1, getD_eq_of_get?_none hget]; rfl
    | some acc =>
      have hacc : acc.code = code := by rw [← hσ.1, getD_eq_of_get?_some hget]
      simp [hpre, hacc, delegatedCode_of_size_ne hcode23]
      rfl

/-- A call to `a` preserves `Holds`, if the run of `code` it starts does. -/
theorem own_call_preserves_of_run (hcode0 : code.size ≠ 0) (hcode23 : code.size ≠ 23)
    {σ σ₀ σ' : AccountMap} {A A' : Substate} {s o : AccountAddress} {g g' p v v' : UInt256}
    {d out : ByteArray} {e : Fin 1025} {H : BlockHeader} {blobVersionedHashes : List ByteArray}
    {blocks : ProcessedBlocks} {w z : Bool}
    (hexec : ∀ (σ₁ σ'' : AccountMap) (g'' : UInt256) (A'' : Substate) (outs : ByteArray)
      (I : ExecutionEnv), I.code = code → I.codeOwner = a → I.calldata = d → I.depth = e →
      Holds a code P σ₁ → Ξ fork σ₁ σ₀ g A I = .ok (.success (σ'', g'', A'') outs) →
      Holds a code P σ'')
    (hσ : Holds a code P σ)
    (hΘ : Θ fork σ σ₀ A s o a (toExecute fork σ a) g p v v' d e H blobVersionedHashes blocks w =
      (σ', g', A', z, out)) :
    Holds a code P σ' := by
  rcases toExecute_of_holds (fork := fork) hcode0 hcode23 hσ with hpre | hrun
  · rw [hpre] at hΘ
    exact hσ.of_storageEq_codeEq (accountStorageStateEq_of_precompiled_Theta hΘ)
      (accountCodeStateEq_of_precompiled_Theta hΘ)
  · rw [hrun] at hΘ
    have hσ'eq : σ' = (Θ fork σ σ₀ A s o a (.Code code) g p v v' d e H blobVersionedHashes
        blocks w).1 := by rw [hΘ]
    rw [hσ'eq, Theta_code_accountMap]
    have hσ₁ : Holds a code P (sendEth a s v true σ) :=
      hσ.of_storageEq_codeEq (sendEth_accountStorageStateEq _ _ _ _ _)
        (sendEth_accountCodeStateEq _ _ _ _ _)
    cases hΞ : Ξ fork (sendEth a s v true σ) σ₀ g A
        { codeOwner := a, sender := o, gasPrice := p.toNat, calldata := d,
          source := s, weiValue := v', depth := e, perm := w,
          code := code, header := H, blobVersionedHashes := blobVersionedHashes,
          blocks := blocks } with
    | error err => simpa [thetaXiAccountMap, thetaXiResult] using hσ
    | ok result =>
      cases result with
      | revert gr outr => simpa [thetaXiAccountMap, thetaXiResult] using hσ
      | success res outs =>
        rcases res with ⟨σ'', g'', A''⟩
        by_cases hempty : (σ'' == (∅ : AccountMap)) = true
        · simpa [thetaXiAccountMap, thetaXiResult, hempty] using hσ
        · have h'' : Holds a code P σ'' := hexec _ σ'' g'' A'' outs _ rfl rfl rfl rfl hσ₁ hΞ
          simpa [thetaXiAccountMap, thetaXiResult, hempty] using h''

/-- A call to `a` preserves `Holds`, if the run of `code` does and the calls one level deeper do. -/
theorem own_call_preserves (hcode0 : code.size ≠ 0) (hcode23 : code.size ≠ 23)
    (hown : OwnCodePreserves a code P)
    {σ σ₀ σ' : AccountMap} {A A' : Substate} {s o : AccountAddress} {g g' p v v' : UInt256}
    {d out : ByteArray} {e : Fin 1025} {H : BlockHeader} {blobVersionedHashes : List ByteArray}
    {blocks : ProcessedBlocks} {w z : Bool}
    (hrely : CallsPreserve a code P (e.val + 1))
    (hsize : d.size < UInt256.size) (hσ : Holds a code P σ)
    (hΘ : Θ fork σ σ₀ A s o a (toExecute fork σ a) g p v v' d e H blobVersionedHashes blocks w =
      (σ', g', A', z, out)) :
    Holds a code P σ' :=
  own_call_preserves_of_run hcode0 hcode23
    (fun σ₁ σ'' g'' A'' outs I hI ha hd he hσ₁ hΞ =>
      hown fork σ₁ σ₀ g A I σ'' g'' A'' outs hI ha (hd ▸ hsize) hσ₁ (he ▸ hrely) hΞ)
    hσ hΘ

/-- **Call-depth induction.**  If every run of `code` in the account `a` preserves `Holds`
whenever the calls one level deeper do, then every message call preserves `Holds`: whatever the
call is sent to, whatever it runs, at any depth.  `code` is not empty and is not an EIP-7702
delegation designator (`code.size ≠ 23`). -/
theorem calls_preserve (hcode0 : code.size ≠ 0) (hcode23 : code.size ≠ 23)
    (hown : OwnCodePreserves a code P) : CallsPreserve a code P 0 := by
  have key : ∀ k, CallsPreserve a code P (1025 - k) := by
    intro k
    induction k with
    | zero =>
      intro fork σ σ₀ A s o r g p v v' d e H bvh blocks w σ' g' A' z out he
      have := e.isLt
      omega
    | succ k ih =>
      intro fork σ σ₀ A s o r g p v v' d e H bvh blocks w σ' g' A' z out he hsize hσ hΘ
      by_cases hdeep : 1025 - k ≤ e.val
      · exact ih fork σ σ₀ A s o r g p v v' d e H bvh blocks w σ' g' A' z out hdeep hsize hσ hΘ
      · have hrely : CallsPreserve a code P (e.val + 1) := ih.mono (by omega)
        by_cases hr : r = a
        · subst hr
          exact own_call_preserves hcode0 hcode23 hown hrely (hsize rfl) hσ hΘ
        · have hch := DepthLocality.account_changes_consistent_weak_of_Theta
            (toExecute fork σ r) σ' g' A' z out e hΘ a (fun h => hr h.symm)
          refine holds_of_changes hcode0 ?_ hσ hch
          intro σ₁ σ₀₁ σ₁' A₁ A₁' s₁ o₁ g₁ g₁' p₁ v₁ v₁' d₁ o₁' e₁ H₁ bvh₁ blocks₁ w₁ z₁ fork₁
            hd hsz hσ₁ hΘ₁
          exact hrely fork₁ σ₁ σ₀₁ A₁ s₁ o₁ a g₁ p₁ v₁ v₁' d₁ e₁ H₁ bvh₁ blocks₁ w₁ σ₁' g₁' A₁'
            z₁ o₁' hd (fun _ => hsz) hσ₁ hΘ₁
  simpa using key 1025

/-- A run of the specification preserves `Holds`, provided the calls one level deeper do. -/
def SpecPreserves (cfg : Config) (contract : ContractDecl) (immutables : Store)
    (a : AccountAddress) (code : ByteArray) (P : Storage → Prop) : Prop :=
  ∀ (fork : Fork) (σ σ₀ : AccountMap) (g : UInt256) (A : Substate) (I : ExecutionEnv)
    (frame : Frame) (final : EVM.State) (ret : Option (List Value)) (rc : ReturnConvention),
    I.codeOwner = a →
    Holds a code P σ →
    CallsPreserve a code P (I.depth.val + 1) →
    steleExec fork cfg contract immutables σ σ₀ g A I (.returned frame final ret) rc →
    Holds a code P final.accountMap

/-- The code preserves `Holds` if the specification it refines does. -/
theorem ownCodePreserves_of_refinement {cfg : Config} {contract : ContractDecl}
    {immutables : Store}
    (hrefines : runtimeRefinement cfg code contract immutables)
    (hspec : SpecPreserves cfg contract immutables a code P) :
    OwnCodePreserves a code P := by
  intro fork σ σ₀ g A I σ' g' A' out hcode howner hsize hσ hrely hΞ
  obtain ⟨hrun⟩ := hrefines
  cases hrun fork (supportedForks_mem fork) σ σ₀ g A I hcode hsize with
  | execution hΞ' hstele hequiv =>
    obtain rfl := hΞ'.symm.trans hΞ
    cases hequiv with
    | success h1 h2 h3 _ =>
      cases h1
      subst h2 h3
      exact hspec fork σ σ₀ g A I _ _ _ _ howner hσ hrely hstele
    | revert h1 _ => cases h1
    | noMatch h1 _ => cases h1
    | decodingFailed h1 _ => cases h1
    | invalidHalt h1 _ => cases h1
    | staticHalt h1 _ => cases h1
  | outOfGas hΞ' => cases hΞ'.symm.trans hΞ

/-- **Every message call preserves the invariant**, if every run of the specification does
whenever the calls it makes do. -/
theorem calls_preserve_of_refinement {cfg : Config} {contract : ContractDecl}
    {immutables : Store} (hcode0 : code.size ≠ 0) (hcode23 : code.size ≠ 23)
    (hrefines : runtimeRefinement cfg code contract immutables)
    (hspec : SpecPreserves cfg contract immutables a code P) :
    CallsPreserve a code P 0 :=
  calls_preserve hcode0 hcode23 (ownCodePreserves_of_refinement hrefines hspec)

/-! ## A family of invariants -/

/-- `OwnCodePreserves` for a family of properties: a run of `code` in the account `a` preserves
each member, provided the calls one level deeper preserve every member. -/
def OwnCodePreservesAll {ι : Type} (a : AccountAddress) (code : ByteArray)
    (P : ι → Storage → Prop) : Prop :=
  ∀ (i : ι) (fork : Fork) (σ σ₀ : AccountMap) (g : UInt256) (A : Substate) (I : ExecutionEnv)
    (σ' : AccountMap) (g' : UInt256) (A' : Substate) (out : ByteArray),
    I.code = code →
    I.codeOwner = a →
    I.calldata.size < UInt256.size →
    Holds a code (P i) σ →
    (∀ j, CallsPreserve a code (P j) (I.depth.val + 1)) →
    Ξ fork σ σ₀ g A I = .ok (.success (σ', g', A') out) →
    Holds a code (P i) σ'

/-- **Call-depth induction for a family.**  If every run of `code` in the account `a` preserves
each member of the family whenever the calls one level deeper preserve every member, then every
message call preserves each member. -/
theorem calls_preserve_all {ι : Type} {P : ι → Storage → Prop}
    (hcode0 : code.size ≠ 0) (hcode23 : code.size ≠ 23)
    (hown : OwnCodePreservesAll a code P) (i : ι) : CallsPreserve a code (P i) 0 := by
  have key : ∀ k, ∀ i, CallsPreserve a code (P i) (1025 - k) := by
    intro k
    induction k with
    | zero =>
      intro i fork σ σ₀ A s o r g p v v' d e H bvh blocks w σ' g' A' z out he
      have := e.isLt
      omega
    | succ k ih =>
      intro i fork σ σ₀ A s o r g p v v' d e H bvh blocks w σ' g' A' z out he hsize hσ hΘ
      by_cases hdeep : 1025 - k ≤ e.val
      · exact ih i fork σ σ₀ A s o r g p v v' d e H bvh blocks w σ' g' A' z out hdeep hsize hσ hΘ
      · have hrely : ∀ j, CallsPreserve a code (P j) (e.val + 1) :=
          fun j => (ih j).mono (by omega)
        by_cases hr : r = a
        · subst hr
          exact own_call_preserves_of_run hcode0 hcode23
            (fun σ₁ σ'' g'' A'' outs I hI ha hd he hσ₁ hΞ =>
              hown i fork σ₁ σ₀ g A I σ'' g'' A'' outs hI ha (hd ▸ hsize rfl) hσ₁
                (he ▸ hrely) hΞ)
            hσ hΘ
        · have hch := DepthLocality.account_changes_consistent_weak_of_Theta
            (toExecute fork σ r) σ' g' A' z out e hΘ a (fun h => hr h.symm)
          refine holds_of_changes hcode0 ?_ hσ hch
          intro σ₁ σ₀₁ σ₁' A₁ A₁' s₁ o₁ g₁ g₁' p₁ v₁ v₁' d₁ o₁' e₁ H₁ bvh₁ blocks₁ w₁ z₁ fork₁
            hd hsz hσ₁ hΘ₁
          exact hrely i fork₁ σ₁ σ₀₁ A₁ s₁ o₁ a g₁ p₁ v₁ v₁' d₁ e₁ H₁ bvh₁ blocks₁ w₁ σ₁' g₁' A₁'
            z₁ o₁' hd (fun _ => hsz) hσ₁ hΘ₁
  simpa using key 1025 i

/-- `SpecPreserves` for a family of properties. -/
def SpecPreservesAll {ι : Type} (cfg : Config) (contract : ContractDecl) (immutables : Store)
    (a : AccountAddress) (code : ByteArray) (P : ι → Storage → Prop) : Prop :=
  ∀ (i : ι) (fork : Fork) (σ σ₀ : AccountMap) (g : UInt256) (A : Substate) (I : ExecutionEnv)
    (frame : Frame) (final : EVM.State) (ret : Option (List Value)) (rc : ReturnConvention),
    I.codeOwner = a →
    Holds a code (P i) σ →
    (∀ j, CallsPreserve a code (P j) (I.depth.val + 1)) →
    steleExec fork cfg contract immutables σ σ₀ g A I (.returned frame final ret) rc →
    Holds a code (P i) final.accountMap

/-- The code preserves each member of the family if the specification it refines does. -/
theorem ownCodePreservesAll_of_refinement {ι : Type} {P : ι → Storage → Prop} {cfg : Config}
    {contract : ContractDecl} {immutables : Store}
    (hrefines : runtimeRefinement cfg code contract immutables)
    (hspec : SpecPreservesAll cfg contract immutables a code P) :
    OwnCodePreservesAll a code P := by
  intro i fork σ σ₀ g A I σ' g' A' out hcode howner hsize hσ hrely hΞ
  obtain ⟨hrun⟩ := hrefines
  cases hrun fork (supportedForks_mem fork) σ σ₀ g A I hcode hsize with
  | execution hΞ' hstele hequiv =>
    obtain rfl := hΞ'.symm.trans hΞ
    cases hequiv with
    | success h1 h2 h3 _ =>
      cases h1
      subst h2 h3
      exact hspec i fork σ σ₀ g A I _ _ _ _ howner hσ hrely hstele
    | revert h1 _ => cases h1
    | noMatch h1 _ => cases h1
    | decodingFailed h1 _ => cases h1
    | invalidHalt h1 _ => cases h1
    | staticHalt h1 _ => cases h1
  | outOfGas hΞ' => cases hΞ'.symm.trans hΞ

/-- **Every message call preserves each member of the family**, if every run of the
specification does whenever the calls it makes preserve every member. -/
theorem calls_preserve_all_of_refinement {ι : Type} {P : ι → Storage → Prop} {cfg : Config}
    {contract : ContractDecl} {immutables : Store} (hcode0 : code.size ≠ 0)
    (hcode23 : code.size ≠ 23)
    (hrefines : runtimeRefinement cfg code contract immutables)
    (hspec : SpecPreservesAll cfg contract immutables a code P) (i : ι) :
    CallsPreserve a code (P i) 0 :=
  calls_preserve_all hcode0 hcode23 (ownCodePreservesAll_of_refinement hrefines hspec) i

end Induction

end CallDepth
