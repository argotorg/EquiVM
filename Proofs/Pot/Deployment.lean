import Proofs.Pot.Bytecode
import Proofs.CallDepth.Creation

/-!
# Pot — the invariant from contract creation on

`Proofs.Pot.Bytecode` shows that every message call keeps `PotHolds a` (the account `a` holds the
Pot bytecode and its storage satisfies the invariant), and that the deployment code establishes
the invariant in the storage of the new account.  This file starts from the contract creation and
follows it with any sequence of calls.

* `pot_create_preserves`: a contract creation keeps `PotHolds a`, whatever creation code it runs,
  at any depth.
* `pot_deployed`: a contract creation that runs the Pot deployment code and succeeds leaves, at
  the new address, an account that satisfies `PotHolds`.
* `Trace.potHolds`: `PotHolds a` is kept along any sequence of message calls, contract creations
  and other changes that keep the code and the storage of `a` (`Trace`).
* `pot_invariant_from_creation`: `pot_deployed` and `Trace.potHolds` together.  After the creation
  and any trace from the account map it returns, the account at the new address holds the Pot
  bytecode and `Pie` is the sum of the values in the `pie` slots
  (`pot_invariant_from_creation_spelled_out`).

All of them assume `SlotAssumptions`.  The steps of a trace have no condition on balances, nonces,
senders or block times.
-/

open Stele Ethereum Ethereum.EVM CallDepth
open scoped BigOperators

namespace Benchmarks.Dss.Pot

/-! ## Contract creations keep the invariant -/

/-- **Every contract creation preserves the Pot invariant.**  Let the account `a` hold the Pot
bytecode and satisfy the invariant in `σ`.  Then it does in the account map returned by any
contract creation `Lambda`: whatever the creation code, at any depth, with any sender, value and
gas, and whether the creation succeeds or not.  A creation changes the code and the storage of `a`
only through message calls to `a` (`DepthLocality.account_changes_consistent_weak_of_Lambda`), and
those preserve the invariant (`pot_calls_preserve`). -/
theorem pot_create_preserves (ha : SlotAssumptions) {fork : Fork} {a a' : AccountAddress}
    {σ σ₀ σ' : AccountMap} {A A' : Substate} {s o : AccountAddress} {g g' p v : UInt256}
    {i out : ByteArray} {e : Fin 1025} {ζ : Option ByteArray} {H : BlockHeader}
    {blobVersionedHashes : List ByteArray} {blocks : ProcessedBlocks} {w z : Bool}
    (hσ : PotHolds a σ)
    (hΛ : Lambda fork σ σ₀ A s o g p v i e ζ H blobVersionedHashes blocks w =
      (a', σ', g', A', z, out)) :
    PotHolds a σ' := by
  have hch := DepthLocality.account_changes_consistent_weak_of_Lambda a' σ' g' A' z out e hΛ a
  refine holds_of_changes potBytecode_size_ne_zero ?_ hσ hch
  intro σ₁ σ₀₁ σ₁' A₁ A₁' s₁ o₁ g₁ g₁' p₁ v₁ v₁' d₁ out₁ e₁ H₁ bvh₁ blocks₁ w₁ z₁ fork₁ _ hsz
    hσ₁ hΘ₁
  exact pot_calls_preserve ha a fork₁ σ₁ σ₀₁ A₁ s₁ o₁ a g₁ p₁ v₁ v₁' d₁ e₁ H₁ bvh₁ blocks₁ w₁ σ₁'
    g₁' A₁' z₁ out₁ (Nat.zero_le _) (fun _ => hsz) hσ₁ hΘ₁

/-! ## Deployment -/

/-- **Deploying the Pot establishes `PotHolds`.**  A contract creation that runs the Pot
deployment code (`potCreationBytecode` followed by the encoded constructor argument, as
`config.selfDeployment` produces it) and succeeds leaves, at the new address `a`, an account that
holds the Pot bytecode and satisfies the invariant.

The creation succeeds only if the account at `a` has nonce zero, no code and empty storage
(otherwise the EVM runs the invalid opcode in place of the deployment code), so the constructor
starts from empty storage, which satisfies the invariant. -/
theorem pot_deployed (ha : SlotAssumptions) {fork : Fork} {σ σ₀ σ' : AccountMap}
    {A A' : Substate} {s o a : AccountAddress} {g g' p v : UInt256} {args : List Value}
    {i out : ByteArray} {e : Fin 1025} {ζ : Option ByteArray} {H : BlockHeader}
    {blobVersionedHashes : List ByteArray} {blocks : ProcessedBlocks}
    (hdeploy : config.selfDeployment potCreationBytecode args = some i)
    (h : Lambda fork σ σ₀ A s o g p v i e ζ H blobVersionedHashes blocks true =
      (a, σ', g', A', true, out)) :
    PotHolds a σ' := by
  unfold Lambda at h
  simp at h
  split at h <;> rename_i hXi
  · simp at h
  · simp at h
  · rename_i σStarStar gStarStar AStarStar returnedData
    simp at h
    rcases h with ⟨haddr, hσ, hg, hA, hz⟩
    rw [haddr] at hXi
    try rw [haddr] at hσ
    try rw [haddr] at hz
    clear hA hg haddr
    -- the creation was not rejected at its end
    split_ifs at hσ with hF
    · exfalso
      obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := hz
      rcases hF with hF | hF | hF | hF
      · rw [h1] at hF
        cases hF
      · omega
      · omega
      · rcases h4 with h4 | h4
        · omega
        · exact h4 hF.2
    -- the address was free: otherwise the creation runs the invalid opcode
    by_cases hC : (¬ (σ.getD a default).nonce = ⟨0⟩ ∨
        ¬ (σ.getD a default).code = ByteArray.empty) ∨ ¬ (σ.getD a default).storage = default
    · rw [if_pos hC] at hXi
      exact absurd hXi (Xi_invalid_ne_success rfl)
    rw [if_neg hC] at hXi
    have hstorage : (σ.getD a default).storage = default := by
      by_contra hne
      exact hC (Or.inr hne)
    -- the constructor starts from the empty storage of the new address, and returns the Pot
    -- bytecode
    obtain ⟨hslots, hret⟩ := pot_initcode_establishes_inv ha hdeploy rfl rfl rfl
      (slotsInv_of_empty_storage (by
        dsimp only
        split
        · exact hstorage
        · rw [Std.ExtTreeMap.getD_insert_self]
          exact hstorage)) hXi
    -- the new account holds the returned code and the storage the constructor left
    subst hσ hret
    refine ⟨?_, ?_⟩
    · rw [Std.ExtTreeMap.getD_insert_self]
    · show PotInv _
      rw [Std.ExtTreeMap.getD_insert_self]
      exact hslots

/-! ## After deployment -/

/-- **What follows an account map `σ`.**  `Trace a σ σ'`: the account map `σ'` is reached from `σ`
by a sequence of

* message calls `Θ`, to any account, with any value, at any depth;
* contract creations `Lambda`, with any creation code, at any depth;
* other changes that keep the code and the storage of `a` (for example a block reward, or the gas
  a transaction pays).

A message call sent to `a` has calldata shorter than `2^256` bytes; this holds for every call the
EVM makes. -/
inductive Trace (a : AccountAddress) : AccountMap → AccountMap → Prop where
  | start (σ : AccountMap) : Trace a σ σ
  | call {σ σ₁ σ₂ σ₀ : AccountMap} {fork : Fork} {A A' : Substate} {s o r : AccountAddress}
      {g g' p v v' : UInt256} {dat out : ByteArray} {e : Fin 1025} {H : BlockHeader}
      {blobVersionedHashes : List ByteArray} {blocks : ProcessedBlocks} {w z : Bool} :
      Trace a σ σ₁ → (r = a → dat.size < UInt256.size) →
      Θ fork σ₁ σ₀ A s o r (toExecute fork σ₁ r) g p v v' dat e H blobVersionedHashes blocks w =
        (σ₂, g', A', z, out) →
      Trace a σ σ₂
  | create {σ σ₁ σ₂ σ₀ : AccountMap} {fork : Fork} {A A' : Substate} {s o a' : AccountAddress}
      {g g' p v : UInt256} {i out : ByteArray} {e : Fin 1025} {ζ : Option ByteArray}
      {H : BlockHeader} {blobVersionedHashes : List ByteArray} {blocks : ProcessedBlocks}
      {w z : Bool} :
      Trace a σ σ₁ →
      Lambda fork σ₁ σ₀ A s o g p v i e ζ H blobVersionedHashes blocks w =
        (a', σ₂, g', A', z, out) →
      Trace a σ σ₂
  | other {σ σ₁ σ₂ : AccountMap} :
      Trace a σ σ₁ →
      (σ₂.getD a default).code = (σ₁.getD a default).code →
      (σ₂.getD a default).storage = (σ₁.getD a default).storage →
      Trace a σ σ₂

/-- **The invariant along a trace.**  If the account `a` holds the Pot bytecode and satisfies the
invariant in `σ`, it does after any trace from `σ`. -/
theorem Trace.potHolds (ha : SlotAssumptions) {a : AccountAddress} {σ σ' : AccountMap}
    (h : Trace a σ σ') (hσ : PotHolds a σ) : PotHolds a σ' := by
  induction h with
  | start => exact hσ
  | call _ hd hΘ ih => exact pot_call_preserves_inv ha hd ih hΘ
  | create _ hΛ ih => exact pot_create_preserves ha ih hΛ
  | other _ hcode hst ih => exact ih.congr hcode.symm hst.symm

/-- **The Pot invariant, from the contract creation on.**  `pot_deployed` and `Trace.potHolds`
together: create the Pot with its deployment code; then, after any trace from the account map the
creation returns, the account at the new address `a` holds the Pot bytecode and satisfies the
invariant. -/
theorem pot_invariant_from_creation (ha : SlotAssumptions) {fork : Fork}
    {σ₁ σ₀ σ σ' : AccountMap} {A A' : Substate} {s o a : AccountAddress} {g g' p v : UInt256}
    {args : List Value} {i out : ByteArray} {e : Fin 1025} {ζ : Option ByteArray}
    {H : BlockHeader} {blobVersionedHashes : List ByteArray} {blocks : ProcessedBlocks}
    (hdeploy : config.selfDeployment potCreationBytecode args = some i)
    (hΛ : Lambda fork σ₁ σ₀ A s o g p v i e ζ H blobVersionedHashes blocks true =
      (a, σ, g', A', true, out))
    (h : Trace a σ σ') :
    PotHolds a σ' :=
  h.potHolds ha (pot_deployed ha hdeploy hΛ)

/-- `pot_invariant_from_creation` spelled out (`potHolds_iff`): after the creation and any trace
that follows it, the code at `a` is the Pot bytecode, and slot `2` (`Pie`) holds the sum of the
values in the `pie` slots `keccak(u ++ 1)`, each slot counted once.  If no two users share a `pie`
slot, this is `Pie = Σ_u pie[u]` (`potHolds_iff_of_inj`). -/
theorem pot_invariant_from_creation_spelled_out (ha : SlotAssumptions) {fork : Fork}
    {σ₁ σ₀ σ σ' : AccountMap} {A A' : Substate} {s o a : AccountAddress} {g g' p v : UInt256}
    {args : List Value} {i out : ByteArray} {e : Fin 1025} {ζ : Option ByteArray}
    {H : BlockHeader} {blobVersionedHashes : List ByteArray} {blocks : ProcessedBlocks}
    (hdeploy : config.selfDeployment potCreationBytecode args = some i)
    (hΛ : Lambda fork σ₁ σ₀ A s o g p v i e ζ H blobVersionedHashes blocks true =
      (a, σ, g', A', true, out))
    (h : Trace a σ σ') :
    (σ'.getD a default).code = potBytecode ∧
      ((σ'.getD a default).storage.getD ⟨2⟩ ⟨0⟩).toNat =
        ∑ k ∈ pieSlots, ((σ'.getD a default).storage.getD k ⟨0⟩).toNat :=
  (potHolds_iff a σ').mp (pot_invariant_from_creation ha hdeploy hΛ h)

end Benchmarks.Dss.Pot
