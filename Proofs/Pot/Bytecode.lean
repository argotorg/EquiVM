import Proofs.Pot.Spec

/-!
# Pot — the invariant on the bytecode

The invariant (`Proofs.Pot.Invariant`): `Pie` is the sum of the values in the `pie` slots, each slot
counted once.  If no two users share a `pie` slot, this is `Pie = Σ_u pie[u]`
(`potHolds_iff_of_inj`).

`Proofs.Pot.Spec` shows that a run of the Pot specification preserves the invariant if the message
calls it makes do.  The refinement proof `potCorrect` matches every execution of the compiled code
with such a run, and `CallDepth.calls_preserve` removes the proviso by induction on the call depth.
The result is about the bytecode, and about every message call:

* `pot_call_preserves_inv`: a message call — to the Pot or to any other account, at any depth, with
  any sender, value, gas and calldata — returns an account map in which the Pot still satisfies
  the invariant, if it did before.  The Pot calls `vat`, whose code is not known; that code may
  call the Pot back, any number of times, and the statement covers it.
* `pot_bytecode_preserves_inv`: the same for one execution of the Pot bytecode.

The invariant is established at deployment:

* `pot_initcode_establishes_inv`: if the EVM runs the Pot initcode and succeeds, the storage of the
  new account satisfies the invariant if it did at the start (it does when the storage is empty,
  `slotsInv_of_empty_storage`), and the code it returns is the Pot bytecode.

`Proofs.Pot.Deployment` starts from the contract creation: a creation that runs the Pot deployment
code and succeeds leaves an account that holds the Pot bytecode and satisfies the invariant
(`pot_deployed`), and every sequence of message calls and contract creations that follows keeps it
(`pot_invariant_from_creation`).

All of them assume `SlotAssumptions` (the `pie` slots and the slot of `Pie` are not shared with
other variables; see `Proofs.Pot.Invariant`).
-/

open Stele Ethereum Ethereum.EVM CallDepth
open scoped BigOperators

namespace Benchmarks.Dss.Pot

/-- In `σ`, the account `a` holds the Pot bytecode and its storage satisfies the Pot invariant. -/
def PotHolds (a : AccountAddress) (σ : AccountMap) : Prop :=
  Holds a potBytecode PotInv σ

/-- `PotHolds` spelled out: the code at `a` is the Pot bytecode, and slot `2` (`Pie`) holds the
sum of the values in the `pie` slots `keccak(u ++ 1)`, each slot counted once. -/
theorem potHolds_iff (a : AccountAddress) (σ : AccountMap) :
    PotHolds a σ ↔
      (σ.getD a default).code = potBytecode ∧
        ((σ.getD a default).storage.getD ⟨2⟩ ⟨0⟩).toNat =
          ∑ k ∈ pieSlots, ((σ.getD a default).storage.getD k ⟨0⟩).toNat :=
  Iff.rfl

/-- If no two users share a `pie` slot, `PotHolds` is `Pie = Σ_u pie[u]`: slot `2` holds the sum,
over all addresses `u`, of the slots `keccak(u ++ 1)`. -/
theorem potHolds_iff_of_inj
    (hinj : ∀ u v : AccountAddress, pieSlot (.address u) = pieSlot (.address v) → u = v)
    (a : AccountAddress) (σ : AccountMap) :
    PotHolds a σ ↔
      (σ.getD a default).code = potBytecode ∧
        ((σ.getD a default).storage.getD ⟨2⟩ ⟨0⟩).toNat =
          ∑ u : AccountAddress,
            ((σ.getD a default).storage.getD (pieSlot (.address u)) ⟨0⟩).toNat := by
  rw [potHolds_iff, sum_pieSlots_eq hinj]
  rfl

set_option maxRecDepth 100000 in
/-- The Pot bytecode is 2595 bytes long.  Checked by the kernel, without `native_decide`. -/
theorem potBytecode_size_eq : potBytecode.size = 2595 := by rfl

theorem potBytecode_size_ne_zero : potBytecode.size ≠ 0 := by
  rw [potBytecode_size_eq]; decide

theorem potBytecode_size_ne_23 : potBytecode.size ≠ 23 := by
  rw [potBytecode_size_eq]; decide

/-- Every message call, at any depth, preserves the Pot invariant. -/
theorem pot_calls_preserve (ha : SlotAssumptions) (a : AccountAddress) :
    CallsPreserve a potBytecode PotInv 0 :=
  calls_preserve_of_refinement potBytecode_size_ne_zero potBytecode_size_ne_23 potCorrect
    (pot_spec_preserves ha a potBytecode_size_ne_zero)

/-- **Every message call preserves the Pot invariant.**  Let the account `a` hold the Pot bytecode
and satisfy the invariant in `σ`.  Then it does in the account map returned by any message call
`Θ`: whoever the recipient `r` is, whatever code `r` holds, at any depth, with any sender, value,
gas and calldata.  (If the call is sent to the Pot itself, its calldata is shorter than `2^256`
bytes, as for every call the EVM makes.) -/
theorem pot_call_preserves_inv (ha : SlotAssumptions) {fork : Fork} {a : AccountAddress}
    {σ σ₀ σ' : AccountMap} {A A' : Substate} {s o r : AccountAddress} {g g' p v v' : UInt256}
    {d out : ByteArray} {e : Fin 1025} {H : BlockHeader} {blobVersionedHashes : List ByteArray}
    {blocks : ProcessedBlocks} {w z : Bool}
    (hd : r = a → d.size < UInt256.size)
    (hσ : PotHolds a σ)
    (hΘ : Θ fork σ σ₀ A s o r (toExecute fork σ r) g p v v' d e H blobVersionedHashes blocks w =
      (σ', g', A', z, out)) :
    PotHolds a σ' :=
  pot_calls_preserve ha a fork σ σ₀ A s o r g p v v' d e H blobVersionedHashes blocks w σ' g' A' z
    out (Nat.zero_le _) hd hσ hΘ

/-- **Every execution of the Pot bytecode preserves the Pot invariant.**  If the EVM runs
`potBytecode` in the account `a` and succeeds, the account map it returns satisfies the invariant
if the initial one did. -/
theorem pot_bytecode_preserves_inv (ha : SlotAssumptions) {fork : Fork} {a : AccountAddress}
    {σ σ₀ σ' : AccountMap} {g g' : UInt256} {A A' : Substate} {I : ExecutionEnv} {out : ByteArray}
    (hcode : I.code = potBytecode) (howner : I.codeOwner = a)
    (hsize : I.calldata.size < UInt256.size)
    (hσ : PotHolds a σ)
    (hΞ : Ξ fork σ σ₀ g A I = .ok (.success (σ', g', A') out)) :
    PotHolds a σ' :=
  ownCodePreserves_of_refinement potCorrect (pot_spec_preserves ha a potBytecode_size_ne_zero)
    fork σ σ₀ g A I σ' g' A' out hcode howner hsize hσ
    ((pot_calls_preserve ha a).mono (Nat.zero_le _)) hΞ

/-! ## Deployment -/

/-- An account with empty storage satisfies the invariant. -/
theorem slotsInv_of_empty_storage {σ : AccountMap} {a : AccountAddress}
    (h : (σ.getD a default).storage = ∅) : SlotsInv (slotsOf σ a) :=
  SlotsInv.of_zero fun k => by
    unfold slotsOf
    rw [h]
    simp

/-- **Deploying the Pot establishes the Pot invariant.**  If the EVM runs the initcode of a
deployment (`potCreationBytecode` followed by the encoded constructor argument, as
`config.selfDeployment` produces it) and succeeds, the storage of the account being created
satisfies the invariant if it did at the start, and the code it returns is `potBytecode`. -/
theorem pot_initcode_establishes_inv (ha : SlotAssumptions) {fork : Fork}
    {σ σ₀ σ' : AccountMap} {g g' : UInt256} {A A' : Substate} {I : ExecutionEnv}
    {args : List Value} {deployedInitcode out : ByteArray}
    (hdeploy : config.selfDeployment potCreationBytecode args = some deployedInitcode)
    (hcode : I.code = deployedInitcode) (hcalldata : I.calldata = .empty) (hperm : I.perm = true)
    (hinit : SlotsInv (slotsOf σ I.codeOwner))
    (hΞ : Ξ fork σ σ₀ g A I = .ok (.success (σ', g', A') out)) :
    SlotsInv (slotsOf σ' I.codeOwner) ∧ out = potBytecode := by
  obtain ⟨vat, rfl, -⟩ := potCtorDeployment_shape hdeploy
  cases potConstructorCorrect fork (supportedForks_mem fork) σ σ₀ g A I _ deployedInitcode
      hdeploy hcode hcalldata hperm with
  | execution hΞ' hstele hequiv _ =>
    obtain rfl := hΞ'.symm.trans hΞ
    cases hequiv with
    | success h1 h2 h3 h4 | successVoidReturn h1 h2 h3 h4 =>
      cases h1
      subst h2 h3
      exact ⟨pot_ctor_establishes ha hinit hstele, h4⟩
    | revert h1 _ => cases h1
    | invalidHalt h1 _ => cases h1
  | outOfGas hΞ' => cases hΞ'.symm.trans hΞ

end Benchmarks.Dss.Pot
