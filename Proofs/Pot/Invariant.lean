import Benchmarks.Dss.Pot.Spec
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Pot invariant — `Pie` is the sum of the `pie` slots

The Pot keeps the savings balance `pie[u]` of every user and their total `Pie`.  The invariant is
that the stored total is the sum of the stored balances, each storage slot counted once:

    Pie = Σ_{k ∈ pieSlots} storage[k]

`pieSlots` is the set of the slots `keccak(u ++ 1)` of `pie[u]`, over all addresses `u`, a finite
type.  If two users share a slot, the contract keeps one balance for both, and the sum counts it
once; so nothing is assumed about two users sharing a slot.  If no two users share a slot, the
invariant is `Pie = Σ_u pie[u]` (`sum_pieSlots_eq`).

This file states it on the values of the contract's storage slots and proves that the writes the
Pot makes preserve it.  Nothing here mentions execution: `Proofs.Pot.Spec` shows that every run of
the specification preserves the invariant, and `Proofs.Pot.Bytecode` that every message call does.

## Slot assumptions

The invariant can only be true if the `pie` slots are not shared with the fixed slots `0 … 8` of
the other variables, or with the slots `keccak(g ++ 0)` of `wards[g]`.  `SlotAssumptions` states
that, for address keys.  It is a hypothesis of every theorem below and is not provable.

`Proofs.ERC20` assumes this only for the slots one call writes.  That is not possible here: the
statements cover the calls a call is re-entered with, and those can have any arguments.  So the
assumption is about all addresses at once.  `wards_ne_pie` is an idealisation of keccak: it speaks
about `2^320` pairs of 256-bit hashes, and a hash function is expected to have collisions among
that many pairs, although none can be found in practice.  `pie_ne_fixed` and `wards_ne_Pie` speak
about `2^160` hashes and a few fixed values, and are expected to hold.
-/

open Stele Ethereum
open scoped BigOperators

namespace Benchmarks.Dss.Pot

/-- The values of the storage slots of the contract. -/
abbrev Slots := UInt256 → UInt256

/-- `pie[u]`. -/
def pieOf (f : Slots) (u : AccountAddress) : ℕ :=
  (f (pieSlot (.address u))).toNat

/-- `Pie` (slot `2`). -/
def pieTotal (f : Slots) : ℕ :=
  (f ⟨2⟩).toNat

/-- The slots of `pie`: `keccak(u ++ 1)` for every address `u`.  A slot that several users share
appears once. -/
def pieSlots : Finset UInt256 :=
  Finset.univ.image fun u : AccountAddress => pieSlot (.address u)

/-- **The Pot invariant**: `Pie` is the sum of the values in the `pie` slots, each slot counted
once. -/
def SlotsInv (f : Slots) : Prop :=
  pieTotal f = ∑ k ∈ pieSlots, (f k).toNat

/-- The `pie` slots and the slot of `Pie` are not shared with other variables (see the file
header). -/
structure SlotAssumptions : Prop where
  /-- No `pie` slot is one of the fixed slots `0 … 8`. -/
  pie_ne_fixed : ∀ (u : AccountAddress) (k : UInt256), k.toNat ≤ 8 → pieSlot (.address u) ≠ k
  /-- No `wards` slot is a `pie` slot. -/
  wards_ne_pie : ∀ g u : AccountAddress, wardsSlot (.address g) ≠ pieSlot (.address u)
  /-- No `wards` slot is the slot of `Pie`. -/
  wards_ne_Pie : ∀ g : AccountAddress, wardsSlot (.address g) ≠ (⟨2⟩ : UInt256)

/-- If no two users share a `pie` slot, the sum over the slots is the sum over the users, and the
invariant is `Pie = Σ_u pie[u]`. -/
theorem sum_pieSlots_eq
    (hinj : ∀ u v : AccountAddress, pieSlot (.address u) = pieSlot (.address v) → u = v)
    (f : Slots) : ∑ k ∈ pieSlots, (f k).toNat = ∑ u : AccountAddress, pieOf f u := by
  unfold pieSlots pieOf
  rw [Finset.sum_image]
  intro u _ v _ h
  exact hinj u v h

/-- Empty storage satisfies the invariant: `0 = Σ 0`. -/
theorem SlotsInv.of_zero {f : Slots} (h : ∀ k, f k = ⟨0⟩) : SlotsInv f := by
  unfold SlotsInv pieTotal
  simp only [h]
  exact (Finset.sum_const_zero).symm

/-- A write to a slot that is neither `Pie` nor a `pie` slot preserves the invariant. -/
theorem SlotsInv.update_other {f : Slots} (h : SlotsInv f) {k : UInt256} (w : UInt256)
    (hk : k ≠ (⟨2⟩ : UInt256)) (hpie : ∀ u : AccountAddress, pieSlot (.address u) ≠ k) :
    SlotsInv (Function.update f k w) := by
  unfold SlotsInv pieTotal at *
  rw [Function.update_of_ne (Ne.symm hk), h]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hj
  rw [Function.update_of_ne (hpie u)]

/-- A write to one of the fixed slots other than `Pie` preserves the invariant. -/
theorem SlotsInv.update_fixed (ha : SlotAssumptions) {f : Slots} (h : SlotsInv f) {k : UInt256}
    (w : UInt256) (hk8 : k.toNat ≤ 8) (hk : k ≠ (⟨2⟩ : UInt256)) :
    SlotsInv (Function.update f k w) :=
  h.update_other w hk fun u => ha.pie_ne_fixed u k hk8

/-- A write to `wards[g]` preserves the invariant. -/
theorem SlotsInv.update_wards (ha : SlotAssumptions) {f : Slots} (h : SlotsInv f)
    (g : AccountAddress) (w : UInt256) :
    SlotsInv (Function.update f (wardsSlot (.address g)) w) :=
  h.update_other w (ha.wards_ne_Pie g) fun u => (ha.wards_ne_pie g u).symm

/-- `join` and `exit`: `pie[s]` and `Pie` change by the same amount `δ`.  The slot of `s` is
counted once, also when other users share it. -/
theorem SlotsInv.update_pie_Pie (ha : SlotAssumptions) {f : Slots} (h : SlotsInv f)
    (s : AccountAddress) (w₁ w₂ : UInt256) (δ : ℤ)
    (h₁ : (w₁.toNat : ℤ) = pieOf f s + δ)
    (h₂ : (w₂.toNat : ℤ) = pieTotal (Function.update f (pieSlot (.address s)) w₁) + δ) :
    SlotsInv (Function.update (Function.update f (pieSlot (.address s)) w₁) ⟨2⟩ w₂) := by
  have hne2 : ∀ k ∈ pieSlots, k ≠ (⟨2⟩ : UInt256) := by
    intro k hk
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hk
    exact ha.pie_ne_fixed u ⟨2⟩ (by decide)
  have hs : pieSlot (.address s) ∈ pieSlots :=
    Finset.mem_image_of_mem (fun u : AccountAddress => pieSlot (.address u)) (Finset.mem_univ s)
  have htotal : pieTotal (Function.update f (pieSlot (.address s)) w₁) = pieTotal f := by
    unfold pieTotal
    rw [Function.update_of_ne (Ne.symm (hne2 _ hs))]
  rw [htotal] at h₂
  unfold SlotsInv at *
  have hnew : pieTotal (Function.update (Function.update f (pieSlot (.address s)) w₁) ⟨2⟩ w₂) =
      w₂.toNat := by
    unfold pieTotal
    rw [Function.update_self]
  have hsplit : ∀ F : UInt256 → ℕ, ∑ k ∈ pieSlots, F k =
      F (pieSlot (.address s)) + ∑ k ∈ pieSlots.erase (pieSlot (.address s)), F k := fun F =>
    (Finset.add_sum_erase pieSlots F hs).symm
  have hp : (Function.update (Function.update f (pieSlot (.address s)) w₁) ⟨2⟩ w₂
      (pieSlot (.address s))).toNat = w₁.toNat := by
    rw [Function.update_of_ne (hne2 _ hs), Function.update_self]
  have hrest : ∑ k ∈ pieSlots.erase (pieSlot (.address s)),
        (Function.update (Function.update f (pieSlot (.address s)) w₁) ⟨2⟩ w₂ k).toNat =
      ∑ k ∈ pieSlots.erase (pieSlot (.address s)), (f k).toNat :=
    Finset.sum_congr rfl fun k hk => by
      rw [Function.update_of_ne (hne2 k (Finset.mem_of_mem_erase hk)),
        Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hnew, hsplit, hp, hrest]
  rw [hsplit] at h
  unfold pieOf at h₁
  omega

end Benchmarks.Dss.Pot
