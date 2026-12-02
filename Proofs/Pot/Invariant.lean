import Benchmarks.Dss.Pot.Spec
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Pot invariant — `Pie = Σ pie[u]`

The Pot keeps the savings balance `pie[u]` of every user and their total `Pie`.  The invariant is
that the stored total is the sum of the stored balances:

    Pie = Σ_u pie[u]

This file states it on the values of the contract's storage slots and proves that the writes the
Pot makes preserve it.  Nothing here mentions execution: `Proofs.Pot.Spec` shows that every run of
the specification preserves the invariant, and `Proofs.Pot.Bytecode` that every message call does.

The sum ranges over all addresses, a finite type.

## Slot assumptions

`pie[u]` lives in the slot `keccak(u ++ 1)`.  The invariant can only be true if those slots are
not shared: with each other, with the fixed slots `0 … 8` of the other variables, or with the
slots `keccak(g ++ 0)` of `wards[g]`.  `SlotAssumptions` states that, for address keys.  It is a
hypothesis of every theorem below and is not provable.

`Proofs.ERC20` assumes this only for the slots one call writes.  That is not possible here: the
statements cover the calls a call is re-entered with, and those can have any arguments.  So the
assumption is about all addresses at once, and two of its parts are an idealisation of keccak.
`pie_inj` and `wards_ne_pie` each speak about `2^320` pairs of 256-bit hashes; a hash function is
expected to have collisions among that many pairs, although none can be found in practice.
`pie_ne_fixed` and `wards_ne_Pie` speak about `2^160` hashes and a few fixed values, and are
expected to hold.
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

/-- **The Pot invariant**: `Pie = Σ_u pie[u]`. -/
def SlotsInv (f : Slots) : Prop :=
  pieTotal f = ∑ u : AccountAddress, pieOf f u

/-- The slots of `pie` are not shared (see the file header). -/
structure SlotAssumptions : Prop where
  /-- Different users have different `pie` slots. -/
  pie_inj : ∀ u v : AccountAddress, pieSlot (.address u) = pieSlot (.address v) → u = v
  /-- No `pie` slot is one of the fixed slots `0 … 8`. -/
  pie_ne_fixed : ∀ (u : AccountAddress) (k : UInt256), k.toNat ≤ 8 → pieSlot (.address u) ≠ k
  /-- No `wards` slot is a `pie` slot. -/
  wards_ne_pie : ∀ g u : AccountAddress, wardsSlot (.address g) ≠ pieSlot (.address u)
  /-- No `wards` slot is the slot of `Pie`. -/
  wards_ne_Pie : ∀ g : AccountAddress, wardsSlot (.address g) ≠ (⟨2⟩ : UInt256)

/-- Empty storage satisfies the invariant: `0 = Σ 0`. -/
theorem SlotsInv.of_zero {f : Slots} (h : ∀ k, f k = ⟨0⟩) : SlotsInv f := by
  unfold SlotsInv pieTotal pieOf
  simp only [h]
  exact (Finset.sum_const_zero).symm

/-- A write to a slot that is neither `Pie` nor a `pie[u]` preserves the invariant. -/
theorem SlotsInv.update_other {f : Slots} (h : SlotsInv f) {k : UInt256} (w : UInt256)
    (hk : k ≠ (⟨2⟩ : UInt256)) (hpie : ∀ u : AccountAddress, pieSlot (.address u) ≠ k) :
    SlotsInv (Function.update f k w) := by
  unfold SlotsInv pieTotal pieOf at *
  rw [Function.update_of_ne (Ne.symm hk)]
  rw [h]
  refine Finset.sum_congr rfl fun u _ => ?_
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

/-- `join` and `exit`: `pie[s]` and `Pie` change by the same amount `δ`. -/
theorem SlotsInv.update_pie_Pie (ha : SlotAssumptions) {f : Slots} (h : SlotsInv f)
    (s : AccountAddress) (w₁ w₂ : UInt256) (δ : ℤ)
    (h₁ : (w₁.toNat : ℤ) = pieOf f s + δ)
    (h₂ : (w₂.toNat : ℤ) = pieTotal (Function.update f (pieSlot (.address s)) w₁) + δ) :
    SlotsInv (Function.update (Function.update f (pieSlot (.address s)) w₁) ⟨2⟩ w₂) := by
  have hne2 : ∀ u : AccountAddress, pieSlot (.address u) ≠ (⟨2⟩ : UInt256) :=
    fun u => ha.pie_ne_fixed u ⟨2⟩ (by decide)
  have htotal : pieTotal (Function.update f (pieSlot (.address s)) w₁) = pieTotal f := by
    unfold pieTotal
    rw [Function.update_of_ne (Ne.symm (hne2 s))]
  rw [htotal] at h₂
  unfold SlotsInv at *
  have hnew : pieTotal (Function.update (Function.update f (pieSlot (.address s)) w₁) ⟨2⟩ w₂) =
      w₂.toNat := by
    unfold pieTotal
    rw [Function.update_self]
  have hpie : ∀ u : AccountAddress,
      pieOf (Function.update (Function.update f (pieSlot (.address s)) w₁) ⟨2⟩ w₂) u =
        if u = s then w₁.toNat else pieOf f u := by
    intro u
    unfold pieOf
    rw [Function.update_of_ne (hne2 u)]
    by_cases hu : u = s
    · subst hu
      rw [Function.update_self, if_pos rfl]
    · rw [Function.update_of_ne (fun heq => hu (ha.pie_inj u s heq)), if_neg hu]
  rw [hnew]
  simp only [hpie]
  have hsplit : ∀ F : AccountAddress → ℕ,
      ∑ u : AccountAddress, F u = F s + ∑ u ∈ (Finset.univ.erase s), F u := fun F =>
    (Finset.add_sum_erase Finset.univ F (Finset.mem_univ s)).symm
  rw [hsplit (fun u => if u = s then w₁.toNat else pieOf f u)]
  rw [hsplit (pieOf f)] at h
  have hrest : ∑ u ∈ (Finset.univ.erase s), (if u = s then w₁.toNat else pieOf f u) =
      ∑ u ∈ (Finset.univ.erase s), pieOf f u :=
    Finset.sum_congr rfl fun u hu => by rw [if_neg (Finset.ne_of_mem_erase hu)]
  rw [hrest, if_pos rfl]
  omega

end Benchmarks.Dss.Pot
