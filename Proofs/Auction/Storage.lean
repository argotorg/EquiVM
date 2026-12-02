import Benchmarks.Auction.Spec
import Proofs.CallDepth.Stele

/-!
# Nouns auction house — invariants on the storage slots

The auction house has no mapping and no dynamic array: every storage variable is at a slot fixed
by the layout (`Auction.auctionStorageLayout`).  A property of those slots is therefore a property
of the contract's storage with no assumption about hashes.

This file states the invariants on the values of the slots and shows which writes keep them.
Nothing here mentions execution.

* `Initialized f`: `_initialized` is set and `_initializing` is not (bytes 0 and 1 of slot 0).
* `FixedInv nouns weth duration f`: the contract is initialized and the slots of `nouns` (201),
  `weth` (202) and `duration` (206) hold the given words.
* `GuardInv status f`: the contract is initialized and `_status` (slot 101) is `status`.  The
  reentrancy guard is free when `_status = 1` and taken when `_status = 2`.
-/

open Stele Ethereum

namespace Auction

/-- The values of the storage slots of the contract. -/
abbrev Slots := UInt256 → UInt256

/-- The contract has been initialized: byte 0 of slot 0 (`_initialized`) is not zero and byte 1
(`_initializing`) is zero.  In this state `initialize` reverts. -/
def Initialized (f : Slots) : Prop :=
  UInt256.land (f ⟨0⟩) ⟨255⟩ ≠ ⟨0⟩ ∧ UInt256.land (UInt256.div (f ⟨0⟩) ⟨256⟩) ⟨255⟩ = ⟨0⟩

/-- Slot 0 holding `1` is the state `initialize` leaves: `_initialized = true`,
`_initializing = false`. -/
theorem initialized_of_slot0 {f : Slots} (h : f ⟨0⟩ = ⟨1⟩) : Initialized f := by
  unfold Initialized
  rw [h]
  decide

/-- **Fixed parameters.**  The contract is initialized, and `nouns`, `weth` and `duration` hold
the given words. -/
def FixedInv (nouns weth duration : UInt256) (f : Slots) : Prop :=
  Initialized f ∧ f ⟨201⟩ = nouns ∧ f ⟨202⟩ = weth ∧ f ⟨206⟩ = duration

/-- **The reentrancy guard.**  The contract is initialized and `_status` is `status`. -/
def GuardInv (status : UInt256) (f : Slots) : Prop :=
  Initialized f ∧ f ⟨101⟩ = status

/-- The slots written by the assignments to `_paused`, `_owner`, `timeBuffer`, `reservePrice`,
`minBidIncrementPercentage` and the fields of `auction`. -/
def PlainSlot (k : UInt256) : Prop :=
  k = ⟨51⟩ ∨ k = ⟨151⟩ ∨ k = ⟨203⟩ ∨ k = ⟨204⟩ ∨ k = ⟨205⟩ ∨ k = ⟨207⟩ ∨ k = ⟨208⟩ ∨
    k = ⟨209⟩ ∨ k = ⟨210⟩ ∨ k = ⟨211⟩

theorem PlainSlot.ne_zero {k : UInt256} (h : PlainSlot k) : k ≠ ⟨0⟩ := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem PlainSlot.ne_status {k : UInt256} (h : PlainSlot k) : k ≠ ⟨101⟩ := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem PlainSlot.ne_fixed {k : UInt256} (h : PlainSlot k) :
    k ≠ ⟨201⟩ ∧ k ≠ ⟨202⟩ ∧ k ≠ ⟨206⟩ := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- A write to a slot other than slot 0 keeps `Initialized`. -/
theorem Initialized.update {f : Slots} (h : Initialized f) {k : UInt256} (w : UInt256)
    (hk : k ≠ ⟨0⟩) : Initialized (Function.update f k w) := by
  unfold Initialized at *
  rw [Function.update_of_ne (Ne.symm hk)]
  exact h

/-- A write to a plain slot or to `_status` keeps the fixed parameters. -/
theorem FixedInv.update {n w d : UInt256} {f : Slots} (h : FixedInv n w d f) {k : UInt256}
    (x : UInt256) (hk : PlainSlot k ∨ k = ⟨101⟩) : FixedInv n w d (Function.update f k x) := by
  have h0 : k ≠ ⟨0⟩ := by
    rcases hk with hk | rfl
    · exact hk.ne_zero
    · decide
  have hf : k ≠ ⟨201⟩ ∧ k ≠ ⟨202⟩ ∧ k ≠ ⟨206⟩ := by
    rcases hk with hk | rfl
    · exact hk.ne_fixed
    · decide
  refine ⟨h.1.update x h0, ?_, ?_, ?_⟩
  · rw [Function.update_of_ne (Ne.symm hf.1)]; exact h.2.1
  · rw [Function.update_of_ne (Ne.symm hf.2.1)]; exact h.2.2.1
  · rw [Function.update_of_ne (Ne.symm hf.2.2)]; exact h.2.2.2

/-- A write to a plain slot keeps the guard. -/
theorem GuardInv.update {s : UInt256} {f : Slots} (h : GuardInv s f) {k : UInt256}
    (x : UInt256) (hk : PlainSlot k) : GuardInv s (Function.update f k x) := by
  refine ⟨h.1.update x hk.ne_zero, ?_⟩
  rw [Function.update_of_ne (Ne.symm hk.ne_status)]
  exact h.2

/-- A write to `_status` sets the guard. -/
theorem GuardInv.set {s : UInt256} {f : Slots} (h : GuardInv s f) (x : UInt256) :
    GuardInv x (Function.update f ⟨101⟩ x) := by
  refine ⟨h.1.update x (by decide), ?_⟩
  rw [Function.update_self]

end Auction
