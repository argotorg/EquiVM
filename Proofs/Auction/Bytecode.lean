import Proofs.Auction.Spec

/-!
# Nouns auction house — the invariants on the bytecode

`Proofs.Auction.Spec` shows that a run of the specification keeps the fixed parameters and the
state of the reentrancy guard if the message calls it makes do.  The refinement proof
`auctionCorrect` matches every execution of the compiled code with such a run, and the induction
on the call depth (`CallDepth.calls_preserve_of_refinement`,
`CallDepth.calls_preserve_all_of_refinement`) removes the proviso.  The results are about the
bytecode and about every message call, with no assumption about storage slots: the contract has
no mapping, so all its storage is at fixed slots.

* `auction_call_preserves_fixed`: a message call — to the auction house or to any other account,
  at any depth, with any sender, value, gas and calldata — keeps `nouns`, `weth` and `duration`,
  and keeps the contract initialized.
* `auction_call_keeps_guard_free`: a message call that starts with the guard free (`_status = 1`)
  ends with the guard free.
* `auction_call_keeps_guard_taken`: a message call that starts with the guard taken
  (`_status = 2`) ends with the guard taken.  While `createBid` or a settle function runs, the
  guard is taken; so nothing these functions call — the previous bidder, the owner, `nouns`,
  `weth`, or whatever those call — can release the guard or re-enter a guarded function.

The statements are for an account that holds `auctionBytecode` itself.
-/

open Stele Ethereum Ethereum.EVM CallDepth

namespace Auction

/-- In `σ`, the account `a` holds the auction house bytecode and its slots satisfy `S`. -/
def AuctionHolds (a : AccountAddress) (S : Slots → Prop) (σ : AccountMap) : Prop :=
  Holds a auctionBytecode (slotProp S) σ

/-- `AuctionHolds` spelled out. -/
theorem auctionHolds_iff (a : AccountAddress) (S : Slots → Prop) (σ : AccountMap) :
    AuctionHolds a S σ ↔
      (σ.getD a default).code = auctionBytecode ∧ S (slotsOf σ a) :=
  Iff.rfl

set_option maxRecDepth 100000 in
/-- The auction house bytecode is 6150 bytes long.  Checked by the kernel. -/
theorem auctionBytecode_size_eq : auctionBytecode.size = 6150 := by rfl

theorem auctionBytecode_size_ne_zero : auctionBytecode.size ≠ 0 := by
  rw [auctionBytecode_size_eq]; decide

theorem auctionBytecode_size_ne_23 : auctionBytecode.size ≠ 23 := by
  rw [auctionBytecode_size_eq]; decide

/-! ## Fixed parameters -/

/-- Every message call, at any depth, keeps the fixed parameters. -/
theorem auction_calls_preserve_fixed (n w d : UInt256) (a : AccountAddress) :
    CallsPreserve a auctionBytecode (slotProp (FixedInv n w d)) 0 :=
  calls_preserve_of_refinement auctionBytecode_size_ne_zero auctionBytecode_size_ne_23
    auctionCorrect (auction_spec_preserves_fixed n w d a auctionBytecode_size_ne_zero)

/-- **Every message call keeps the fixed parameters.**  Let the account `a` hold the auction
house bytecode, be initialized, and have `nouns`, `weth` and `duration` equal to the words `n`,
`w`, `d` in `σ`.  Then the same holds in the account map returned by any message call `Θ`:
whoever the recipient `r` is, whatever code `r` holds, at any depth, with any sender, value, gas
and calldata.  In particular `initialize` cannot run again.  (If the call is sent to the auction
house itself, its calldata is shorter than `2^256` bytes, as for every call the EVM makes.) -/
theorem auction_call_preserves_fixed {n w d : UInt256} {fork : Fork} {a : AccountAddress}
    {σ σ₀ σ' : AccountMap} {A A' : Substate} {s o r : AccountAddress} {g g' p v v' : UInt256}
    {dat out : ByteArray} {e : Fin 1025} {H : BlockHeader} {blobVersionedHashes : List ByteArray}
    {blocks : ProcessedBlocks} {wr z : Bool}
    (hd : r = a → dat.size < UInt256.size)
    (hσ : AuctionHolds a (FixedInv n w d) σ)
    (hΘ : Θ fork σ σ₀ A s o r (toExecute fork σ r) g p v v' dat e H blobVersionedHashes blocks
      wr = (σ', g', A', z, out)) :
    AuctionHolds a (FixedInv n w d) σ' :=
  auction_calls_preserve_fixed n w d a fork σ σ₀ A s o r g p v v' dat e H blobVersionedHashes
    blocks wr σ' g' A' z out (Nat.zero_le _) hd hσ hΘ

/-- **Every execution of the auction house bytecode keeps the fixed parameters.** -/
theorem auction_bytecode_preserves_fixed {n w d : UInt256} {fork : Fork} {a : AccountAddress}
    {σ σ₀ σ' : AccountMap} {g g' : UInt256} {A A' : Substate} {I : ExecutionEnv}
    {out : ByteArray}
    (hcode : I.code = auctionBytecode) (howner : I.codeOwner = a)
    (hsize : I.calldata.size < UInt256.size)
    (hσ : AuctionHolds a (FixedInv n w d) σ)
    (hΞ : Ξ fork σ σ₀ g A I = .ok (.success (σ', g', A') out)) :
    AuctionHolds a (FixedInv n w d) σ' :=
  ownCodePreserves_of_refinement auctionCorrect
    (auction_spec_preserves_fixed n w d a auctionBytecode_size_ne_zero)
    fork σ σ₀ g A I σ' g' A' out hcode howner hsize hσ
    ((auction_calls_preserve_fixed n w d a).mono (Nat.zero_le _)) hΞ

/-! ## The reentrancy guard -/

/-- Every message call, at any depth, keeps the state of the guard. -/
theorem auction_calls_preserve_guard (a : AccountAddress) (taken : Bool) :
    CallsPreserve a auctionBytecode (guardFamily taken) 0 :=
  calls_preserve_all_of_refinement auctionBytecode_size_ne_zero auctionBytecode_size_ne_23
    auctionCorrect (auction_spec_preserves_guard a auctionBytecode_size_ne_zero) taken

/-- **A message call that starts with the guard free ends with the guard free.**  Let the account
`a` hold the auction house bytecode, be initialized, and have `_status = 1` in `σ`.  Then the
same holds in the account map returned by any message call `Θ`, whoever it is sent to and
whatever code runs. -/
theorem auction_call_keeps_guard_free {fork : Fork} {a : AccountAddress}
    {σ σ₀ σ' : AccountMap} {A A' : Substate} {s o r : AccountAddress} {g g' p v v' : UInt256}
    {dat out : ByteArray} {e : Fin 1025} {H : BlockHeader} {blobVersionedHashes : List ByteArray}
    {blocks : ProcessedBlocks} {wr z : Bool}
    (hd : r = a → dat.size < UInt256.size)
    (hσ : AuctionHolds a (GuardInv ⟨1⟩) σ)
    (hΘ : Θ fork σ σ₀ A s o r (toExecute fork σ r) g p v v' dat e H blobVersionedHashes blocks
      wr = (σ', g', A', z, out)) :
    AuctionHolds a (GuardInv ⟨1⟩) σ' :=
  auction_calls_preserve_guard a false fork σ σ₀ A s o r g p v v' dat e H blobVersionedHashes
    blocks wr σ' g' A' z out (Nat.zero_le _) hd hσ hΘ

/-- **A message call that starts with the guard taken ends with the guard taken.**  Let the
account `a` hold the auction house bytecode, be initialized, and have `_status = 2` in `σ`: this
is the state in which `createBid` and the settle functions call other code.  Then the same holds
in the account map returned by any message call `Θ`.  So the code these functions call cannot
release the guard, and a call back into `createBid`, `settleAuction` or
`settleCurrentAndCreateNewAuction` reverts. -/
theorem auction_call_keeps_guard_taken {fork : Fork} {a : AccountAddress}
    {σ σ₀ σ' : AccountMap} {A A' : Substate} {s o r : AccountAddress} {g g' p v v' : UInt256}
    {dat out : ByteArray} {e : Fin 1025} {H : BlockHeader} {blobVersionedHashes : List ByteArray}
    {blocks : ProcessedBlocks} {wr z : Bool}
    (hd : r = a → dat.size < UInt256.size)
    (hσ : AuctionHolds a (GuardInv ⟨2⟩) σ)
    (hΘ : Θ fork σ σ₀ A s o r (toExecute fork σ r) g p v v' dat e H blobVersionedHashes blocks
      wr = (σ', g', A', z, out)) :
    AuctionHolds a (GuardInv ⟨2⟩) σ' :=
  auction_calls_preserve_guard a true fork σ σ₀ A s o r g p v v' dat e H blobVersionedHashes
    blocks wr σ' g' A' z out (Nat.zero_le _) hd hσ hΘ

/-- **Every execution of the auction house bytecode keeps the state of the guard**: free
(`taken = false`, `_status = 1`) or taken (`taken = true`, `_status = 2`). -/
theorem auction_bytecode_preserves_guard (taken : Bool) {fork : Fork} {a : AccountAddress}
    {σ σ₀ σ' : AccountMap} {g g' : UInt256} {A A' : Substate} {I : ExecutionEnv}
    {out : ByteArray}
    (hcode : I.code = auctionBytecode) (howner : I.codeOwner = a)
    (hsize : I.calldata.size < UInt256.size)
    (hσ : AuctionHolds a (GuardInv (guardWord taken)) σ)
    (hΞ : Ξ fork σ σ₀ g A I = .ok (.success (σ', g', A') out)) :
    AuctionHolds a (GuardInv (guardWord taken)) σ' :=
  ownCodePreservesAll_of_refinement auctionCorrect
    (auction_spec_preserves_guard a auctionBytecode_size_ne_zero)
    taken fork σ σ₀ g A I σ' g' A' out hcode howner hsize hσ
    (fun j => (auction_calls_preserve_guard a j).mono (Nat.zero_le _)) hΞ

end Auction
