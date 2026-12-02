import Proofs.Auction.Escrow
import Proofs.Auction.Bytecode
import Proofs.CallDepth.BalanceLocality

/-!
# Nouns auction house — escrow on the bytecode

`Proofs.Auction.Escrow` shows that a run of the specification keeps the escrow invariant if the
message calls it makes do.  With the refinement proof `auctionCorrect` and the induction on the
call depth (`CallDepth.calls_keep_of_refinement`) this gives the invariant for the bytecode and
for every message call:

* `auction_call_keeps_escrow`: let the account `a` hold the auction house bytecode, be
  initialized, have the guard free, and hold at least `auction.amount` wei unless the auction is
  settled.  Then the same holds after any message call in the block `H`, whoever it is sent to
  and whatever code runs.

The contract has no mapping, so there is no assumption about storage slots.  The statement has
three hypotheses about the call, because it speaks about balances and time:

* the total balance of all accounts is below `2^256` and the sender holds the value it sends:
  balances are 256-bit words, and a transfer that wraps would create or destroy ether;
* the sender is not the auction house itself (a call that the contract makes takes the value from
  its own balance; such calls are covered inside the proof, not at the top);
* a settled auction has ended by the time of the block: `Rest (nowOf H)`.  `createBid` relies on
  the clock to stay away from a settled auction, and the clock does not go back
  (`Rest.mono_time`).

The proof uses two facts about the EVM, proved in `Proofs.CallDepth`: message calls do not
create ether (`CallDepth.ethConserved`), and a message call changes another account only through
steps that keep its code and storage and do not lower its balance, or through complete calls to
it (`CallDepth.balanceLocality`).

The theorems are about an account that holds the auction house bytecode itself.  A proxy that
delegates to it is not covered.
-/

open Stele Ethereum Ethereum.EVM CallDepth

namespace Auction

/-- In `σ`, the account `a` holds the auction house bytecode, and its slots and its balance
satisfy `P`. -/
def AuctionHoldsB (a : AccountAddress) (P : Slots → ℕ → Prop) (σ : AccountMap) : Prop :=
  (σ.getD a default).code = auctionBytecode ∧ P (slotsOf σ a) (balOf σ a)

/-- `Rest` at a later time. -/
theorem Rest.mono_time {t t' : ℕ} {f : Slots} {b : ℕ} (h : Rest t f b) (ht : t ≤ t') :
    Rest t' f b :=
  ⟨h.1, h.2.1, fun hs => le_trans (h.2.2 hs) ht⟩

/-- Every message call, at any depth, keeps every phase of the escrow invariant. -/
theorem auction_calls_keep_escrow {T : ℕ} (hT : T < UInt256.size) (a : AccountAddress)
    (H : BlockHeader) : CallsKeep a auctionBytecode H T (EscrowQ (nowOf H)) 0 :=
  calls_keep_of_refinement balanceLocality auctionBytecode_size_ne_zero
    auctionBytecode_size_ne_23 hT (fun ph => escrowQ_mono _ ph) auctionCorrect
    (auction_spec_keeps_escrow ethConserved hT a auctionBytecode_size_ne_zero H)

/-- **Every message call keeps the highest bid in escrow.**  Let the account `a` hold the auction
house bytecode and satisfy `Rest (nowOf H)` in `σ`: it is initialized, the guard is free, its
balance is at least `auction.amount` unless the auction is settled, and a settled auction has
ended.  Then the same holds in the account map returned by any message call `Θ` in the block `H`:
whoever the recipient `r` is, whatever code runs, at any depth, with any gas and calldata.

The call is sent by an account other than `a` that holds the value, and the total balance of all
accounts is below `2^256`. -/
theorem auction_call_keeps_escrow {fork : Fork}
    {a : AccountAddress} {σ σ₀ σ' : AccountMap} {A A' : Substate} {s o r : AccountAddress}
    {g g' p v : UInt256} {dat out : ByteArray} {e : Fin 1025} {H : BlockHeader}
    {blobVersionedHashes : List ByteArray} {blocks : ProcessedBlocks} {wr z : Bool}
    (htotal : totalEth σ < UInt256.size) (hv : v.toNat ≤ balOf σ s) (hs : s ≠ a)
    (hd : r = a → dat.size < UInt256.size)
    (hσ : AuctionHoldsB a (Rest (nowOf H)) σ)
    (hΘ : Θ fork σ σ₀ A s o r (toExecute fork σ r) g p v v dat e H blobVersionedHashes blocks
      wr = (σ', g', A', z, out)) :
    AuctionHoldsB a (Rest (nowOf H)) σ' := by
  refine auction_calls_keep_escrow htotal a H .rest fork σ σ₀ A s o r g p v dat e
    blobVersionedHashes blocks wr σ' g' A' z out (Nat.zero_le _) hd (le_refl _) hv hσ.1 ?_ hΘ
  unfold debitedBal
  rw [if_neg hs]
  exact hσ.2

/-- **Escrow after a message call.**  Under the hypotheses of `auction_call_keeps_escrow`: if
the auction is not settled in the account map the call returns, the balance of `a` there is at
least `auction.amount`. -/
theorem auction_call_escrow {fork : Fork}
    {a : AccountAddress} {σ σ₀ σ' : AccountMap} {A A' : Substate} {s o r : AccountAddress}
    {g g' p v : UInt256} {dat out : ByteArray} {e : Fin 1025} {H : BlockHeader}
    {blobVersionedHashes : List ByteArray} {blocks : ProcessedBlocks} {wr z : Bool}
    (htotal : totalEth σ < UInt256.size) (hv : v.toNat ≤ balOf σ s) (hs : s ≠ a)
    (hd : r = a → dat.size < UInt256.size)
    (hσ : AuctionHoldsB a (Rest (nowOf H)) σ)
    (hΘ : Θ fork σ σ₀ A s o r (toExecute fork σ r) g p v v dat e H blobVersionedHashes blocks
      wr = (σ', g', A', z, out))
    (hopen : ¬ Settled (slotsOf σ' a)) :
    amountOf (slotsOf σ' a) ≤ balOf σ' a :=
  (auction_call_keeps_escrow htotal hv hs hd hσ hΘ).2.2.1 hopen

end Auction
