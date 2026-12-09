import Proofs.ERC20.Balances
import Examples.ERC20.Correct
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# ERC20 contract invariant — `totalSupply = Σ balances`

The classic ERC20 supply invariant `totalSupply = Σ_a balanceOf[a]`, stated on the contract's
storage map, and its preservation by the storage maps the spec's mutating bodies produce:
`transferPostSlots`, `transferFromPostSlots`, `approveSlots`, and the constructor's `erc20CtorSlots`
(all from `Examples/ERC20`).  `Proofs.ERC20.API` lifts these to every execution of every ABI entry
point.

The sum `Σ_a balanceOf[a]` ranges over *all* addresses.  Because `AccountAddress` is a finite type
(`Fin _`), `∑ a : AccountAddress, balOf s a` is a genuine `Finset.univ` sum — finitely supported
automatically, with no auxiliary "set of holders" and no new axioms.  Each theorem assumes only
that the slots its call writes are not shared (`BalClean`, `AllowClean`; the constructor also
`SupplyClean`; see `Proofs.ERC20.Balances`).
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory
open scoped BigOperators

set_option maxHeartbeats 1000000

namespace ERC20

/-! ## The invariant -/

/-- The sum of every account's `balanceOf` (a `Finset.univ` sum over the finite address type). -/
noncomputable def totalBalances (s : SlotMap) : ℕ :=
  ∑ a : AccountAddress, balOf s a

/-- The ERC20 supply invariant: stored `totalSupply` equals the sum of all balances. -/
def Inv (s : SlotMap) : Prop :=
  totalSupplyVal s = totalBalances s

/-! ## Generic two-point "transfer" sum lemma

Moving `v` units from `x` to `y` (`x ≠ y`, `v ≤ f x`) leaves the total unchanged.  This is the
combinatorial heart of every balance-conserving transition. -/

theorem sum_transfer_eq {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℕ) {x y : α} (hxy : x ≠ y)
    (v : ℕ) (hv : v ≤ f x) :
    (∑ a, Function.update (Function.update f x (f x - v)) y (f y + v) a) = ∑ a, f a := by
  have hx' : x ∈ (Finset.univ : Finset α) \ {y} :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hxy]⟩
  rw [Finset.sum_update_of_mem (Finset.mem_univ y),
      Finset.sum_update_of_mem hx']
  have hRy : (∑ a, f a) = f y + ∑ a ∈ (Finset.univ : Finset α) \ {y}, f a := by
    rw [← Finset.sum_update_of_mem (Finset.mem_univ y) f (f y), Function.update_eq_self]
  have hRx : (∑ a ∈ (Finset.univ : Finset α) \ {y}, f a)
      = f x + ∑ a ∈ ((Finset.univ : Finset α) \ {y}) \ {x}, f a := by
    rw [← Finset.sum_update_of_mem hx' f (f x), Function.update_eq_self]
  rw [hRy, hRx]
  omega


/-! ## `transfer` preserves the invariant -/

section Transfer

variable (s : SlotMap) (E I : ExecutionEnv)

/-- The sender's pre-balance, as named by the spec, *is* `balOf` at the caller. -/
theorem balOf_source_eq :
    balOf s E.source = (transferFromBalanceOf s E).toNat := rfl

/-- `transfer` leaves `totalSupply` untouched: both balance writes hit `balanceOf` slots, distinct
    from the `totalSupply` slot. -/
theorem totalSupplyVal_transferPostSlots (hcs : BalClean E.source)
    (hct : BalClean (AccountAddress.ofNat (transferToWord I).toNat)) :
    totalSupplyVal (transferPostSlots s E I) = totalSupplyVal s := by
  unfold totalSupplyVal transferPostSlots transferDebitSlots
  rw [SlotMap.load_store_ne _ _ (by simpa [transferToSlot] using hct.ne_supply.symm),
    SlotMap.load_store_ne _ _ (by simpa [transferSenderSlotI] using hcs.ne_supply.symm)]

/-- The debit word's value is the sender's balance minus the transferred amount (no underflow). -/
theorem transferDebitOf_toNat :
    (transferDebitOf s E I).toNat = balOf s E.source - (transferValueWord I).toNat := by
  rw [balOf_source_eq]
  unfold transferDebitOf
  exact ulit_toNat' _ (lt_of_le_of_lt (Nat.sub_le _ _) (transferFromBalanceOf s E).val.isLt)

/-- The recipient's pre-balance, as named by the spec, *is* `balOf` at the recipient. -/
theorem transferToBalanceOf_toNat (hcs : BalClean E.source)
    (hne : E.source ≠ AccountAddress.ofNat (transferToWord I).toNat) :
    (transferToBalanceOf s E I).toNat =
      balOf s (AccountAddress.ofNat (transferToWord I).toNat) := by
  unfold transferToBalanceOf transferDebitSlots balOf
  rw [SlotMap.load_store_ne _ _
    (by simpa [transferToSlot, transferSenderSlotI] using hcs.unshared _ (Ne.symm hne))]
  rfl

/-- Recipient's post-balance: `balOf s to + value`. -/
theorem balOf_transferPostSlots_to (hcs : BalClean E.source)
    (hne : E.source ≠ AccountAddress.ofNat (transferToWord I).toNat)
    (hfit : transferNewToNatOf s E I < UInt256.size) :
    balOf (transferPostSlots s E I) (AccountAddress.ofNat (transferToWord I).toNat) =
      balOf s (AccountAddress.ofNat (transferToWord I).toNat) + (transferValueWord I).toNat := by
  rw [balOf, show erc20BalanceOfSlot (KeyValue.address (AccountAddress.ofNat (transferToWord I).toNat))
        = transferToSlot I from rfl]
  unfold transferPostSlots
  rw [SlotMap.load_store_self, transferNewToWordOf_toNat s E I hfit, transferNewToNatOf,
    transferToBalanceOf_toNat s E I hcs hne]

/-- Caller's post-balance: `balOf s from - value`. -/
theorem balOf_transferPostSlots_from
    (hct : BalClean (AccountAddress.ofNat (transferToWord I).toNat))
    (hne : E.source ≠ AccountAddress.ofNat (transferToWord I).toNat) :
    balOf (transferPostSlots s E I) E.source =
      balOf s E.source - (transferValueWord I).toNat := by
  rw [balOf]
  unfold transferPostSlots
  rw [SlotMap.load_store_ne _ _
    (by simpa [transferToSlot, transferSenderSlotI] using hct.unshared _ hne)]
  unfold transferDebitSlots
  rw [show erc20BalanceOfSlot (KeyValue.address E.source) = transferSenderSlotI E from rfl,
    SlotMap.load_store_self, transferDebitOf_toNat s E I]

/-- Any third party's balance is untouched by `transfer`. -/
theorem balOf_transferPostSlots_other (hcs : BalClean E.source)
    (hct : BalClean (AccountAddress.ofNat (transferToWord I).toNat)) (a : AccountAddress)
    (hat : a ≠ AccountAddress.ofNat (transferToWord I).toNat) (has : a ≠ E.source) :
    balOf (transferPostSlots s E I) a = balOf s a := by
  rw [balOf, balOf]
  unfold transferPostSlots transferDebitSlots
  rw [SlotMap.load_store_ne _ _ (by simpa [transferToSlot] using hct.unshared a hat),
    SlotMap.load_store_ne _ _ (by simpa [transferSenderSlotI] using hcs.unshared a has)]

/-- **Pointwise balance effect of `transfer`** between distinct accounts: the post balances are
    exactly the pre balances with `value` moved from the caller to the recipient. -/
theorem balOf_transferPostSlots (hcs : BalClean E.source)
    (hct : BalClean (AccountAddress.ofNat (transferToWord I).toNat))
    (hne : E.source ≠ AccountAddress.ofNat (transferToWord I).toNat)
    (hfit : transferNewToNatOf s E I < UInt256.size) :
    balOf (transferPostSlots s E I) =
      Function.update
        (Function.update (balOf s) E.source (balOf s E.source - (transferValueWord I).toNat))
        (AccountAddress.ofNat (transferToWord I).toNat)
        (balOf s (AccountAddress.ofNat (transferToWord I).toNat) +
          (transferValueWord I).toNat) := by
  funext a
  by_cases hat : a = AccountAddress.ofNat (transferToWord I).toNat
  · subst hat
    rw [Function.update_self, balOf_transferPostSlots_to s E I hcs hne hfit]
  · by_cases has : a = E.source
    · subst has
      rw [Function.update_of_ne hat, Function.update_self,
        balOf_transferPostSlots_from s E I hct hne]
    · rw [Function.update_of_ne hat, Function.update_of_ne has,
        balOf_transferPostSlots_other s E I hcs hct a hat has]

/-! ### Self-transfer (`to = msg.sender`) -/

theorem transferToSlot_eq_of_self
    (hself : E.source = AccountAddress.ofNat (transferToWord I).toNat) :
    transferToSlot I = transferSenderSlotI E := by
  simp only [transferToSlot, transferSenderSlotI, hself]

/-- A self-transfer credits back exactly what it debited. -/
theorem transferNewToNatOf_of_self
    (hself : E.source = AccountAddress.ofNat (transferToWord I).toNat)
    (henough : (transferValueWord I).toNat ≤ balOf s E.source) :
    transferNewToNatOf s E I = balOf s E.source := by
  rw [transferNewToNatOf, transferToBalanceOf, transferToSlot_eq_of_self E I hself,
    transferDebitSlots, SlotMap.load_store_self, transferDebitOf_toNat]
  omega

/-- **Pointwise balance effect of a self-transfer**: no balance changes. -/
theorem balOf_transferPostSlots_self (hcs : BalClean E.source)
    (hself : E.source = AccountAddress.ofNat (transferToWord I).toNat)
    (henough : (transferValueWord I).toNat ≤ balOf s E.source) :
    balOf (transferPostSlots s E I) = balOf s := by
  funext a
  by_cases ha : a = E.source
  · subst ha
    have hfit : transferNewToNatOf s E I < UInt256.size := by
      rw [transferNewToNatOf_of_self s E I hself henough]
      exact Fin.isLt _
    rw [balOf]
    unfold transferPostSlots
    rw [show erc20BalanceOfSlot (KeyValue.address E.source) = transferToSlot I from
      (transferToSlot_eq_of_self E I hself).symm]
    rw [SlotMap.load_store_self, transferNewToWordOf_toNat s E I hfit,
      transferNewToNatOf_of_self s E I hself henough]
  · rw [balOf, balOf]
    unfold transferPostSlots transferDebitSlots
    rw [transferToSlot_eq_of_self E I hself]
    rw [SlotMap.load_store_ne _ _ (by simpa [transferSenderSlotI] using hcs.unshared a ha),
      SlotMap.load_store_ne _ _ (by simpa [transferSenderSlotI] using hcs.unshared a ha)]

/-- **`transfer` preserves the supply invariant**, for any sender and recipient (including
    `to = msg.sender`), whenever its two `require`/range checks pass. -/
theorem transfer_preserves_inv (hcs : BalClean E.source)
    (hct : BalClean (AccountAddress.ofNat (transferToWord I).toNat))
    (henough : (transferValueWord I).toNat ≤ balOf s E.source)
    (hfit : transferNewToNatOf s E I < UInt256.size)
    (hInv : Inv s) : Inv (transferPostSlots s E I) := by
  unfold Inv totalBalances at *
  rw [totalSupplyVal_transferPostSlots s E I hcs hct, hInv]
  by_cases hself : E.source = AccountAddress.ofNat (transferToWord I).toNat
  · rw [balOf_transferPostSlots_self s E I hcs hself henough]
  · rw [balOf_transferPostSlots s E I hcs hct hself hfit]
    exact (sum_transfer_eq (balOf s) hself (transferValueWord I).toNat henough).symm

end Transfer

/-! ## `approve` preserves the invariant

`approve` writes only an `allowance` slot — by `AllowClean`, disjoint from every `balanceOf` slot
and from `totalSupply` — so it perturbs neither side of the invariant. -/

section Approve

variable (s : SlotMap) (evm : EVM.State) (I : ExecutionEnv)

theorem balOf_approveSlots
    (hca : AllowClean evm.executionEnv.source (AccountAddress.ofNat (approveSpenderWord I).toNat))
    (a : AccountAddress) :
    balOf (approveSlots s evm I) a = balOf s a := by
  rw [balOf, balOf]
  unfold approveSlots
  rw [SlotMap.load_store_ne _ _ (by simpa [approveSlot] using (hca.ne_balanceOf a).symm)]

theorem totalSupplyVal_approveSlots
    (hca : AllowClean evm.executionEnv.source (AccountAddress.ofNat (approveSpenderWord I).toNat)) :
    totalSupplyVal (approveSlots s evm I) = totalSupplyVal s := by
  unfold totalSupplyVal approveSlots
  rw [SlotMap.load_store_ne _ _ (by simpa [approveSlot] using hca.ne_supply.symm)]

/-- **`approve` preserves the supply invariant** (it touches no balance and not `totalSupply`). -/
theorem approve_preserves_inv
    (hca : AllowClean evm.executionEnv.source (AccountAddress.ofNat (approveSpenderWord I).toNat))
    (hInv : Inv s) : Inv (approveSlots s evm I) := by
  unfold Inv totalBalances at *
  rw [totalSupplyVal_approveSlots s evm I hca, hInv]
  exact Finset.sum_congr rfl (fun a _ => (balOf_approveSlots s evm I hca a).symm)

end Approve

/-! ## `transferFrom` preserves the invariant

`transferFrom` does everything `transfer` does — move `value` from `from` to `to` — plus a write to
the `allowance[from][msg.sender]` slot, which `AllowClean` makes disjoint from all balance slots
and from `totalSupply`.  So the balance-conservation argument is identical, with one extra
disjoint write to frame past. -/

section TransferFrom

variable (s : SlotMap) (E I : ExecutionEnv)

/-- The recipient's pre-balance under `transferFrom`, read through the allowance and `from` writes. -/
theorem transferFromToBalanceOf_toNat
    (hca : AllowClean (AccountAddress.ofNat (transferFromFromWord I).toNat) E.source)
    (hcf : BalClean (AccountAddress.ofNat (transferFromFromWord I).toNat))
    (hft : AccountAddress.ofNat (transferFromFromWord I).toNat ≠
      AccountAddress.ofNat (transferFromToWord I).toNat) :
    (transferFromToBalanceOf s E I).toNat =
      balOf s (AccountAddress.ofNat (transferFromToWord I).toNat) := by
  unfold transferFromToBalanceOf transferFromAfterBalanceSlots transferFromAllowanceSlots balOf
  rw [SlotMap.load_store_ne _ _
      (by simpa [transferFromToSlot, transferFromFromSlot] using hcf.unshared _ hft.symm),
    SlotMap.load_store_ne _ _
      (by simpa [transferFromToSlot, transferFromAllowanceSlot] using
        (hca.ne_balanceOf (AccountAddress.ofNat (transferFromToWord I).toNat)).symm)]
  rfl

/-- The `from`-balance debit value: `balOf s from - value` (read past the allowance write). -/
theorem transferFromBalanceDebitOf_toNat
    (hca : AllowClean (AccountAddress.ofNat (transferFromFromWord I).toNat) E.source) :
    (transferFromBalanceDebitOf (transferFromAllowanceSlots s E I) I).toNat =
      balOf s (AccountAddress.ofNat (transferFromFromWord I).toNat) -
        (transferFromValueWord I).toNat := by
  have hval : transferFromFromBalanceOf (transferFromAllowanceSlots s E I) I =
      transferFromFromBalanceOf s I := by
    unfold transferFromFromBalanceOf transferFromAllowanceSlots
    rw [SlotMap.load_store_ne _ _
      (by simpa [transferFromFromSlot, transferFromAllowanceSlot] using
        (hca.ne_balanceOf (AccountAddress.ofNat (transferFromFromWord I).toNat)).symm)]
  unfold transferFromBalanceDebitOf
  rw [hval]
  exact ulit_toNat' _ (lt_of_le_of_lt (Nat.sub_le _ _) (transferFromFromBalanceOf s I).val.isLt)

/-- Recipient's post-balance under `transferFrom`: `balOf s to + value`. -/
theorem balOf_transferFromPostSlots_to
    (hca : AllowClean (AccountAddress.ofNat (transferFromFromWord I).toNat) E.source)
    (hcf : BalClean (AccountAddress.ofNat (transferFromFromWord I).toNat))
    (hft : AccountAddress.ofNat (transferFromFromWord I).toNat ≠
      AccountAddress.ofNat (transferFromToWord I).toNat)
    (hfit : transferFromNewToNatOf s E I < UInt256.size) :
    balOf (transferFromPostSlots s E I) (AccountAddress.ofNat (transferFromToWord I).toNat) =
      balOf s (AccountAddress.ofNat (transferFromToWord I).toNat) +
        (transferFromValueWord I).toNat := by
  rw [balOf, show erc20BalanceOfSlot (KeyValue.address (AccountAddress.ofNat (transferFromToWord I).toNat))
        = transferFromToSlot I from rfl]
  unfold transferFromPostSlots
  rw [SlotMap.load_store_self, transferFromNewToWordOf_toNat s E I hfit, transferFromNewToNatOf,
    transferFromToBalanceOf_toNat s E I hca hcf hft]

/-- Sender's (`from`) post-balance under `transferFrom`: `balOf s from - value`. -/
theorem balOf_transferFromPostSlots_from
    (hca : AllowClean (AccountAddress.ofNat (transferFromFromWord I).toNat) E.source)
    (hct : BalClean (AccountAddress.ofNat (transferFromToWord I).toNat))
    (hft : AccountAddress.ofNat (transferFromFromWord I).toNat ≠
      AccountAddress.ofNat (transferFromToWord I).toNat) :
    balOf (transferFromPostSlots s E I) (AccountAddress.ofNat (transferFromFromWord I).toNat) =
      balOf s (AccountAddress.ofNat (transferFromFromWord I).toNat) -
        (transferFromValueWord I).toNat := by
  rw [balOf]
  unfold transferFromPostSlots
  rw [SlotMap.load_store_ne _ _
    (by simpa [transferFromToSlot, transferFromFromSlot] using hct.unshared _ hft)]
  unfold transferFromAfterBalanceSlots
  rw [show erc20BalanceOfSlot (KeyValue.address (AccountAddress.ofNat (transferFromFromWord I).toNat))
        = transferFromFromSlot I from rfl,
    SlotMap.load_store_self, transferFromBalanceDebitOf_toNat s E I hca]

/-- Any third party's balance is untouched by `transferFrom`. -/
theorem balOf_transferFromPostSlots_other
    (hca : AllowClean (AccountAddress.ofNat (transferFromFromWord I).toNat) E.source)
    (hcf : BalClean (AccountAddress.ofNat (transferFromFromWord I).toNat))
    (hct : BalClean (AccountAddress.ofNat (transferFromToWord I).toNat)) (a : AccountAddress)
    (hfrom : a ≠ AccountAddress.ofNat (transferFromFromWord I).toNat)
    (hto : a ≠ AccountAddress.ofNat (transferFromToWord I).toNat) :
    balOf (transferFromPostSlots s E I) a = balOf s a := by
  rw [balOf, balOf]
  unfold transferFromPostSlots transferFromAfterBalanceSlots transferFromAllowanceSlots
  rw [SlotMap.load_store_ne _ _ (by simpa [transferFromToSlot] using hct.unshared a hto),
    SlotMap.load_store_ne _ _ (by simpa [transferFromFromSlot] using hcf.unshared a hfrom),
    SlotMap.load_store_ne _ _
      (by simpa [transferFromAllowanceSlot] using (hca.ne_balanceOf a).symm)]

/-- **Pointwise balance effect of `transferFrom`** between distinct accounts. -/
theorem balOf_transferFromPostSlots
    (hca : AllowClean (AccountAddress.ofNat (transferFromFromWord I).toNat) E.source)
    (hcf : BalClean (AccountAddress.ofNat (transferFromFromWord I).toNat))
    (hct : BalClean (AccountAddress.ofNat (transferFromToWord I).toNat))
    (hft : AccountAddress.ofNat (transferFromFromWord I).toNat ≠
      AccountAddress.ofNat (transferFromToWord I).toNat)
    (hfit : transferFromNewToNatOf s E I < UInt256.size) :
    balOf (transferFromPostSlots s E I) =
      Function.update
        (Function.update (balOf s) (AccountAddress.ofNat (transferFromFromWord I).toNat)
          (balOf s (AccountAddress.ofNat (transferFromFromWord I).toNat) -
            (transferFromValueWord I).toNat))
        (AccountAddress.ofNat (transferFromToWord I).toNat)
        (balOf s (AccountAddress.ofNat (transferFromToWord I).toNat) +
          (transferFromValueWord I).toNat) := by
  funext a
  by_cases hat : a = AccountAddress.ofNat (transferFromToWord I).toNat
  · subst hat
    rw [Function.update_self, balOf_transferFromPostSlots_to s E I hca hcf hft hfit]
  · by_cases haf : a = AccountAddress.ofNat (transferFromFromWord I).toNat
    · subst haf
      rw [Function.update_of_ne hat, Function.update_self,
        balOf_transferFromPostSlots_from s E I hca hct hft]
    · rw [Function.update_of_ne hat, Function.update_of_ne haf,
        balOf_transferFromPostSlots_other s E I hca hcf hct a haf hat]

theorem totalSupplyVal_transferFromPostSlots
    (hca : AllowClean (AccountAddress.ofNat (transferFromFromWord I).toNat) E.source)
    (hcf : BalClean (AccountAddress.ofNat (transferFromFromWord I).toNat))
    (hct : BalClean (AccountAddress.ofNat (transferFromToWord I).toNat)) :
    totalSupplyVal (transferFromPostSlots s E I) = totalSupplyVal s := by
  unfold totalSupplyVal transferFromPostSlots transferFromAfterBalanceSlots
    transferFromAllowanceSlots
  rw [SlotMap.load_store_ne _ _ (by simpa [transferFromToSlot] using hct.ne_supply.symm),
    SlotMap.load_store_ne _ _ (by simpa [transferFromFromSlot] using hcf.ne_supply.symm),
    SlotMap.load_store_ne _ _ (by simpa [transferFromAllowanceSlot] using hca.ne_supply.symm)]

/-! ### Self-transfer (`from = to`) -/

theorem transferFromToSlot_eq_of_self
    (hself : AccountAddress.ofNat (transferFromFromWord I).toNat =
      AccountAddress.ofNat (transferFromToWord I).toNat) :
    transferFromToSlot I = transferFromFromSlot I := by
  simp only [transferFromToSlot, transferFromFromSlot, hself]

/-- A self-`transferFrom` credits back exactly what it debited. -/
theorem transferFromNewToNatOf_of_self
    (hca : AllowClean (AccountAddress.ofNat (transferFromFromWord I).toNat) E.source)
    (hself : AccountAddress.ofNat (transferFromFromWord I).toNat =
      AccountAddress.ofNat (transferFromToWord I).toNat)
    (henough : (transferFromValueWord I).toNat ≤
      balOf s (AccountAddress.ofNat (transferFromFromWord I).toNat)) :
    transferFromNewToNatOf s E I = balOf s (AccountAddress.ofNat (transferFromFromWord I).toNat) := by
  rw [transferFromNewToNatOf, transferFromToBalanceOf, transferFromToSlot_eq_of_self I hself,
    transferFromAfterBalanceSlots, SlotMap.load_store_self,
    transferFromBalanceDebitOf_toNat s E I hca]
  omega

/-- **Pointwise balance effect of a self-`transferFrom`**: no balance changes. -/
theorem balOf_transferFromPostSlots_self
    (hca : AllowClean (AccountAddress.ofNat (transferFromFromWord I).toNat) E.source)
    (hcf : BalClean (AccountAddress.ofNat (transferFromFromWord I).toNat))
    (hself : AccountAddress.ofNat (transferFromFromWord I).toNat =
      AccountAddress.ofNat (transferFromToWord I).toNat)
    (henough : (transferFromValueWord I).toNat ≤
      balOf s (AccountAddress.ofNat (transferFromFromWord I).toNat)) :
    balOf (transferFromPostSlots s E I) = balOf s := by
  funext a
  by_cases ha : a = AccountAddress.ofNat (transferFromFromWord I).toNat
  · subst ha
    have hfit : transferFromNewToNatOf s E I < UInt256.size := by
      rw [transferFromNewToNatOf_of_self s E I hca hself henough]
      exact Fin.isLt _
    rw [balOf]
    unfold transferFromPostSlots
    rw [show erc20BalanceOfSlot
          (KeyValue.address (AccountAddress.ofNat (transferFromFromWord I).toNat))
        = transferFromToSlot I from (transferFromToSlot_eq_of_self I hself).symm]
    rw [SlotMap.load_store_self, transferFromNewToWordOf_toNat s E I hfit,
      transferFromNewToNatOf_of_self s E I hca hself henough]
  · rw [balOf, balOf]
    unfold transferFromPostSlots transferFromAfterBalanceSlots transferFromAllowanceSlots
    rw [transferFromToSlot_eq_of_self I hself]
    rw [SlotMap.load_store_ne _ _ (by simpa [transferFromFromSlot] using hcf.unshared a ha),
      SlotMap.load_store_ne _ _ (by simpa [transferFromFromSlot] using hcf.unshared a ha),
      SlotMap.load_store_ne _ _
        (by simpa [transferFromAllowanceSlot] using (hca.ne_balanceOf a).symm)]

/-- **`transferFrom` preserves the supply invariant**, for any `from` and `to` (including
    `from = to`), whenever its checks pass. -/
theorem transferFrom_preserves_inv
    (hca : AllowClean (AccountAddress.ofNat (transferFromFromWord I).toNat) E.source)
    (hcf : BalClean (AccountAddress.ofNat (transferFromFromWord I).toNat))
    (hct : BalClean (AccountAddress.ofNat (transferFromToWord I).toNat))
    (henough : (transferFromValueWord I).toNat ≤
      balOf s (AccountAddress.ofNat (transferFromFromWord I).toNat))
    (hfit : transferFromNewToNatOf s E I < UInt256.size)
    (hInv : Inv s) : Inv (transferFromPostSlots s E I) := by
  unfold Inv totalBalances at *
  rw [totalSupplyVal_transferFromPostSlots s E I hca hcf hct, hInv]
  by_cases hself : AccountAddress.ofNat (transferFromFromWord I).toNat =
      AccountAddress.ofNat (transferFromToWord I).toNat
  · rw [balOf_transferFromPostSlots_self s E I hca hcf hself henough]
  · rw [balOf_transferFromPostSlots s E I hca hcf hct hself hfit]
    exact (sum_transfer_eq (balOf s) hself (transferFromValueWord I).toNat henough).symm

end TransferFrom

/-! ## The constructor establishes the invariant (base case)

`constructor(initialSupply)` mints `initialSupply` to the deployer and sets `totalSupply`
(`erc20CtorSlots`, from `Examples/ERC20/Correct`).  From a fresh deploy state (all balances zero)
the result satisfies `Inv`: the only non-zero balance is the deployer's, equal to
`totalSupply`. -/

section Constructor

variable (s : SlotMap) (E : ExecutionEnv)

/-- A single mint to `x` of a state with otherwise-zero balances sums to that mint. -/
theorem totalBalances_update_zero {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℕ) (x : α)
    (v : ℕ) (hz : ∀ a, a ≠ x → f a = 0) :
    (∑ a, Function.update f x v a) = v := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ x),
    Finset.sum_eq_zero (fun a ha => hz a (by simpa using (Finset.mem_sdiff.mp ha).2)), Nat.add_zero]

theorem balOf_erc20CtorSlots (v : UInt256) (hsup : SupplyClean) (hcd : BalClean E.source) :
    balOf (erc20CtorSlots s E v) = Function.update (balOf s) E.source v.toNat := by
  funext a
  by_cases ha : a = E.source
  · subst ha
    rw [balOf]
    unfold erc20CtorSlots erc20CtorBalanceSlots
    rw [SlotMap.load_store_ne _ _ hcd.ne_supply, SlotMap.load_store_self, Function.update_self]
  · rw [Function.update_of_ne ha, balOf, balOf]
    unfold erc20CtorSlots erc20CtorBalanceSlots
    rw [SlotMap.load_store_ne _ _ (hsup a), SlotMap.load_store_ne _ _ (hcd.unshared a ha)]

theorem totalSupplyVal_erc20CtorSlots (v : UInt256) :
    totalSupplyVal (erc20CtorSlots s E v) = v.toNat := by
  unfold totalSupplyVal erc20CtorSlots
  rw [SlotMap.load_store_self]

/-- **The constructor establishes `Inv`** from a fresh (all-balances-zero) deploy state. -/
theorem constructor_establishes_inv (v : UInt256) (hsup : SupplyClean)
    (hcd : BalClean E.source)
    (hzero : ∀ a, balOf s a = 0) : Inv (erc20CtorSlots s E v) := by
  unfold Inv totalBalances
  rw [totalSupplyVal_erc20CtorSlots s E v, balOf_erc20CtorSlots s E v hsup hcd,
    totalBalances_update_zero (balOf s) E.source v.toNat (fun a _ => hzero a)]

end Constructor

end ERC20
