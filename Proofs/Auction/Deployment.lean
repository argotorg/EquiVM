import Proofs.Auction.EscrowStart
import Proofs.Auction.EscrowBytecode
import Benchmarks.Auction.Constructor

/-!
# Nouns auction house — the invariants from deployment on

The three invariants, for the bytecode, starting from the deployment of the contract and not from
an initialized contract.

* `auction_deployed`: a contract creation that runs the auction house creation code and succeeds
  leaves an account that holds the runtime bytecode and has empty storage (`Deployed`).
* `Deployed.full`: such an account satisfies `Full`.
* `auction_call_keeps_full`, `auction_create_keeps_full`: every message call and every contract
  creation keeps `Full`.
* `auction_invariants_after_deployment`: so after any sequence of message calls and contract
  creations that follows the deployment (`Trace`),
  - an auction that is not settled has its amount covered by the balance of the contract;
  - if the contract is initialized, the guard is free;
  - if the contract is not initialized, `nouns`, `weth` and `duration` are zero.
* `Trace.fixed`: once the contract is initialized, `nouns`, `weth` and `duration` never change and
  the contract stays initialized.
* `auction_invariants_from_creation`: the first and the fourth together.

No assumption is made about storage slots or hashes, about who calls the contract before
`initialize`, or about the code of other accounts.
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach CallDepth

namespace Auction

/-! ## Message calls and contract creations keep `Full` -/

/-- Every message call, at any depth, keeps `Full` and the three phases of an initialized
contract. -/
theorem auction_calls_keep_full {T : ℕ} (hT : T < UInt256.size) (a : AccountAddress)
    (H : BlockHeader) : CallsKeep a auctionBytecode H T (FullQ (nowOf H)) 0 :=
  calls_keep_of_refinement balanceLocality auctionBytecode_size_ne_zero
    auctionBytecode_size_ne_23 hT (fun i => fullQ_mono _ i) auctionCorrect
    (auction_spec_keeps_full ethConserved hT a auctionBytecode_size_ne_zero H)

/-- **Every message call keeps `Full`.**  Let the account `a` hold the auction house bytecode and
satisfy `Full (nowOf H)` in `σ`: it is not initialized and owes nothing, or it is initialized and
at rest.  Then the same holds in the account map returned by any message call `Θ` in the block
`H`: whoever the recipient `r` is, whatever code runs, at any depth, with any gas and calldata.

The call is sent by an account other than `a` that holds the value, and the total balance of all
accounts is below `2^256`. -/
theorem auction_call_keeps_full {fork : Fork}
    {a : AccountAddress} {σ σ₀ σ' : AccountMap} {A A' : Substate} {s o r : AccountAddress}
    {g g' p v : UInt256} {dat out : ByteArray} {e : Fin 1025} {H : BlockHeader}
    {blobVersionedHashes : List ByteArray} {blocks : ProcessedBlocks} {wr z : Bool}
    (htotal : totalEth σ < UInt256.size) (hv : v.toNat ≤ balOf σ s) (hs : s ≠ a)
    (hd : r = a → dat.size < UInt256.size)
    (hσ : AuctionHoldsB a (Full (nowOf H)) σ)
    (hΘ : Θ fork σ σ₀ A s o r (toExecute fork σ r) g p v v dat e H blobVersionedHashes blocks
      wr = (σ', g', A', z, out)) :
    AuctionHoldsB a (Full (nowOf H)) σ' := by
  refine auction_calls_keep_full htotal a H none fork σ σ₀ A s o r g p v dat e
    blobVersionedHashes blocks wr σ' g' A' z out (Nat.zero_le _) hd (le_refl _) hv hσ.1 ?_ hΘ
  unfold debitedBal
  rw [if_neg hs]
  exact hσ.2

/-- **Every contract creation keeps `Full`.**  The creation is started by an account other than
`a` that holds the value and whose nonce is not zero (the EVM increments the nonce of the creator
before it runs the creation), and the total balance of all accounts is below `2^256`.  Whatever
the creation code does, `Full` holds of `a` afterwards. -/
theorem auction_create_keeps_full {fork : Fork}
    {a a' : AccountAddress} {σ σ₀ σ' : AccountMap} {A A' : Substate} {s o : AccountAddress}
    {g g' p v : UInt256} {i out : ByteArray} {e : Fin 1025} {ζ : Option ByteArray}
    {H : BlockHeader} {blobVersionedHashes : List ByteArray} {blocks : ProcessedBlocks}
    {wr z : Bool}
    (htotal : totalEth σ < UInt256.size) (hv : v.toNat ≤ balOf σ s) (hs : s ≠ a)
    (hnonce : ∀ ac, σ.get? s = some ac → ac.nonce ≠ ⟨0⟩)
    (hσ : AuctionHoldsB a (Full (nowOf H)) σ)
    (hΛ : Lambda fork σ σ₀ A s o g p v i e ζ H blobVersionedHashes blocks wr =
      (a', σ', g', A', z, out)) :
    AuctionHoldsB a (Full (nowOf H)) σ' := by
  have hch := (loc_all (acc := a) (H := H) htotal 1025).2 fork σ σ₀ A s o g p v i e ζ
    blobVersionedHashes blocks wr a' σ' g' A' z out (Nat.zero_le _) hs hnonce (le_refl _) hv hΛ
  refine holdsB_of_changes (P := FullQ (nowOf H) none) auctionBytecode_size_ne_zero htotal
    (fullQ_mono _ none) ?_ hσ hch
  intro σ₁ σ₀₁ σ₁' A₁ A₁' s₁ o₁ g₁ g₁' p₁ v₁ d₁ out₁ e₁ bvh₁ blocks₁ w₁ z₁ fork₁ _ hsz hs₁ hv₁
    htot₁ hσ₁ hΘ₁
  refine auction_calls_keep_full htotal a H none fork₁ σ₁ σ₀₁ A₁ s₁ o₁ a g₁ p₁ v₁ d₁ e₁ bvh₁
    blocks₁ w₁ σ₁' g₁' A₁' z₁ out₁ (Nat.zero_le _) (fun _ => hsz) htot₁ hv₁ hσ₁.1 ?_ hΘ₁
  unfold debitedBal
  rw [if_neg hs₁]
  exact hσ₁.2

/-- A contract creation preserves a property of the storage of `a` that every message call
preserves.  The hypotheses are those of `auction_create_keeps_full`. -/
theorem auction_create_preserves {P : Storage → Prop} {a : AccountAddress}
    (hP : CallsPreserve a auctionBytecode P 0) {fork : Fork}
    {a' : AccountAddress} {σ σ₀ σ' : AccountMap} {A A' : Substate} {s o : AccountAddress}
    {g g' p v : UInt256} {i out : ByteArray} {e : Fin 1025} {ζ : Option ByteArray}
    {H : BlockHeader} {blobVersionedHashes : List ByteArray} {blocks : ProcessedBlocks}
    {wr z : Bool}
    (htotal : totalEth σ < UInt256.size) (hv : v.toNat ≤ balOf σ s) (hs : s ≠ a)
    (hnonce : ∀ ac, σ.get? s = some ac → ac.nonce ≠ ⟨0⟩)
    (hσ : Holds a auctionBytecode P σ)
    (hΛ : Lambda fork σ σ₀ A s o g p v i e ζ H blobVersionedHashes blocks wr =
      (a', σ', g', A', z, out)) :
    Holds a auctionBytecode P σ' := by
  have hch := (loc_all (acc := a) (H := H) htotal 1025).2 fork σ σ₀ A s o g p v i e ζ
    blobVersionedHashes blocks wr a' σ' g' A' z out (Nat.zero_le _) hs hnonce (le_refl _) hv hΛ
  refine holdsB_of_changes (P := fun st _ => P st) auctionBytecode_size_ne_zero htotal
    (fun _ _ _ _ h => h) ?_ hσ hch
  intro σ₁ σ₀₁ σ₁' A₁ A₁' s₁ o₁ g₁ g₁' p₁ v₁ d₁ out₁ e₁ bvh₁ blocks₁ w₁ z₁ fork₁ _ hsz _ _ _
    hσ₁ hΘ₁
  exact hP fork₁ σ₁ σ₀₁ A₁ s₁ o₁ a g₁ p₁ v₁ v₁ d₁ e₁ H bvh₁ blocks₁ w₁ σ₁' g₁' A₁' z₁ out₁
    (Nat.zero_le _) (fun _ => hsz) hσ₁ hΘ₁

/-! ## Deployment -/

/-- **Just deployed.**  The account `a` holds the auction house bytecode and every storage slot
reads zero. -/
def Deployed (a : AccountAddress) (σ : AccountMap) : Prop :=
  (σ.getD a default).code = auctionBytecode ∧ ∀ k, slotsOf σ a k = ⟨0⟩

/-- A contract that was just deployed satisfies `StartInv`. -/
theorem Deployed.start {a : AccountAddress} {σ : AccountMap} (h : Deployed a σ) :
    AuctionHolds a StartInv σ :=
  ⟨h.1, startInv_of_zero h.2⟩

/-- A contract that was just deployed satisfies `Full`, at any block time and with any balance. -/
theorem Deployed.full {a : AccountAddress} {σ : AccountMap} (h : Deployed a σ) (t : ℕ) :
    AuctionHoldsB a (Full t) σ :=
  ⟨h.1, full_of_zero h.2 t _⟩

/-! ## The contract creation -/

section Creation

variable {fork : Fork}

/-- A run of the one-byte code `0xfe` (the invalid opcode) does not succeed. -/
theorem Xi_invalid_ne_success {σ σ₀ : AccountMap} {g : UInt256} {A : Substate}
    {I : ExecutionEnv} (hcode : I.code = ⟨#[0xfe]⟩)
    {res : AccountMap × UInt256 × Substate} {out : ByteArray} :
    Ξ fork σ σ₀ g A I ≠ .ok (.success res out) := by
  intro h
  have rd0 := RD.initState (fork := fork) (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
    (g := Sat256.ofUInt256 g) (rfl : I.code = I.code)
  have hdec : decode I.code ⟨0⟩ = some (.INVALID, .none) := by
    rw [hcode]
    decide
  rcases RD.reachInvalidHaltXi rd0 hdec with h' | h'
  · have h'' : Ξ fork σ σ₀ g A I = .error .OutOfGass := by simpa using h'
    rw [h''] at h
    cases h
  · have h'' : Ξ fork σ σ₀ g A I = .error .InvalidInstruction := by simpa using h'
    rw [h''] at h
    cases h

/-- **The creation code of the auction house.**  A run that succeeds changes no account and
returns the runtime bytecode. -/
theorem auctionCreation_run {σ σ₀ σ'' : AccountMap} {g g'' : UInt256} {A A'' : Substate}
    {I : ExecutionEnv} {ret : ByteArray}
    (hcode : I.code = auctionCreationBytecode) (hcd : I.calldata = .empty)
    (hperm : I.perm = true)
    (hXi : Ξ fork σ σ₀ g A I = .ok (.success (σ'', g'', A'') ret)) :
    σ'' = σ ∧ ret = auctionBytecode := by
  have hdeploy : auctionConfig.selfDeployment auctionCreationBytecode [] =
      some auctionCreationBytecode := by
    show genSolidityConstructorDeployment [] auctionCreationBytecode [] = _
    simp [genSolidityConstructorDeployment, encodeABIValues?, encodeABIValuesFrom?,
      abiTupleHeadSize?, ByteArray.append_empty]
  have hquiet : ∀ {frame : Frame} {state : EVM.State} {r : Option (List Value)},
      steleCtorExec fork auctionConfig auctionContract [] σ σ₀ g A I
        (.returned frame state r) → state.accountMap = σ := by
    intro frame state r hstele
    cases hstele with
    | intro hst hlen hargs hbody =>
      obtain ⟨r', hb, hr⟩ := execFuncBody_block hbody
      have heq := ExecBlock.quiet_state (N := []) hb (.cons .require .nil)
        (hr.trans (resultState?_returned _ _ _))
      rw [heq, hst]
  cases auctionConstructorCorrect fork (supportedForks_mem fork) σ σ₀ g A I []
      auctionCreationBytecode hdeploy hcode hcd hperm with
  | execution hΞ hstele hequiv hfit =>
    rw [hXi] at hΞ
    subst hΞ
    cases hequiv with
    | success h1 h2 h3 h4 =>
      cases h1
      subst h2
      exact ⟨h3.trans (hquiet hstele), h4⟩
    | successVoidReturn h1 h2 h3 h4 =>
      cases h1
      subst h2
      exact ⟨h3.trans (hquiet hstele), h4⟩
    | revert h1 _ => cases h1
    | invalidHalt h1 _ => cases h1
  | outOfGas hΞ =>
    rw [hXi] at hΞ
    cases hΞ

/-- **Deployment.**  A contract creation that runs the creation code of the auction house and
succeeds leaves, at the new address `a`, an account that holds the runtime bytecode and whose
storage is empty. -/
theorem auction_deployed {σ σ₀ σ' : AccountMap} {A A' : Substate}
    {s o a : AccountAddress} {g g' p v : UInt256} {out : ByteArray} {e : Fin 1025}
    {ζ : Option ByteArray} {H : BlockHeader} {blobVersionedHashes : List ByteArray}
    {blocks : ProcessedBlocks}
    (h : Lambda fork σ σ₀ A s o g p v auctionCreationBytecode e ζ H blobVersionedHashes blocks
      true = (a, σ', g', A', true, out)) :
    Deployed a σ' := by
  unfold Lambda at h
  simp at h
  split at h <;> rename_i hXi
  · simp at h
  · simp at h
  · rename_i σStarStar gStarStar AStarStar returnedData
    simp at h
    rcases h with ⟨ha, hσ, hg, hA, hz⟩
    rw [ha] at hXi
    try rw [ha] at hσ
    try rw [ha] at hz
    clear hA hg ha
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
    -- the creation code returns the runtime bytecode and changes no account
    obtain ⟨hσ'', hret⟩ := auctionCreation_run rfl rfl rfl hXi
    subst hσ hret
    clear hXi hz hF
    -- the storage of the new account is the storage the address had: empty
    have hst : (σStarStar.getD a default).storage = default := by
      rw [hσ'']
      split
      · exact hstorage
      · rw [getD_eq_of_get?_some (get?_insert_self _ _ _)]
        exact hstorage
    refine ⟨?_, fun k => ?_⟩
    · rw [getD_eq_of_get?_some (get?_insert_self _ _ _)]
    · unfold slotsOf
      rw [getD_eq_of_get?_some (get?_insert_self _ _ _)]
      show (σStarStar.getD a default).storage.getD k ⟨0⟩ = ⟨0⟩
      rw [hst]
      rfl

end Creation

/-! ## After deployment -/

/-- **What follows a state `σ` at block time `t`.**  `Trace a t σ t' σ'`: the account map `σ'` at
block time `t'` is reached from `σ` by a sequence of

* message calls,
* contract creations,
* other changes that keep the code and the storage of `a` and do not lower its balance (for
  example a block reward, or gas paid by another account).

The block time does not decrease.  A message call or a contract creation is started by an account
other than `a` that holds the value sent, in a state whose total balance is below `2^256`.  A
message call sent to `a` has calldata shorter than `2^256` bytes, and the nonce of an account
that creates a contract is not zero; both hold for every call and creation the EVM makes. -/
inductive Trace (a : AccountAddress) : ℕ → AccountMap → ℕ → AccountMap → Prop where
  | start (t : ℕ) (σ : AccountMap) : Trace a t σ t σ
  | call {t t₁ : ℕ} {σ σ₁ σ₂ σ₀ : AccountMap} {fork : Fork} {A A' : Substate}
      {s o r : AccountAddress} {g g' p v : UInt256} {dat out : ByteArray} {e : Fin 1025}
      {H : BlockHeader} {blobVersionedHashes : List ByteArray} {blocks : ProcessedBlocks}
      {wr z : Bool} :
      Trace a t σ t₁ σ₁ → t₁ ≤ nowOf H → totalEth σ₁ < UInt256.size → v.toNat ≤ balOf σ₁ s →
      s ≠ a → (r = a → dat.size < UInt256.size) →
      Θ fork σ₁ σ₀ A s o r (toExecute fork σ₁ r) g p v v dat e H blobVersionedHashes blocks wr =
        (σ₂, g', A', z, out) →
      Trace a t σ (nowOf H) σ₂
  | create {t t₁ : ℕ} {σ σ₁ σ₂ σ₀ : AccountMap} {fork : Fork} {A A' : Substate}
      {s o a' : AccountAddress} {g g' p v : UInt256} {i out : ByteArray} {e : Fin 1025}
      {ζ : Option ByteArray} {H : BlockHeader} {blobVersionedHashes : List ByteArray}
      {blocks : ProcessedBlocks} {wr z : Bool} :
      Trace a t σ t₁ σ₁ → t₁ ≤ nowOf H → totalEth σ₁ < UInt256.size → v.toNat ≤ balOf σ₁ s →
      s ≠ a → (∀ ac, σ₁.get? s = some ac → ac.nonce ≠ ⟨0⟩) →
      Lambda fork σ₁ σ₀ A s o g p v i e ζ H blobVersionedHashes blocks wr =
        (a', σ₂, g', A', z, out) →
      Trace a t σ (nowOf H) σ₂
  | other {t t₁ : ℕ} {σ σ₁ σ₂ : AccountMap} :
      Trace a t σ t₁ σ₁ →
      (σ₂.getD a default).code = (σ₁.getD a default).code →
      (σ₂.getD a default).storage = (σ₁.getD a default).storage →
      balOf σ₁ a ≤ balOf σ₂ a →
      Trace a t σ t₁ σ₂

/-- `Full` along a trace. -/
theorem Trace.full {a : AccountAddress} {t t' : ℕ} {σ σ' : AccountMap}
    (h : Trace a t σ t' σ') (hσ : AuctionHoldsB a (Full t) σ) :
    AuctionHoldsB a (Full t') σ' := by
  induction h with
  | start => exact hσ
  | call _ ht htotal hv hs hd hΘ ih =>
    exact auction_call_keeps_full htotal hv hs hd ⟨(ih hσ).1, (ih hσ).2.mono_time ht⟩ hΘ
  | create _ ht htotal hv hs hnonce hΛ ih =>
    exact auction_create_keeps_full htotal hv hs hnonce
      ⟨(ih hσ).1, (ih hσ).2.mono_time ht⟩ hΛ
  | other _ hcode hst hbal ih =>
    have hslots : ∀ {σ₁ σ₂ : AccountMap},
        (σ₂.getD a default).storage = (σ₁.getD a default).storage →
        slotsOf σ₂ a = slotsOf σ₁ a := by
      intro σ₁ σ₂ h
      unfold slotsOf
      rw [h]
    refine ⟨hcode.trans (ih hσ).1, ?_⟩
    rw [hslots hst]
    exact (ih hσ).2.mono_bal hbal

/-- **Once the contract is initialized, the fixed parameters never change.**  If the account `a`
is initialized with `nouns`, `weth` and `duration` equal to `n`, `w`, `d`, it is so after any
trace.  In particular `initialize` cannot run again. -/
theorem Trace.fixed {a : AccountAddress} {t t' : ℕ} {σ σ' : AccountMap} {n w d : UInt256}
    (h : Trace a t σ t' σ') (hσ : AuctionHolds a (FixedInv n w d) σ) :
    AuctionHolds a (FixedInv n w d) σ' := by
  induction h with
  | start => exact hσ
  | call _ _ _ _ _ hd hΘ ih => exact auction_call_preserves_fixed hd (ih hσ) hΘ
  | create _ _ htotal hv hs hnonce hΛ ih =>
    exact auction_create_preserves (auction_calls_preserve_fixed n w d a) htotal hv hs hnonce
      (ih hσ) hΛ
  | other _ hcode hst _ ih => exact (ih hσ).congr hcode.symm hst.symm

/-- **The invariants, from deployment on.**  Let the account `a` be just deployed in `σ`: it holds
the auction house bytecode and its storage is empty.  After any trace from `σ`:

* the account still holds the bytecode;
* **escrow**: if the auction is not settled, the balance is at least `auction.amount`;
* **the guard**: if the contract is initialized, `_status = 1`;
* **the parameters**: if the contract is not initialized, `nouns`, `weth` and `duration` are
  zero. -/
theorem auction_invariants_after_deployment {a : AccountAddress} {t t' : ℕ}
    {σ σ' : AccountMap} (hdep : Deployed a σ) (h : Trace a t σ t' σ') :
    (σ'.getD a default).code = auctionBytecode ∧
      (¬ Settled (slotsOf σ' a) → amountOf (slotsOf σ' a) ≤ balOf σ' a) ∧
      (Initialized (slotsOf σ' a) → slotsOf σ' a ⟨101⟩ = ⟨1⟩) ∧
      (¬ Initialized (slotsOf σ' a) →
        slotsOf σ' a ⟨201⟩ = ⟨0⟩ ∧ slotsOf σ' a ⟨202⟩ = ⟨0⟩ ∧ slotsOf σ' a ⟨206⟩ = ⟨0⟩) := by
  have hfull := h.full (hdep.full t)
  exact ⟨hfull.1, hfull.2.escrow, hfull.2.start.guard_free, hfull.2.start.params_zero⟩

/-- **The invariants, from the contract creation on.**  `auction_deployed` and
`auction_invariants_after_deployment` together: create the contract with the auction house
creation code; then, after any trace from the account map the creation returns, the account at
the new address `a` holds the bytecode, an auction that is not settled has its amount covered by
the balance, an initialized contract has the guard free, and a contract that is not initialized
has `nouns`, `weth` and `duration` zero. -/
theorem auction_invariants_from_creation {fork : Fork} {σ₁ σ₀ σ σ' : AccountMap}
    {A A' : Substate} {s o a : AccountAddress} {g g' p v : UInt256} {out : ByteArray}
    {e : Fin 1025} {ζ : Option ByteArray} {H : BlockHeader}
    {blobVersionedHashes : List ByteArray} {blocks : ProcessedBlocks} {t t' : ℕ}
    (hΛ : Lambda fork σ₁ σ₀ A s o g p v auctionCreationBytecode e ζ H blobVersionedHashes blocks
      true = (a, σ, g', A', true, out))
    (h : Trace a t σ t' σ') :
    (σ'.getD a default).code = auctionBytecode ∧
      (¬ Settled (slotsOf σ' a) → amountOf (slotsOf σ' a) ≤ balOf σ' a) ∧
      (Initialized (slotsOf σ' a) → slotsOf σ' a ⟨101⟩ = ⟨1⟩) ∧
      (¬ Initialized (slotsOf σ' a) →
        slotsOf σ' a ⟨201⟩ = ⟨0⟩ ∧ slotsOf σ' a ⟨202⟩ = ⟨0⟩ ∧ slotsOf σ' a ⟨206⟩ = ⟨0⟩) :=
  auction_invariants_after_deployment (auction_deployed hΛ) h

end Auction
