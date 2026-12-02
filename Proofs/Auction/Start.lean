import Proofs.Auction.Initialize
import Proofs.Auction.Bytecode

/-!
# Nouns auction house — the fixed parameters and the guard, from deployment on

`Proofs.Auction.Bytecode` proves the fixed parameters and the reentrancy guard for a contract
that is initialized.  This file adds the time before `initialize`.

`StartInv` holds of a contract with empty storage (`startInv_of_zero`) and is kept by every
message call (`auction_call_keeps_start`).  It says that the contract is in one of two states:

* `Unset`: not initialized, and `nouns`, `weth` and `duration` are zero;
* `GuardInv 1`: initialized, with the guard free.

So, from deployment on and between message calls: `nouns`, `weth` and `duration` are zero until
`initialize` has run, `_initializing` is not set, and an initialized contract has `_status = 1`.

Before `initialize` the contract is less protected than after it: the stored owner is zero, and
`initialize` is not behind the guard.  The proof does not assume that nothing else runs in that
time.  A function other than `initialize` writes only the plain variables and `_status`, which
`Unset` does not read; and the code it calls may initialize the contract, in which case the guard
is free when that code returns.
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach CallDepth

namespace Auction

variable {fork : Ethereum.Fork}

/-! ## The invariant on the slots -/

/-- **Before `initialize`.**  The contract is not initialized, and `nouns` (201), `weth` (202)
and `duration` (206) are zero. -/
def Unset (f : Slots) : Prop :=
  Uninit f ∧ f ⟨201⟩ = ⟨0⟩ ∧ f ⟨202⟩ = ⟨0⟩ ∧ f ⟨206⟩ = ⟨0⟩

/-- **From deployment on.**  The contract is not initialized yet, or it is initialized and the
guard is free. -/
def StartInv (f : Slots) : Prop :=
  Unset f ∨ GuardInv ⟨1⟩ f

/-- A contract whose slots are all zero is in the state `Unset`. -/
theorem unset_of_zero {f : Slots} (h : ∀ k, f k = ⟨0⟩) : Unset f :=
  ⟨⟨by rw [h]; decide, by rw [h]; decide⟩, h _, h _, h _⟩

/-- A contract whose slots are all zero satisfies `StartInv`. -/
theorem startInv_of_zero {f : Slots} (h : ∀ k, f k = ⟨0⟩) : StartInv f :=
  Or.inl (unset_of_zero h)

/-- A write to a plain slot or to `_status` keeps `Unset`. -/
theorem Unset.update {f : Slots} (h : Unset f) {k : UInt256} (x : UInt256)
    (hk : PlainSlot k ∨ k = ⟨101⟩) : Unset (Function.update f k x) := by
  have h0 : k ≠ ⟨0⟩ := by
    rcases hk with hk | rfl
    · exact hk.ne_zero
    · decide
  have hf : k ≠ ⟨201⟩ ∧ k ≠ ⟨202⟩ ∧ k ≠ ⟨206⟩ := by
    rcases hk with hk | rfl
    · exact hk.ne_fixed
    · decide
  unfold Unset Uninit
  rw [Function.update_of_ne (Ne.symm h0), Function.update_of_ne (Ne.symm hf.1),
    Function.update_of_ne (Ne.symm hf.2.1), Function.update_of_ne (Ne.symm hf.2.2)]
  exact h

/-- A write to a plain slot keeps `StartInv`. -/
theorem StartInv.update {f : Slots} (h : StartInv f) {k : UInt256} (x : UInt256)
    (hk : PlainSlot k) : StartInv (Function.update f k x) :=
  h.imp (fun hu => hu.update x (Or.inl hk)) (fun hg => hg.update x hk)

/-- Releasing the guard keeps `StartInv`. -/
theorem StartInv.exit {f : Slots} (h : StartInv f) :
    StartInv (Function.update f ⟨101⟩ ⟨1⟩) :=
  h.imp (fun hu => hu.update ⟨1⟩ (Or.inr rfl)) (fun hg => hg.set ⟨1⟩)

/-- What `StartInv` says about an initialized contract: the guard is free. -/
theorem StartInv.guard_free {f : Slots} (h : StartInv f) (hinit : Initialized f) :
    f ⟨101⟩ = ⟨1⟩ := by
  rcases h with hu | hg
  · exact absurd hinit hu.1.not_initialized
  · exact hg.2

/-- What `StartInv` says about a contract that is not initialized: `nouns`, `weth` and `duration`
are zero. -/
theorem StartInv.params_zero {f : Slots} (h : StartInv f) (hinit : ¬ Initialized f) :
    f ⟨201⟩ = ⟨0⟩ ∧ f ⟨202⟩ = ⟨0⟩ ∧ f ⟨206⟩ = ⟨0⟩ := by
  rcases h with hu | hg
  · exact hu.2
  · exact absurd hg.1 hinit

/-! ## The specification -/

section Spec

variable {a : AccountAddress} {code : ByteArray} {I : ExecutionEnv}

/-- **A guarded body, before `initialize`.**  The body writes plain variables and `_status`, which
`Unset` does not read.  The code it calls keeps `StartInv` by hypothesis: if that code initializes
the contract, the guard is free afterwards, and the body sets `_status = 1` at its end. -/
theorem guarded_block_unset (hcode0 : code.size ≠ 0) (howner : I.codeOwner = a)
    (hrely : CallsPreserve a code (slotProp StartInv) (I.depth.val + 1))
    {mid : List Stmt} (hmid : EffectsBlock auctionContract storageNames PlainRef RawData mid)
    (hstr : StraightBlock mid) {stele : Frame} {evm evm' : EVM.State}
    {r : ExecResult} (hc : stele.contract = auctionContract)
    (hns : NoShadow storageNames stele.locals) (hok : Ok a code Unset I evm)
    (h : ExecBlock fork auctionConfig stele evm (guardEnter ++ (mid ++ [guardExit])) r)
    (hr : resultState? r = some evm') :
    Ok a code StartInv I evm' := by
  -- require(_status != 2)
  rcases execBlock_require_cons h with rfl | ⟨-, h⟩
  · simp at hr
  -- _status = 2
  rcases execBlock_assign_cons h with rfl | rfl | ⟨v, fr, evm₁, hv, hassign, h⟩
  · simp at hr
  · simp at hr
  have hv2 : v = .int (Int.ofNat (⟨2⟩ : UInt256).toNat) := by
    simp only [entered, evalExpr?, pure] at hv
    cases hv
    rfl
  subst hv2
  obtain ⟨rfl, rfl⟩ := assign_status_value hc hns ⟨2⟩ hassign
  have hok₁ : Ok a code StartInv I
      (Stele.EVM.storageStore evm evm.executionEnv.codeOwner ⟨101⟩ ⟨2⟩) :=
    hok.storageStore hcode0 howner ⟨101⟩ ⟨2⟩ (Or.inl (hok.slots.update ⟨2⟩ (Or.inr rfl)))
  -- the middle part, then `_status = 1`
  rcases execBlock_append_inv (s₁ := mid) (s₂ := [guardExit]) h with
    ⟨f₁, e₁, hm, hlast⟩ | ⟨hm, hterm⟩
  · obtain ⟨hc₁, hns₁, hR⟩ := ExecBlock.effects
      (rules (fork := fork) (S := StartInv)
        (fun hc hns href h => assign_plainRef hc hns href h)
        (fun f k w hk hS => hS.update w hk) hcode0 howner hrely) hm hc hns hmid
    have hok₂ := hR hok₁
    rcases execBlock_assign_cons hlast with rfl | rfl | ⟨v', fr', evm₂, hv', hassign', hnil⟩
    · simp at hr
    · simp at hr
    have hv1 : v' = .int (Int.ofNat (⟨1⟩ : UInt256).toNat) := by
      simp only [notEntered, evalExpr?, pure] at hv'
      cases hv'
      rfl
    subst hv1
    obtain ⟨rfl, rfl⟩ := assign_status_value hc₁ hns₁ ⟨1⟩ hassign'
    cases hnil
    simp only [resultState?_ok, Option.some.injEq] at hr
    subst hr
    exact hok₂.storageStore hcode0 howner ⟨101⟩ ⟨1⟩ hok₂.slots.exit
  · obtain ⟨f, rfl⟩ := (ExecBlock.falls hm hstr).ok_of_state hr
    exact absurd rfl (hterm _ _)

end Spec

/-- The properties proved together: `StartInv`, and the two states of the guard of an initialized
contract. -/
def startFamily : Option Bool → Storage → Prop
  | none => slotProp StartInv
  | some taken => guardFamily taken

/-- **Every run of the specification keeps `StartInv`**, provided the message calls it makes keep
`StartInv` and the two states of the guard.  On a contract that is not initialized, `initialize`
either reverts or leaves the contract initialized with the guard free; every other function
leaves `Unset` or `GuardInv 1`. -/
theorem auction_spec_preserves_start (a : AccountAddress) {code : ByteArray}
    (hcode0 : code.size ≠ 0) :
    SpecPreservesAll auctionConfig auctionContract ∅ a code startFamily := by
  intro i fork σ σ₀ g A I frame final ret rc howner hσ hrely hexec
  cases i with
  | some taken =>
    exact auction_spec_preserves_guard a hcode0 taken fork σ σ₀ g A I frame final ret rc howner
      hσ (fun j => hrely (some j)) hexec
  | none =>
    replace hσ : Holds a code (slotProp StartInv) σ := hσ
    have hstart : StartInv (slotsOf σ a) := hσ.2
    rcases hstart with hunset | hguard
    · -- the contract is not initialized
      suffices h : Ok a code StartInv I final from h.2
      cases hexec with
      | intro hsel hsig hdec hst hbody =>
        subst hsig hst
        rw [selectorDispatchMsg_eq_dispatchList] at hsel
        have hmem := dispatchList_some_mem hsel
        have hns := noShadow_callargs hmem hdec
        have hrelyStart : CallsPreserve a code (slotProp StartInv) (I.depth.val + 1) :=
          hrely none
        have hholds : Holds a code (slotProp Unset) σ := ⟨hσ.1, hunset⟩
        rcases effects_plain_transition (W := PlainRef) (fun _ h => h) hmem with
          rfl | rfl | rfl | rfl | heff
        · -- initialize
          obtain ⟨r, hb, hr⟩ := execFuncBody_block hbody
          obtain ⟨hrun', -, hinit, hstatus, -⟩ := initialize_run (T := totalEth σ) hcode0 howner
            (h := hb) (hr := hr.trans (resultState?_returned _ _ _))
            (hrun := by exact ⟨rfl, le_refl _, hσ.1⟩) (huninit := by exact hunset.1) (hns := hns)
          exact ⟨hrun'.env, hrun'.code, Or.inr ⟨hinit, hstatus⟩⟩
        · -- createBid
          obtain ⟨r, hb, hr⟩ := execFuncBody_block hbody
          rw [createBid_body] at hb
          exact guarded_block_unset hcode0 howner hrelyStart
            (effects_createBidMid (fun _ h => h)) straight_createBidMid rfl hns
            ⟨rfl, hholds⟩ hb (hr.trans (resultState?_returned _ _ _))
        · -- settleCurrentAndCreateNewAuction
          obtain ⟨r, hb, hr⟩ := execFuncBody_block hbody
          rw [settleAndCreate_body] at hb
          have hr' := hr.trans (resultState?_returned _ _ _)
          rcases execBlock_require_cons hb with rfl | ⟨-, hb⟩
          · simp at hr'
          exact guarded_block_unset hcode0 howner hrelyStart
            (effects_settleAndCreateMid (fun _ h => h)) straight_settleAndCreateMid rfl hns
            ⟨rfl, hholds⟩ hb hr'
        · -- settleAuction
          obtain ⟨r, hb, hr⟩ := execFuncBody_block hbody
          rw [settleAuction_body] at hb
          have hr' := hr.trans (resultState?_returned _ _ _)
          rcases execBlock_require_cons hb with rfl | ⟨-, hb⟩
          · simp at hr'
          rcases execBlock_require_cons hb with rfl | ⟨-, hb⟩
          · simp at hr'
          exact guarded_block_unset hcode0 howner hrelyStart
            (effects_settleAuctionMid (fun _ h => h)) straight_settleAuctionMid rfl hns
            ⟨rfl, hholds⟩ hb hr'
        · -- the other functions write plain variables only
          exact ExecFuncBody.effects_returned
            (rules (fork := fork) (S := StartInv)
              (fun hc hns href h => assign_plainRef hc hns href h)
              (fun f k x hk hS => hS.update x hk) hcode0 howner hrelyStart)
            hbody rfl hns heff ⟨rfl, hσ⟩
      | fallback _ _ hfb _ _ _ _ =>
        rw [show auctionContract.fallback = none from rfl] at hfb
        cases hfb
      | receive hrecv _ _ _ _ =>
        have hnone : receiveDispatchMsg auctionContract I.calldata = none := by
          unfold receiveDispatchMsg; split <;> rfl
        rw [hnone] at hrecv
        cases hrecv
    · -- the contract is initialized and the guard is free
      have hfree := auction_spec_preserves_guard a hcode0 false fork σ σ₀ g A I frame final ret rc
        howner ⟨hσ.1, hguard⟩ (fun j => hrely (some j)) hexec
      exact ⟨hfree.1, Or.inr hfree.2⟩

/-! ## The bytecode -/

/-- Every message call, at any depth, keeps `StartInv` and the two states of the guard. -/
theorem auction_calls_preserve_start (a : AccountAddress) (i : Option Bool) :
    CallsPreserve a auctionBytecode (startFamily i) 0 :=
  calls_preserve_all_of_refinement auctionBytecode_size_ne_zero auctionBytecode_size_ne_23
    auctionCorrect (auction_spec_preserves_start a auctionBytecode_size_ne_zero) i

/-- **Every message call keeps `StartInv`.**  Let the account `a` hold the auction house bytecode
and be, in `σ`, either not initialized with `nouns`, `weth` and `duration` zero, or initialized
with `_status = 1`.  Then the same holds in the account map returned by any message call `Θ`:
whoever the recipient `r` is, whatever code runs, at any depth, with any sender, value, gas and
calldata.  (If the call is sent to the auction house itself, its calldata is shorter than
`2^256` bytes, as for every call the EVM makes.) -/
theorem auction_call_keeps_start {fork : Fork} {a : AccountAddress}
    {σ σ₀ σ' : AccountMap} {A A' : Substate} {s o r : AccountAddress} {g g' p v v' : UInt256}
    {dat out : ByteArray} {e : Fin 1025} {H : BlockHeader} {blobVersionedHashes : List ByteArray}
    {blocks : ProcessedBlocks} {wr z : Bool}
    (hd : r = a → dat.size < UInt256.size)
    (hσ : AuctionHolds a StartInv σ)
    (hΘ : Θ fork σ σ₀ A s o r (toExecute fork σ r) g p v v' dat e H blobVersionedHashes blocks
      wr = (σ', g', A', z, out)) :
    AuctionHolds a StartInv σ' :=
  auction_calls_preserve_start a none fork σ σ₀ A s o r g p v v' dat e H blobVersionedHashes
    blocks wr σ' g' A' z out (Nat.zero_le _) hd hσ hΘ

end Auction
