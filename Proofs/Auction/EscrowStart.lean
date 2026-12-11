import Proofs.Auction.Start

/-!
# Nouns auction house — escrow, from deployment on

`Proofs.Auction.Escrow` proves escrow for a contract that is initialized (`Rest`).  This file adds
the time before `initialize`.

`Full t` holds of a contract with empty storage (`full_of_zero`) and every run of the
specification keeps it (`auction_spec_keeps_full`).  It says that the contract is in one of two
states:

* `Fresh t`: not initialized; `nouns`, `weth`, `duration` and `auction.amount` are zero; and the
  auction, if one was created, ended at the block time `t` or before;
* `Rest t`: initialized, guard free, and the balance covers `auction.amount` unless the auction is
  settled.

In both, an auction that is not settled has its amount covered by the balance (`Full.escrow`).

Before `initialize` the stored owner is zero and `initialize` is not behind the guard.  The proof
does not assume that nothing else runs in that time.  What it uses is that `duration` is still
zero: an auction created then ends in the block that creates it, so `createBid` reverts and
`auction.amount` stays zero.  Settling such an auction pays nothing, and creating one writes
amount zero.  The code these functions call may initialize the contract; `Rest` then holds when
that code returns, and the rest of the function keeps it.
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach CallDepth

namespace Auction

variable {fork : Ethereum.Fork}

/-! ## The invariant on the slots and the balance -/

/-- **Before `initialize`.**  The contract is not initialized and `nouns`, `weth` and `duration`
are zero (`Unset`); `auction.amount` is zero; and `auction.endTime` is at most `t`. -/
def Fresh (t : ℕ) (f : Slots) (_b : ℕ) : Prop :=
  Unset f ∧ amountOf f = 0 ∧ endTimeOf f ≤ t

/-- **Escrow, from deployment on.**  The contract is not initialized yet and owes nothing
(`Fresh`), or it is initialized and at rest (`Rest`). -/
def Full (t : ℕ) (f : Slots) (b : ℕ) : Prop :=
  Fresh t f b ∨ Rest t f b

/-- A contract whose slots are all zero is in the state `Fresh`. -/
theorem fresh_of_zero {f : Slots} (h : ∀ k, f k = ⟨0⟩) (t b : ℕ) : Fresh t f b := by
  refine ⟨unset_of_zero h, ?_, ?_⟩
  · unfold amountOf
    rw [h]
    rfl
  · unfold endTimeOf
    rw [h]
    exact Nat.zero_le _

/-- A contract whose slots are all zero satisfies `Full`. -/
theorem full_of_zero {f : Slots} (h : ∀ k, f k = ⟨0⟩) (t b : ℕ) : Full t f b :=
  Or.inl (fresh_of_zero h t b)

/-- The slots `Fresh` reads. -/
def FreshSlot (k : UInt256) : Prop :=
  k = ⟨0⟩ ∨ k = ⟨201⟩ ∨ k = ⟨202⟩ ∨ k = ⟨206⟩ ∨ k = ⟨208⟩ ∨ k = ⟨210⟩

instance : DecidablePred FreshSlot := fun k => by
  unfold FreshSlot
  infer_instance

instance : DecidablePred AuctionSlot := fun k => by
  unfold AuctionSlot
  infer_instance

/-- `Fresh` reads only the slots of `FreshSlot`, and not the balance. -/
theorem Fresh.congr {t : ℕ} {f f' : Slots} {b : ℕ} (h : Fresh t f b)
    (hsame : ∀ k, FreshSlot k → f' k = f k) (b' : ℕ) : Fresh t f' b' := by
  obtain ⟨⟨⟨h1, h2⟩, h201, h202, h206⟩, hamt, hend⟩ := h
  have e0 : f' ⟨0⟩ = f ⟨0⟩ := hsame _ (Or.inl rfl)
  have e201 : f' ⟨201⟩ = f ⟨201⟩ := hsame _ (Or.inr (Or.inl rfl))
  have e202 : f' ⟨202⟩ = f ⟨202⟩ := hsame _ (Or.inr (Or.inr (Or.inl rfl)))
  have e206 : f' ⟨206⟩ = f ⟨206⟩ := hsame _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have e208 : f' ⟨208⟩ = f ⟨208⟩ := hsame _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have e210 : f' ⟨210⟩ = f ⟨210⟩ := hsame _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  unfold Fresh Unset Uninit amountOf endTimeOf
  rw [e0, e201, e202, e206, e208, e210]
  exact ⟨⟨⟨h1, h2⟩, h201, h202, h206⟩, hamt, hend⟩

/-- A write to a slot that `Fresh` does not read keeps it. -/
theorem Fresh.update {t : ℕ} {f : Slots} {b : ℕ} (h : Fresh t f b) {k : UInt256} (w : UInt256)
    (hk : ¬ FreshSlot k) (b' : ℕ) : Fresh t (Function.update f k w) b' :=
  h.congr (fun k' hk' => Function.update_of_ne (fun he => hk (by rw [← he]; exact hk')) _ _) b'

theorem AdminSlot.not_fresh {k : UInt256} (h : AdminSlot k) : ¬ FreshSlot k := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

/-- A write to an admin slot keeps `Full`. -/
theorem Full.admin {t : ℕ} {f : Slots} {b : ℕ} (h : Full t f b) {k : UInt256} (w : UInt256)
    (hk : AdminSlot k) : Full t (Function.update f k w) b :=
  h.imp (fun hf => hf.update w hk.not_fresh b) (fun hr => (phaseOK t .rest).admin w hk hr)

/-- Releasing the guard keeps `Full`. -/
theorem Full.exit {t : ℕ} {f : Slots} {b : ℕ} (h : Full t f b) :
    Full t (Function.update f ⟨101⟩ ⟨1⟩) b := by
  rcases h with hf | hr
  · exact Or.inl (hf.update ⟨1⟩ (by decide) b)
  · exact Or.inr ((phaseOK t .rest).congr f _ b (Function.update_of_ne (by decide) _ _)
      (by rw [Function.update_self]; exact hr.1.2.symm)
      (fun k hk => Function.update_of_ne
        (by rcases hk with rfl | rfl | rfl | rfl | rfl <;> decide) _ _) hr)

/-- `Full` is kept when the balance grows. -/
theorem Full.mono_bal {t : ℕ} {f : Slots} {b b' : ℕ} (hb : b ≤ b') (h : Full t f b) :
    Full t f b' :=
  h.imp (fun hf => hf.congr (fun _ _ => rfl) b') (fun hr => phaseProp_mono t .rest f hb hr)

/-- `Full` at a later time. -/
theorem Full.mono_time {t t' : ℕ} {f : Slots} {b : ℕ} (h : Full t f b) (ht : t ≤ t') :
    Full t' f b :=
  h.imp (fun hf => ⟨hf.1, hf.2.1, le_trans hf.2.2 ht⟩)
    (fun hr => ⟨hr.1, hr.2.1, fun hs => le_trans (hr.2.2 hs) ht⟩)

/-- **Escrow.**  Under `Full`, an auction that is not settled has its amount covered by the
balance, whether or not the contract is initialized. -/
theorem Full.escrow {t : ℕ} {f : Slots} {b : ℕ} (h : Full t f b) (hopen : ¬ Settled f) :
    amountOf f ≤ b := by
  rcases h with hf | hr
  · rw [hf.2.1]
    exact Nat.zero_le _
  · exact hr.2.1 hopen

/-- `Full` contains `StartInv`. -/
theorem Full.start {t : ℕ} {f : Slots} {b : ℕ} (h : Full t f b) : StartInv f :=
  h.imp (fun hf => hf.1) (fun hr => hr.1)

/-- The properties proved together: `Full`, and the three phases of an initialized contract. -/
def FullQ (t : ℕ) : Option Phase → Storage → ℕ → Prop
  | none => fun st b => Full t (fun k => st.getD k ⟨0⟩) b
  | some ph => EscrowQ t ph

theorem fullQ_mono (t : ℕ) (i : Option Phase) : BalMono (FullQ t i) := by
  cases i with
  | none => exact fun _ _ _ hb h => Full.mono_bal hb h
  | some ph => exact escrowQ_mono t ph

/-! ## Calls made before `initialize` -/

section Run

variable {a : AccountAddress} {code : ByteArray} {H : BlockHeader} {T : ℕ} {I : ExecutionEnv}

/-- **A typed external call made by the contract.**  A call that fails changes no account.  If
`Full` holds of the balance without the value sent, it holds after the call. -/
theorem typedCall_keeps_full (hcons : EthConserved) (hT : T < UInt256.size)
    (howner : I.codeOwner = a) (hH : I.header = H)
    (hrely : CallsKeep a code H T (FullQ (nowOf H)) (I.depth.val + 1))
    {evm evm' : EVM.State} {target : EVM.Address} {name : Ident} {value : ℤ}
    {args : List Value} {z : Bool} {out : EVM.Bytes} {perm : Bool} (hrun : Run a code T I evm)
    (h : typedCallViaEVM fork auctionConfig evm target name value args (z, evm', out) perm) :
    (z = false → Run a code T I evm' ∧ evm'.accountMap = evm.accountMap) ∧
      (Full (nowOf H) (slotsOf evm.accountMap a)
          (balOf evm.accountMap a - (EVM.wordOfInt value).toNat) →
        Run a code T I evm' ∧ At (Full (nowOf H)) a evm') := by
  obtain ⟨henv, htot, hfalse, hkeep⟩ := typedCallViaEVM_keeps (Q := FullQ (nowOf H)) hcons hT
    (fun i => fullQ_mono _ i) (by rw [hrun.env]; exact hrely) (hrun.codeOwner howner)
    (by rw [hrun.env]; exact hH) (fun _ henc => encode_size henc) hrun.total hrun.code h
  refine ⟨fun hz => ?_, fun hph => ?_⟩
  · have hmap := hfalse hz
    exact ⟨⟨henv.trans hrun.env, htot, by rw [hmap]; exact hrun.code⟩, hmap⟩
  · have hholds := hkeep none hph
    exact ⟨⟨henv.trans hrun.env, htot, hholds.1⟩, hholds.2⟩

/-- **`createBid` reverts on an auction that has ended.**  Before `initialize` every auction has
ended: `duration` is zero. -/
theorem createBid_ended (hcode0 : code.size ≠ 0) (howner : I.codeOwner = a) (hH : I.header = H)
    {evm evm' : EVM.State} {L : Store} {r : ExecResult}
    (hrun : Run a code T I evm) (hend : endTimeOf (slotsOf evm.accountMap a) ≤ nowOf H)
    (hns : NoShadow storageNames L)
    (h : ExecBlock fork auctionConfig { contract := auctionContract, locals := L } evm
      createBidTransition.body r)
    (hr : resultState? r = some evm') : False := by
  rw [createBid_body] at h
  -- require(_status != 2); _status = 2
  obtain ⟨-, h1⟩ := execBlock_require_cons_state h hr
  obtain ⟨v, st1, m1, hv, hassign, h2⟩ := execBlock_assign_cons_state h1 hr
  have hv2 : v = .int (Int.ofNat (⟨2⟩ : UInt256).toNat) := by
    simp only [entered, evalExpr?, pure] at hv
    cases hv
    rfl
  subst hv2
  obtain ⟨hst1, hm1⟩ := assign_status_value rfl hns ⟨2⟩ hassign
  subst hst1
  obtain ⟨hrun1, hs1, -⟩ := hrun.step hcode0 howner hm1
  -- Auction memory _auction = auction
  obtain ⟨vs, hvs, h3⟩ := execBlock_letDecl_cons_state
    (name := "_auction") (ty := none) (e := .storage auctionRef) h2 hr
  rw [snapshotSourceRead m1 L (hns "auction" (by simp [storageNames]))] at hvs
  cases hvs
  have hsnap : (L.insert "_auction" (snapshotOfState m1).value).get? "_auction" =
      some (snapshotOfState m1).value := store_get_self _ _ _
  have hendt : (snapshotOfState m1).endTime.toNat = endTimeOf (slotsOf evm.accountMap a) := by
    show (Stele.EVM.storageLoad m1 m1.executionEnv.codeOwner ⟨210⟩).toNat = _
    rw [hrun1.load howner, hs1, Function.update_of_ne (by decide)]
    rfl
  -- require(_auction.nounId == nounId)
  obtain ⟨-, h4⟩ := execBlock_require_cons_state h3 hr
  -- require(block.timestamp < _auction.endTime)
  obtain ⟨htime, -⟩ := execBlock_require_cons_state h4 hr
  rw [eval_timeGuard hsnap] at htime
  have hlt : nowOf H < endTimeOf (slotsOf evm.accountMap a) := by
    have hlt' : (UInt256.ofNat m1.executionEnv.header.timestamp).toNat <
        (snapshotOfState m1).endTime.toNat := by simpa using htime
    rw [hrun1.env, hH, hendt] at hlt'
    exact hlt'
  omega

/-- **`_settleAuction`, before `initialize`.**  The amount of the auction is zero, so nothing is
paid.  The call to `nouns` is made from the state `Fresh`; whatever it does, `Full` holds when it
returns. -/
theorem settle_body_fresh (hcons : EthConserved) (hT : T < UInt256.size) (hcode0 : code.size ≠ 0)
    (howner : I.codeOwner = a) (hH : I.header = H)
    (hrely : CallsKeep a code H T (FullQ (nowOf H)) (I.depth.val + 1))
    {evm evm' : EVM.State} {L : Store} {r : ExecResult}
    (hrun : Run a code T I evm) (hfresh : At (Fresh (nowOf H)) a evm)
    (hns : NoShadow storageNames L)
    (h : ExecBlock fork auctionConfig { contract := auctionContract, locals := L } evm
      settleAuctionFn.body r)
    (hr : resultState? r = some evm') :
    Run a code T I evm' ∧ At (Full (nowOf H)) a evm' := by
  -- Auction memory _auction = auction
  obtain ⟨v, hv, h⟩ := execBlock_letDecl_cons_state h hr
  rw [snapshotSourceRead evm L (hns "auction" (by simp [storageNames]))] at hv
  cases hv
  have hamt0 : (snapshotOfState evm).amount.toNat = 0 := by
    show (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨208⟩).toNat = 0
    rw [hrun.load howner]
    exact hfresh.2.1
  -- _freePtr = _freePtr + 192
  obtain ⟨f₁, hf₁, h⟩ := quiet_prefix (N := ["_freePtr"])
    (pre := [advanceFreePtr (.intLit 192)]) (.cons (.assignLocal (by simp)) .nil)
    (.cons .assign .nil) h hr
  have hsnap : f₁.locals.get? "_auction" = some (snapshotOfState evm).value :=
    (hf₁.2.2 "_auction" (by simp)).trans (store_get_self _ _ _)
  have hns₁ : NoShadow storageNames f₁.locals :=
    hf₁.noShadow (by decide) (hns.insert (by simp [storageNames]) _)
  rw [agrees_literal hf₁] at h
  -- require(_auction.startTime != 0); require(!_auction.settled);
  -- require(block.timestamp >= _auction.endTime)
  obtain ⟨-, h⟩ := execBlock_require_cons_state h hr
  obtain ⟨-, h⟩ := execBlock_require_cons_state h hr
  obtain ⟨-, h⟩ := execBlock_require_cons_state h hr
  -- auction.settled = true
  obtain ⟨v, stele', evm₂, hv, hassign, h⟩ := execBlock_assign_cons_state h hr
  have hvtrue : v = .bool true := by
    simp only [evalExpr?, pure] at hv
    cases hv
    rfl
  subst hvtrue
  obtain ⟨rfl, rfl⟩ := write_settled_true
    (stele := { contract := auctionContract, locals := f₁.locals }) rfl
    (hns₁ "auction" (by simp [storageNames])) hassign
  obtain ⟨hrun₂, hat₂⟩ := hrun.store hcode0 howner ⟨211⟩
    (setBoolTrueOffset20Word (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨211⟩))
    (P := Fresh (nowOf H)) (hfresh.update _ (by decide) _)
  -- nouns.burn(...) or nouns.transferFrom(...): a call that sends no value
  have hnoun : ∃ f₃ e₃, f₃.contract = auctionContract ∧ f₃.immutables = ∅ ∧
      f₃.locals.get? "_auction" = some (snapshotOfState evm).value ∧
      Run a code T I e₃ ∧ At (Full (nowOf H)) a e₃ ∧
      ExecBlock fork auctionConfig f₃ e₃
        [ .ite (.binary .gt (auctionMemField "amount") (.intLit 0))
            [ .internalCall "_safeTransferETHWithFallback"
                [.storage ownerRef, auctionMemField "amount", .var "_freePtr"] "_freePtr" ]
            [],
          .return [.var "_freePtr"] ] r := by
    have hcall : ∀ {name : Ident} {args : List Expr} {retVar : Ident} {f₃ : Frame}
        {e₃ : EVM.State}, (retVar == "_auction") = false →
        ExecBlock fork auctionConfig { contract := auctionContract, locals := f₁.locals }
          (Stele.EVM.storageStore evm evm.executionEnv.codeOwner ⟨211⟩
            (setBoolTrueOffset20Word
              (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨211⟩)))
          (checkedExternalCallStmts (.storage nounsRef) name (.intLit 0) args retVar)
          (.ok f₃ e₃) →
        f₃.contract = auctionContract ∧ f₃.immutables = ∅ ∧
          f₃.locals.get? "_auction" = some (snapshotOfState evm).value ∧
          Run a code T I e₃ ∧ At (Full (nowOf H)) a e₃ := by
      intro name args retVar f₃ e₃ hret hbranch
      have hr₃ : resultState? (ExecResult.ok f₃ e₃) = some e₃ := rfl
      obtain ⟨-, hbranch⟩ := execBlock_require_cons_state hbranch hr₃
      obtain ⟨target, sendVal, argVals, evm₃, out, value, -, heth, -, hcallEVM, -, hnil⟩ :=
        execBlock_externalCall_cons_state hbranch hr₃
      have hzero : EVM.wordOfInt sendVal = ⟨0⟩ := by
        simp only [evalExpr?, pure, EvalResult.ok.injEq, Value.int.injEq] at heth
        rw [← heth]
        rfl
      obtain ⟨-, hkeep⟩ := typedCall_keeps_full hcons hT howner hH hrely hrun₂ hcallEVM
      rw [hzero] at hkeep
      obtain ⟨hrun₃, hat₃⟩ := hkeep (by
        have h0 : (⟨0⟩ : UInt256).toNat = 0 := rfl
        rw [h0, Nat.sub_zero]
        exact Or.inl hat₂)
      cases execBlock_nil_state hnil
      exact ⟨rfl, rfl, (store_get_ne _ _ hret).trans hsnap, hrun₃, hat₃⟩
    rcases execBlock_ite_cons_state (.cons .require (.cons .externalCall .nil))
        (.cons .require (.cons .externalCall .nil)) h hr with
      ⟨-, f₃, e₃, hbranch, hrest⟩ | ⟨-, f₃, e₃, hbranch, hrest⟩
    · obtain ⟨hc₃, himm₃, hsnap₃, hrun₃, hat₃⟩ := hcall (by decide) hbranch
      exact ⟨f₃, e₃, hc₃, himm₃, hsnap₃, hrun₃, hat₃, hrest⟩
    · obtain ⟨hc₃, himm₃, hsnap₃, hrun₃, hat₃⟩ := hcall (by decide) hbranch
      exact ⟨f₃, e₃, hc₃, himm₃, hsnap₃, hrun₃, hat₃, hrest⟩
  obtain ⟨f₃, e₃, hc₃, himm₃, hsnap₃, hrun₃, hat₃, h⟩ := hnoun
  rw [frame_eq_of_contract hc₃ himm₃] at h
  -- if (_auction.amount > 0) { ... }: the amount is zero
  have hcond : evalExpr? auctionConfig { contract := auctionContract, locals := f₃.locals } e₃
      (.binary .gt (auctionMemField "amount") (.intLit 0)) = .ok (.bool false) := by
    simp only [evalExpr?, snapshotAmountSource hsnap₃, hamt0, pure, bind, EvalResult.bind,
      evalBinaryOp?]
    rfl
  rcases execBlock_ite_cons_state (.cons .internalCall .nil) .nil h hr with
    ⟨htrue, -⟩ | ⟨-, f₄, e₄, helse, hret⟩
  · rw [hcond] at htrue
    cases htrue
  · cases execBlock_nil_state helse
    rcases execBlock_return_cons hret with rfl | ⟨vs, -, rfl⟩
    · simp at hr
    · simp only [resultState?_returned, Option.some.injEq] at hr
      subst hr
      exact ⟨hrun₃, hat₃⟩

/-- The statements of `_createAuction` that run when `nouns.mint()` has succeeded. -/
def createStores : List Stmt :=
  [ .letDecl "startTime" (some uint256) now,
    .letDecl "endTime" (some uint256)
      (u256 (.binary .add (.var "startTime") (.storage durationRef))),
    .assign .storage (aField "nounId") (.var "nounId"),
    .assign .storage (aField "amount") (.intLit 0),
    .assign .storage (aField "startTime") (.var "startTime"),
    .assign .storage (aField "endTime") (.var "endTime"),
    .assign .storage (aField "bidder") zeroAddr,
    .assign .storage (aField "settled") (.boolLit false) ]

set_option maxHeartbeats 1000000 in
/-- **Recording a new auction.**  Only the slots of `auction` are written.  The amount is zero and
the auction is not settled.  When `duration` is zero, the auction ends in the current block. -/
theorem create_stores (hcode0 : code.size ≠ 0) (howner : I.codeOwner = a) (hH : I.header = H)
    {evm evm' : EVM.State} {L : Store} {f' : Frame}
    (hrun : Run a code T I evm) (hns : NoShadow storageNames L)
    (h : ExecBlock fork auctionConfig { contract := auctionContract, locals := L } evm
      createStores (.ok f' evm')) :
    Run a code T I evm' ∧ balOf evm'.accountMap a = balOf evm.accountMap a ∧
      (∀ k, ¬ AuctionSlot k → slotsOf evm'.accountMap a k = slotsOf evm.accountMap a k) ∧
      amountOf (slotsOf evm'.accountMap a) = 0 ∧ ¬ Settled (slotsOf evm'.accountMap a) ∧
      (slotsOf evm.accountMap a ⟨206⟩ = ⟨0⟩ →
        endTimeOf (slotsOf evm'.accountMap a) = nowOf H) := by
  have hr₁ : resultState? (ExecResult.ok f' evm') = some evm' := rfl
  -- uint256 startTime = block.timestamp
  obtain ⟨vs, hvs, h⟩ := execBlock_letDecl_cons_state h hr₁
  have hvs' : vs =
      .int (Int.ofNat (UInt256.ofNat evm.executionEnv.header.timestamp).toNat) := by
    simp only [now, evalExpr?, envValue, pure] at hvs
    cases hvs
    rfl
  subst hvs'
  have hns₁ : NoShadow storageNames (L.insert "startTime"
      (.int (Int.ofNat (UInt256.ofNat evm.executionEnv.header.timestamp).toNat))) :=
    hns.insert (by simp [storageNames]) _
  -- uint256 endTime = startTime + duration
  obtain ⟨ve, hve, h⟩ := execBlock_letDecl_cons_state h hr₁
  have hve0 : slotsOf evm.accountMap a ⟨206⟩ = ⟨0⟩ → ve = .int (Int.ofNat
      (UInt256.ofNat evm.executionEnv.header.timestamp + (⟨0⟩ : UInt256)).toNat) := by
    intro hdur
    have ha : evalExpr? auctionConfig
        { contract := auctionContract,
          locals := L.insert "startTime"
            (.int (Int.ofNat (UInt256.ofNat evm.executionEnv.header.timestamp).toNat)) } evm
        (.var "startTime") = .ok (.int (Int.ofNat
          (UInt256.toNat (UInt256.ofNat evm.executionEnv.header.timestamp)))) := by
      simp only [evalExpr?, store_get_self, EvalResult.ofOption]
    have hb : evalExpr? auctionConfig
        { contract := auctionContract,
          locals := L.insert "startTime"
            (.int (Int.ofNat (UInt256.ofNat evm.executionEnv.header.timestamp).toNat)) } evm
        (.storage durationRef) = .ok (.int (Int.ofNat (UInt256.toNat (⟨0⟩ : UInt256)))) := by
      rw [durationRef, eval_scalar (t := .int uint256Int) (loc := auctionUint256Loc ⟨206⟩) rfl
        (hns₁ "duration" (by simp [storageNames])) (by decide) rfl, loadUint256,
        hrun.load howner, hdur]
    have hsum := checkedAddSourceOk ha hb (by
      have h0 : (⟨0⟩ : UInt256).toNat = 0 := rfl
      have hlt := (UInt256.ofNat evm.executionEnv.header.timestamp).val.isLt
      rw [h0]
      exact hlt)
    change evalExpr? _ _ _ (u256 (.binary .add (.var "startTime") (.storage durationRef))) = _
      at hsum
    rw [hsum] at hve
    cases hve
    rfl
  have hns₂ : NoShadow storageNames ((L.insert "startTime"
      (.int (Int.ofNat (UInt256.ofNat evm.executionEnv.header.timestamp).toNat))).insert
        "endTime" ve) := hns₁.insert (by simp [storageNames]) _
  have hauc := hns₂ "auction" (by simp [storageNames])
  -- auction.nounId = nounId
  obtain ⟨v₁, s₁, m₁, -, ha₁, h⟩ := execBlock_assign_cons_state h hr₁
  obtain ⟨rfl, w₁, hm₁⟩ := assign_field (ty := uint256St) (loc := auctionUint256Loc ⟨207⟩) rfl
    hauc (by decide) rfl (Or.inl ⟨_, rfl⟩) ha₁
  obtain ⟨hrunA, hsA, hbA⟩ := hrun.step hcode0 howner hm₁
  -- auction.amount = 0
  obtain ⟨v₂, s₂, m₂, hv₂, ha₂, h⟩ := execBlock_assign_cons_state h hr₁
  have hv₂' : v₂ = .int (Int.ofNat (⟨0⟩ : UInt256).toNat) := by
    simp only [evalExpr?, pure] at hv₂
    cases hv₂
    rfl
  subst hv₂'
  obtain ⟨rfl, hm₂⟩ := write_amount rfl hauc ⟨0⟩ ha₂
  obtain ⟨hrunB, hsB, hbB⟩ := hrunA.step hcode0 howner hm₂
  -- auction.startTime = startTime
  obtain ⟨v₃, s₃, m₃, -, ha₃, h⟩ := execBlock_assign_cons_state h hr₁
  obtain ⟨rfl, w₃, hm₃⟩ := assign_field (ty := uint256St) (loc := auctionUint256Loc ⟨209⟩) rfl
    hauc (by decide) rfl (Or.inl ⟨_, rfl⟩) ha₃
  obtain ⟨hrunC, hsC, hbC⟩ := hrunB.step hcode0 howner hm₃
  -- auction.endTime = endTime
  obtain ⟨v₄, s₄, m₄, hv₄, ha₄, h⟩ := execBlock_assign_cons_state h hr₁
  have hv₄' : v₄ = ve := by
    simp only [evalExpr?, store_get_self, EvalResult.ofOption] at hv₄
    cases hv₄
    rfl
  subst hv₄'
  have hs₄ := assignStorage_frame ha₄
  subst hs₄
  have hend : ∃ w₄ : UInt256,
      m₄ = Stele.EVM.storageStore m₃ m₃.executionEnv.codeOwner ⟨210⟩ w₄ ∧
      (slotsOf evm.accountMap a ⟨206⟩ = ⟨0⟩ → w₄.toNat = nowOf H) := by
    by_cases hdur : slotsOf evm.accountMap a ⟨206⟩ = ⟨0⟩
    · have hval := hve0 hdur
      subst hval
      obtain ⟨-, hm⟩ := write_field (ty := uint256St) (loc := auctionUint256Loc ⟨210⟩)
        (h := ha₄) (hc := by exact rfl) (ha := by exact hauc) (hty := by decide) (hloc := rfl)
        (hleaf := Or.inl ⟨_, rfl⟩)
        (hstore := storageLocStore_uint256 m₃ ⟨210⟩
          (UInt256.ofNat evm.executionEnv.header.timestamp + (⟨0⟩ : UInt256)))
      refine ⟨_, hm, fun _ => ?_⟩
      have h0 : (⟨0⟩ : UInt256).toNat = 0 := rfl
      have hw : (UInt256.ofNat evm.executionEnv.header.timestamp + (⟨0⟩ : UInt256)).toNat =
          (UInt256.ofNat evm.executionEnv.header.timestamp).toNat + (⟨0⟩ : UInt256).toNat :=
        addWord_toNat _ _ (by
          have hlt := (UInt256.ofNat evm.executionEnv.header.timestamp).val.isLt
          rw [h0]
          exact hlt)
      show _ = (UInt256.ofNat H.timestamp).toNat
      rw [hw, h0, Nat.add_zero, hrun.env, hH]
    · obtain ⟨-, w, hm⟩ := assign_field (ty := uint256St) (loc := auctionUint256Loc ⟨210⟩) rfl
        hauc (by decide) rfl (Or.inl ⟨_, rfl⟩) ha₄
      exact ⟨w, hm, fun hz => absurd hz hdur⟩
  obtain ⟨w₄, hm₄, hw₄⟩ := hend
  obtain ⟨hrunD, hsD, hbD⟩ := hrunC.step hcode0 howner hm₄
  -- auction.bidder = address(0)
  obtain ⟨v₅, s₅, m₅, -, ha₅, h⟩ := execBlock_assign_cons_state h hr₁
  obtain ⟨rfl, w₅, hm₅⟩ := assign_field (ty := addrSt) (loc := auctionAddrLoc ⟨211⟩) rfl
    hauc (by decide) rfl (Or.inl ⟨_, rfl⟩) ha₅
  obtain ⟨hrunE, hsE, hbE⟩ := hrunD.step hcode0 howner hm₅
  -- auction.settled = false
  obtain ⟨v₆, s₆, m₆, hv₆, ha₆, h⟩ := execBlock_assign_cons_state h hr₁
  have hv₆' : v₆ = .bool false := by
    simp only [evalExpr?, pure] at hv₆
    cases hv₆
    rfl
  subst hv₆'
  obtain ⟨rfl, hm₆⟩ := write_settled_false rfl hauc ha₆
  obtain ⟨hrunF, hsF, hbF⟩ := hrunE.step hcode0 howner hm₆
  cases execBlock_nil_state h
  refine ⟨hrunF, ?_, fun k hk => ?_, ?_, ?_, fun hdur => ?_⟩
  · rw [hbF, hbE, hbD, hbC, hbB, hbA]
  · have h207 : k ≠ ⟨207⟩ := fun he => hk (Or.inl he)
    have h208 : k ≠ ⟨208⟩ := fun he => hk (Or.inr (Or.inl he))
    have h209 : k ≠ ⟨209⟩ := fun he => hk (Or.inr (Or.inr (Or.inl he)))
    have h210 : k ≠ ⟨210⟩ := fun he => hk (Or.inr (Or.inr (Or.inr (Or.inl he))))
    have h211 : k ≠ ⟨211⟩ := fun he => hk (Or.inr (Or.inr (Or.inr (Or.inr he))))
    have hsA' : slotsOf m₁.accountMap a =
        Function.update (slotsOf evm.accountMap a) ⟨207⟩ w₁ := hsA
    have hsC' : slotsOf m₃.accountMap a =
        Function.update (slotsOf m₂.accountMap a) ⟨209⟩ w₃ := hsC
    have hsE' : slotsOf m₅.accountMap a =
        Function.update (slotsOf m₄.accountMap a) ⟨211⟩ w₅ := hsE
    rw [hsF, hsE', hsD, hsC', hsB, hsA', Function.update_of_ne h211, Function.update_of_ne h211,
      Function.update_of_ne h210, Function.update_of_ne h209, Function.update_of_ne h208,
      Function.update_of_ne h207]
  · unfold amountOf
    rw [hsF, hsE, hsD, hsC, hsB]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_self]
    rfl
  · unfold Settled
    rw [hsF, Function.update_self]
    intro hne
    exact hne (settled_clear _)
  · unfold endTimeOf
    rw [hsF, hsE, hsD]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_self]
    exact hw₄ hdur

/-- **`_createAuction`, from `Full`.**  The call to `nouns.mint()` sends no value, so `Full` holds
when it returns.  The new auction has amount zero and is not settled; before `initialize`,
`duration` is zero and the auction ends in the current block. -/
theorem create_body_full (hcons : EthConserved) (hT : T < UInt256.size) (hcode0 : code.size ≠ 0)
    (howner : I.codeOwner = a) (hH : I.header = H)
    (hrely : CallsKeep a code H T (FullQ (nowOf H)) (I.depth.val + 1))
    {evm evm' : EVM.State} {L : Store} {r : ExecResult}
    (hrun : Run a code T I evm) (hat : At (Full (nowOf H)) a evm)
    (hns : NoShadow storageNames L)
    (h : ExecBlock fork auctionConfig { contract := auctionContract, locals := L } evm
      createAuctionFn.body r)
    (hr : resultState? r = some evm') :
    Run a code T I evm' ∧ At (Full (nowOf H)) a evm' := by
  obtain ⟨target, sendVal, argVals, -, heth, -, hcases⟩ :=
    execBlock_checkedCall_cons_state (by repeat constructor) (by repeat constructor) h hr
  have hzero : EVM.wordOfInt sendVal = ⟨0⟩ := by
    simp only [evalExpr?, pure, EvalResult.ok.injEq, Value.int.injEq] at heth
    rw [← heth]
    rfl
  have hbal0 : Full (nowOf H) (slotsOf evm.accountMap a)
      (balOf evm.accountMap a - (EVM.wordOfInt sendVal).toNat) := by
    have h0 : (⟨0⟩ : UInt256).toNat = 0 := rfl
    rw [hzero, h0, Nat.sub_zero]
    exact hat
  rcases hcases with ⟨evm₁, out, value, f₁, e₁, hcall, -, hb, hrest⟩ |
    ⟨evm₁, out, f₁, e₁, hcall, hb, hrest⟩
  · -- `nouns.mint()` succeeded: a new auction
    obtain ⟨hrun₁, hat₁⟩ := (typedCall_keeps_full hcons hT howner hH hrely hrun hcall).2 hbal0
    cases execBlock_nil_state hrest
    simp only [resultState?_ok, Option.some.injEq] at hr
    subst hr
    obtain ⟨hrun₂, hbal₂, hsame, hamt, hopen, hend⟩ := create_stores hcode0 howner hH hrun₁
      (hns.insert (by simp [storageNames]) _) hb
    refine ⟨hrun₂, ?_⟩
    unfold At
    rw [hbal₂]
    have e0 := hsame ⟨0⟩ (by decide)
    have e101 := hsame ⟨101⟩ (by decide)
    rcases hat₁ with hfresh | hrest'
    · left
      have e201 := hsame ⟨201⟩ (by decide)
      have e202 := hsame ⟨202⟩ (by decide)
      have e206 := hsame ⟨206⟩ (by decide)
      obtain ⟨⟨⟨h1, h2⟩, h201, h202, h206⟩, -, -⟩ := hfresh
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩, hamt, le_of_eq (hend h206)⟩
      · rw [e0]; exact h1
      · rw [e0]; exact h2
      · rw [e201]; exact h201
      · rw [e202]; exact h202
      · rw [e206]; exact h206
    · right
      exact (phaseOK (nowOf H) .rest).reset (slotsOf evm₁.accountMap a) _ _ e0 e101 hamt hopen
        hrest'
  · -- `nouns.mint()` failed: nothing changed, and the contract may be paused
    obtain ⟨hrun₁, hmap⟩ := (typedCall_keeps_full hcons hT howner hH hrely hrun hcall).1 rfl
    have hat₁ : At (Full (nowOf H)) a evm₁ := by
      unfold At
      rw [hmap]
      exact hat
    cases execBlock_nil_state hrest
    simp only [resultState?_ok, Option.some.injEq] at hr
    subst hr
    have hr₁ : resultState? (ExecResult.ok f₁ e₁) = some e₁ := rfl
    rcases execBlock_ite_cons_state (by repeat constructor) (by repeat constructor) hb hr₁ with
      ⟨-, f₂, e₂, hthen, hnil⟩ | ⟨-, f₂, e₂, helse, -⟩
    · cases execBlock_nil_state hnil
      obtain ⟨f₃, hf₃, hthen⟩ := quiet_prefix (N := ["_errOffset", "_errLength", "_errString"])
        (pre := [ .require (errorStringReturndataLongEnough "err"),
          .letDecl "_errOffset" (some uint256) (errorStringOffsetDecode "err"),
          .require (.binary .le (.var "_errOffset") solcMaxU64Expr),
          .require (errorStringOffsetInBounds "err" "_errOffset"),
          .letDecl "_errLength" (some uint256) (errorStringLengthDecode "err" "_errOffset"),
          .require (.binary .le (.var "_errLength") solcMaxU64Expr),
          .require (errorStringPayloadInBounds "err" "_errOffset" "_errLength"),
          .require (errorStringAllocationWithinU64 "_errOffset" "_errLength"),
          .require (errorStringAllocationNoWrap "_errOffset" "_errLength"),
          .letDecl "_errString" (some .string) (.abiDecode .string (errorStringPayload "err")),
          .require (.unary .not (.storage pausedRef)) ])
        (by repeat (first | exact QuietBlock.nil | apply QuietBlock.cons |
          exact Quiet.require | exact Quiet.letDecl (by simp)))
        (by repeat constructor) hthen hr₁
      have hns₃ : NoShadow storageNames f₃.locals :=
        hf₃.noShadow (by decide) (hns.insert (by simp [storageNames]) _)
      -- _paused = true
      obtain ⟨v, s', m', -, hassign, hnil'⟩ := execBlock_assign_cons_state hthen hr₁
      obtain ⟨-, w, rfl⟩ := assign_scalar (ty := boolSt) (loc := auctionBoolLoc ⟨51⟩) hf₃.1
        (hns₃ "_paused" (by simp [storageNames])) (by decide) rfl (Or.inl ⟨_, rfl⟩) hassign
      cases execBlock_nil_state hnil'
      exact hrun₁.store hcode0 howner ⟨51⟩ w (hat₁.admin w (Or.inl rfl))
    · -- any other failure reverts
      obtain ⟨hfalse, -⟩ := execBlock_require_cons_state helse
        (rfl : resultState? (ExecResult.ok f₂ e₂) = some e₂)
      simp only [evalExpr?, pure, EvalResult.ok.injEq, Value.bool.injEq] at hfalse
      cases hfalse

/-- A call to `_settleAuction`, before `initialize`. -/
theorem settle_call_fresh (hcons : EthConserved) (hT : T < UInt256.size) (hcode0 : code.size ≠ 0)
    (howner : I.codeOwner = a) (hH : I.header = H)
    (hrely : CallsKeep a code H T (FullQ (nowOf H)) (I.depth.val + 1))
    {evm evm' : EVM.State} {L : Store} {args : List Expr} {retVar : Ident} {rest : List Stmt}
    {r : ExecResult} (hret : retVar ∉ storageNames)
    (hrun : Run a code T I evm) (hfresh : At (Fresh (nowOf H)) a evm)
    (hns : NoShadow storageNames L)
    (h : ExecBlock fork auctionConfig { contract := auctionContract, locals := L } evm
      (.internalCall "_settleAuction" args retVar :: rest) r)
    (hr : resultState? r = some evm') :
    ∃ L' e, NoShadow storageNames L' ∧ Run a code T I e ∧ At (Full (nowOf H)) a e ∧
      ExecBlock fork auctionConfig { contract := auctionContract, locals := L' } e rest r := by
  obtain ⟨argVals, callee, locals, cs, ce, value, -, hlook, hbind, hbody, hrest⟩ :=
    execBlock_internalCall_cons_state h hr
  have hlook' : lookupCallable? auctionContract "_settleAuction" = some callee := hlook
  rw [lookup_settle] at hlook'
  cases hlook'
  have hnsc : NoShadow storageNames locals := noShadow_of_bindParams hbind (by
    simp [FunctionDecl.toCallable, settleAuctionFn, storageNames])
  obtain ⟨r', hb', hr'⟩ := execFuncBody_block hbody
  obtain ⟨hrun', hat'⟩ := settle_body_fresh hcons hT hcode0 howner hH hrely hrun hfresh hnsc hb'
    (hr'.trans (resultState?_returned _ _ _))
  exact ⟨_, _, hns.insert hret _, hrun', hat', hrest⟩

/-- A call to `_createAuction`, from `Full`. -/
theorem create_call_full (hcons : EthConserved) (hT : T < UInt256.size) (hcode0 : code.size ≠ 0)
    (howner : I.codeOwner = a) (hH : I.header = H)
    (hrely : CallsKeep a code H T (FullQ (nowOf H)) (I.depth.val + 1))
    {evm evm' : EVM.State} {L : Store} {args : List Expr} {retVar : Ident} {rest : List Stmt}
    {r : ExecResult} (hret : retVar ∉ storageNames)
    (hrun : Run a code T I evm) (hat : At (Full (nowOf H)) a evm)
    (hns : NoShadow storageNames L)
    (h : ExecBlock fork auctionConfig { contract := auctionContract, locals := L } evm
      (.internalCall "_createAuction" args retVar :: rest) r)
    (hr : resultState? r = some evm') :
    ∃ L' e, NoShadow storageNames L' ∧ Run a code T I e ∧ At (Full (nowOf H)) a e ∧
      ExecBlock fork auctionConfig { contract := auctionContract, locals := L' } e rest r := by
  obtain ⟨argVals, callee, locals, cs, ce, value, -, hlook, hbind, hbody, hrest⟩ :=
    execBlock_internalCall_cons_state h hr
  have hlook' : lookupCallable? auctionContract "_createAuction" = some callee := hlook
  rw [lookup_create] at hlook'
  cases hlook'
  have hnsc : NoShadow storageNames locals := noShadow_of_bindParams hbind (by
    simp [FunctionDecl.toCallable, createAuctionFn, storageNames])
  obtain ⟨r', hb', hr'⟩ := execFuncBody_block hbody
  obtain ⟨hrun', hat'⟩ := create_body_full hcons hT hcode0 howner hH hrely hrun hat hnsc hb'
    (hr'.trans (resultState?_returned _ _ _))
  exact ⟨_, _, hns.insert hret _, hrun', hat', hrest⟩

/-- Taking the guard keeps `Fresh`: `Fresh` does not read `_status`. -/
theorem enter_guard_fresh (hcode0 : code.size ≠ 0) (howner : I.codeOwner = a) {t : ℕ}
    {evm evm' : EVM.State} {L : Store} {rest : List Stmt} {r : ExecResult}
    (hrun : Run a code T I evm) (hfresh : At (Fresh t) a evm)
    (hns : NoShadow storageNames L)
    (h : ExecBlock fork auctionConfig { contract := auctionContract, locals := L } evm
      (guardEnter ++ rest) r)
    (hr : resultState? r = some evm') :
    ∃ e, Run a code T I e ∧ At (Fresh t) a e ∧
      ExecBlock fork auctionConfig { contract := auctionContract, locals := L } e rest r := by
  obtain ⟨-, h1⟩ := execBlock_require_cons_state h hr
  obtain ⟨v, st1, m1, hv, hassign, h2⟩ := execBlock_assign_cons_state h1 hr
  have hv2 : v = .int (Int.ofNat (⟨2⟩ : UInt256).toNat) := by
    simp only [entered, evalExpr?, pure] at hv
    cases hv
    rfl
  subst hv2
  obtain ⟨hst1, hm1⟩ := assign_status_value rfl hns ⟨2⟩ hassign
  rw [hst1] at h2
  subst hm1
  exact ⟨_, (hrun.store hcode0 howner ⟨101⟩ ⟨2⟩ (P := Fresh t)
    (hfresh.update ⟨2⟩ (by decide) _)).1,
    (hrun.store hcode0 howner ⟨101⟩ ⟨2⟩ (P := Fresh t) (hfresh.update ⟨2⟩ (by decide) _)).2, h2⟩

/-- Releasing the guard keeps `Full`. -/
theorem exit_guard_full (hcode0 : code.size ≠ 0) (howner : I.codeOwner = a) {t : ℕ}
    {evm evm' : EVM.State} {L : Store} {r : ExecResult}
    (hrun : Run a code T I evm) (hat : At (Full t) a evm)
    (hns : NoShadow storageNames L)
    (h : ExecBlock fork auctionConfig { contract := auctionContract, locals := L } evm
      [guardExit] r)
    (hr : resultState? r = some evm') :
    Run a code T I evm' ∧ At (Full t) a evm' := by
  obtain ⟨vx, sx, mx, hvx, hax, hnil⟩ := execBlock_assign_cons_state h hr
  have hvx' : vx = .int (Int.ofNat (⟨1⟩ : UInt256).toNat) := by
    simp only [notEntered, evalExpr?, pure] at hvx
    cases hvx
    rfl
  subst hvx'
  obtain ⟨hsx, hmx⟩ := assign_status_value rfl hns ⟨1⟩ hax
  subst hmx
  rw [hsx] at hnil
  cases execBlock_nil_state hnil
  simp only [resultState?_ok, Option.some.injEq] at hr
  subst hr
  exact hrun.store hcode0 howner ⟨101⟩ ⟨1⟩ hat.exit

/-- **The owner's setters** keep `Full`: some checks, then one write to an admin slot. -/
theorem admin_block_full (hcode0 : code.size ≠ 0) (howner : I.codeOwner = a) {t : ℕ}
    {pre : List Stmt} {ref : StorageRef} {e : Expr}
    (hq : QuietBlock [] pre) (hs : StraightBlock pre) (href : AdminRef ref)
    {stele : Frame} {evm evm' : EVM.State} {r : ExecResult}
    (hc : stele.contract = auctionContract) (hns : NoShadow storageNames stele.locals)
    (hrun : Run a code T I evm) (hat : At (Full t) a evm)
    (h : ExecBlock fork auctionConfig stele evm (pre ++ [.assign .storage ref e]) r)
    (hr : resultState? r = some evm') :
    Run a code T I evm' ∧ At (Full t) a evm' := by
  obtain ⟨f₁, hf₁, h1⟩ := quiet_prefix hq hs h hr
  obtain ⟨v, s', m', -, hassign, hnil⟩ := execBlock_assign_cons_state h1 hr
  obtain ⟨k, w, hk, hm⟩ := assign_adminRef (hf₁.1.trans hc)
    (hf₁.noShadow (fun _ _ => by simp) hns) href hassign
  subst hm
  cases execBlock_nil_state hnil
  simp only [resultState?_ok, Option.some.injEq] at hr
  subst hr
  exact hrun.store hcode0 howner k w (hat.admin w hk)

/-! ## Every function, before `initialize` -/

/-- **Every function, on a contract that is not initialized, leaves `Full`.**  `initialize`
leaves `Rest`; `createBid` reverts; the settle functions pay nothing; the other functions keep
`Fresh`, unless the code they call initializes the contract. -/
theorem fresh_transition_keeps (hcons : EthConserved) (hT : T < UInt256.size)
    (hcode0 : code.size ≠ 0) (howner : I.codeOwner = a) (hH : I.header = H)
    (hrely : CallsKeep a code H T (FullQ (nowOf H)) (I.depth.val + 1))
    {t : TransitionDecl} (ht : t ∈ auctionContract.transitions)
    {evm evm' : EVM.State} {L : Store} {r : ExecResult}
    (hrun : Run a code T I evm) (hfresh : At (Fresh (nowOf H)) a evm)
    (hns : NoShadow storageNames L)
    (h : ExecBlock fork auctionConfig { contract := auctionContract, locals := L } evm t.body r)
    (hr : resultState? r = some evm') :
    Run a code T I evm' ∧ At (Full (nowOf H)) a evm' := by
  have hat : At (Full (nowOf H)) a evm := Or.inl hfresh
  -- the owner's setters
  have hadmin : ∀ {pre : List Stmt} {ref : StorageRef} {e : Expr}, QuietBlock [] pre →
      StraightBlock pre → AdminRef ref →
      ExecBlock fork auctionConfig { contract := auctionContract, locals := L } evm
        (nonpayable :: (pre ++ [.assign .storage ref e])) r →
      Run a code T I evm' ∧ At (Full (nowOf H)) a evm' := by
    intro pre ref e hq hs href hb
    obtain ⟨-, hb1⟩ := nonpayable_value hb hr
    exact admin_block_full hcode0 howner hq hs href rfl hns hrun hat hb1 hr
  -- the getters
  have hgetter : ∀ {es : List Expr},
      ExecBlock fork auctionConfig { contract := auctionContract, locals := L } evm
        [nonpayable, .return es] r →
      Run a code T I evm' ∧ At (Full (nowOf H)) a evm' := by
    intro es hb
    obtain ⟨-, hb1⟩ := nonpayable_value hb hr
    have heq := ExecBlock.quiet_state (N := []) hb1 (.cons .return .nil) hr
    subst heq
    exact ⟨hrun, hat⟩
  simp only [auctionContract, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- initialize
    obtain ⟨hrun', hbal', hinit, hstatus, hsame⟩ :=
      initialize_run hcode0 howner hrun hfresh.1.1 hns h hr
    have h208 : ¬ InitSlot ⟨208⟩ := by unfold InitSlot ParamSlot AdminSlot; decide
    have h210 : ¬ InitSlot ⟨210⟩ := by unfold InitSlot ParamSlot AdminSlot; decide
    refine ⟨hrun', Or.inr ⟨⟨hinit, hstatus⟩, fun _ => ?_, fun _ => ?_⟩⟩
    · unfold amountOf
      rw [hsame ⟨208⟩ h208]
      have hz : (slotsOf evm.accountMap a ⟨208⟩).toNat = 0 := hfresh.2.1
      rw [hz]
      exact Nat.zero_le _
    · unfold endTimeOf
      rw [hsame ⟨210⟩ h210]
      exact hfresh.2.2
  · -- createBid
    exact (createBid_ended hcode0 howner hH hrun hfresh.2.2 hns h hr).elim
  · -- settleCurrentAndCreateNewAuction
    rw [settleAndCreate_body] at h
    obtain ⟨-, hb1⟩ := nonpayable_value h hr
    obtain ⟨e1, hrun1, hat1, hb2⟩ := enter_guard_fresh hcode0 howner hrun hfresh hns hb1 hr
    obtain ⟨-, hb3⟩ := execBlock_require_cons_state hb2 hr
    obtain ⟨L2, e2, hns2, hrun2, hat2, hb4⟩ := settle_call_fresh hcons hT hcode0 howner hH hrely
      (by simp [storageNames]) hrun1 hat1 hns hb3 hr
    obtain ⟨L3, e3, hns3, hrun3, hat3, hb5⟩ := create_call_full hcons hT hcode0 howner hH hrely
      (by simp [storageNames]) hrun2 hat2 hns2 hb4 hr
    exact exit_guard_full hcode0 howner hrun3 hat3 hns3 hb5 hr
  · -- settleAuction
    rw [settleAuction_body] at h
    obtain ⟨-, hb1⟩ := nonpayable_value h hr
    obtain ⟨-, hb1'⟩ := execBlock_require_cons_state hb1 hr
    obtain ⟨e1, hrun1, hat1, hb2⟩ := enter_guard_fresh hcode0 howner hrun hfresh hns hb1' hr
    obtain ⟨L2, e2, hns2, hrun2, hat2, hb4⟩ := settle_call_fresh hcons hT hcode0 howner hH hrely
      (by simp [storageNames]) hrun1 hat1 hns hb2 hr
    exact exit_guard_full hcode0 howner hrun2 hat2 hns2 hb4 hr
  · -- pause
    exact hadmin (.cons .require (.cons .require .nil)) (.cons .require (.cons .require .nil))
      (Or.inl rfl) h
  · -- unpause
    obtain ⟨-, hb1⟩ := nonpayable_value h hr
    obtain ⟨-, hb2⟩ := execBlock_require_cons_state hb1 hr
    obtain ⟨-, hb3⟩ := execBlock_require_cons_state hb2 hr
    obtain ⟨v, s', m', -, hassign, hb4⟩ := execBlock_assign_cons_state hb3 hr
    have hs' := assignStorage_frame hassign
    rw [hs'] at hb4
    obtain ⟨k, w, hk, hm⟩ := assign_adminRef rfl hns (Or.inl rfl) hassign
    obtain ⟨hrunP, hatP⟩ := hrun.store hcode0 howner k w (hat.admin w hk)
    rw [← hm] at hrunP hatP
    rcases execBlock_ite_cons_state (.cons .internalCall .nil) .nil hb4 hr with
      ⟨-, f5, e5, hthen, hnil⟩ | ⟨-, f5, e5, helse, hnil⟩
    · obtain ⟨L6, e6, -, hrun6, hat6, hnil'⟩ := create_call_full hcons hT hcode0 howner hH hrely
        (by simp [storageNames]) hrunP hatP hns hthen
        (rfl : resultState? (ExecResult.ok f5 e5) = some e5)
      cases execBlock_nil_state hnil'
      cases execBlock_nil_state hnil
      simp only [resultState?_ok, Option.some.injEq] at hr
      subst hr
      exact ⟨hrun6, hat6⟩
    · cases execBlock_nil_state helse
      cases execBlock_nil_state hnil
      simp only [resultState?_ok, Option.some.injEq] at hr
      subst hr
      exact ⟨hrunP, hatP⟩
  · -- setTimeBuffer
    exact hadmin (.cons .require .nil) (.cons .require .nil) (Or.inr (Or.inr (Or.inl rfl))) h
  · -- setReservePrice
    exact hadmin (.cons .require .nil) (.cons .require .nil)
      (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) h
  · -- setMinBidIncrementPercentage
    exact hadmin (.cons .require .nil) (.cons .require .nil)
      (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) h
  · -- transferOwnership
    exact hadmin (.cons .require (.cons .require .nil)) (.cons .require (.cons .require .nil))
      (Or.inr (Or.inl rfl)) h
  · -- renounceOwnership
    exact hadmin (.cons .require .nil) (.cons .require .nil) (Or.inr (Or.inl rfl)) h
  all_goals exact hgetter h

end Run

/-! ## The whole ABI -/

/-- **Every run of the specification keeps `Full`**, provided the message calls it makes keep
`Full` and the three phases of an initialized contract. -/
theorem auction_spec_keeps_full (hcons : EthConserved) {T : ℕ} (hT : T < UInt256.size)
    (a : AccountAddress) {code : ByteArray} (hcode0 : code.size ≠ 0) (H : BlockHeader) :
    SpecKeeps auctionConfig auctionContract ∅ a code H T (FullQ (nowOf H)) := by
  intro i fork σ σ₀ g A I b₀ frame final ret rc howner hH htot hcode hbal hQ hrely hexec
  have hrelyOld : CallsKeep a code H T (EscrowQ (nowOf H)) (I.depth.val + 1) :=
    fun ph => hrely (some ph)
  cases i with
  | some ph =>
    exact auction_spec_keeps_escrow hcons hT a hcode0 H ph fork σ σ₀ g A I b₀ frame final ret rc
      howner hH htot hcode hbal hQ hrelyOld hexec
  | none =>
    replace hQ : Full (nowOf H) (slotsOf σ a) b₀ := hQ
    rcases hQ with hfresh | hrest
    · -- the contract is not initialized
      suffices hgoal : Run a code T I final ∧ At (Full (nowOf H)) a final from
        ⟨hgoal.1.code, hgoal.2⟩
      cases hexec with
      | intro hsel hsig hdec hst hbody =>
        subst hsig hst
        rw [selectorDispatchMsg_eq_dispatchList] at hsel
        have hmem := dispatchList_some_mem hsel
        have hns := noShadow_callargs hmem hdec
        obtain ⟨r, hb, hr⟩ := execFuncBody_block hbody
        exact fresh_transition_keeps hcons hT hcode0 howner hH hrely hmem (h := hb)
          (hr := hr.trans (resultState?_returned _ _ _)) (hrun := by exact ⟨rfl, htot, hcode⟩)
          (hfresh := by exact hfresh.congr (fun _ _ => rfl) _) (hns := hns)
      | fallback _ _ hfb _ _ _ _ =>
        rw [show auctionContract.fallback = none from rfl] at hfb
        cases hfb
      | receive hrecv _ _ _ _ =>
        have hnone : receiveDispatchMsg auctionContract I.calldata = none := by
          unfold receiveDispatchMsg; split <;> rfl
        rw [hnone] at hrecv
        cases hrecv
    · -- the contract is initialized and at rest
      have hkept := auction_spec_keeps_escrow hcons hT a hcode0 H .rest fork σ σ₀ g A I b₀ frame
        final ret rc howner hH htot hcode hbal hrest hrelyOld hexec
      exact ⟨hkept.1, Or.inr hkept.2⟩

end Auction
