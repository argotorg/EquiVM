import Proofs.CallDepth.BalanceStele
import Proofs.Auction.Spec

/-!
# Nouns auction house — the highest bid is held in escrow

**Escrow.**  While the auction is not settled, the contract holds at least `auction.amount` wei.

The invariant is stated at rest, when the reentrancy guard is free (`Rest`).  `createBid` and the
settle functions break it while they run: `createBid` refunds the previous bidder before it
records the new bid, and settling pays the owner.  What holds while they call other code are two
more properties, with the guard taken:

* `Bidding β`: the contract holds at least `β` wei and the auction is not settled;
* `Settling t`: the auction is settled or its amount is zero.

The three are proved together (`Phase`, `phaseProp`).  `Rest t` and `Settling t` also say that a
settled auction has ended by the time `t` of the current block: `createBid` checks that the
auction has not ended, so it does not run on a settled auction.
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach CallDepth

namespace Auction

variable {fork : Ethereum.Fork}

/-! ## The invariant on the slots and the balance -/

/-- `auction.amount`, slot 208. -/
def amountOf (f : Slots) : ℕ := (f ⟨208⟩).toNat

/-- `auction.endTime`, slot 210. -/
def endTimeOf (f : Slots) : ℕ := (f ⟨210⟩).toNat

/-- `auction.settled`: byte 20 of slot 211 is not zero. -/
def Settled (f : Slots) : Prop := (f ⟨211⟩).toNat / 2 ^ 160 % 256 ≠ 0

/-- **Escrow, at rest.**  The contract is initialized and the guard is free.  If the auction is
not settled, the balance `b` covers `auction.amount`.  If it is settled, it ended at `t` or
before. -/
def Rest (t : ℕ) (f : Slots) (b : ℕ) : Prop :=
  GuardInv ⟨1⟩ f ∧ (¬ Settled f → amountOf f ≤ b) ∧ (Settled f → endTimeOf f ≤ t)

/-- While `createBid` calls other code: the guard is taken, the balance is at least `β`, and the
auction is not settled. -/
def Bidding (β : ℕ) (f : Slots) (b : ℕ) : Prop :=
  GuardInv ⟨2⟩ f ∧ β ≤ b ∧ ¬ Settled f

/-- While a settle function calls other code: the guard is taken, and the auction is settled or
its amount is zero. -/
def Settling (t : ℕ) (f : Slots) (_b : ℕ) : Prop :=
  GuardInv ⟨2⟩ f ∧ (Settled f ∨ amountOf f = 0) ∧ (Settled f → endTimeOf f ≤ t)

/-- The three properties that are proved together. -/
inductive Phase where
  | rest
  | bidding (β : ℕ)
  | settling

/-- The property of a phase, at the block time `t`. -/
def phaseProp (t : ℕ) : Phase → Slots → ℕ → Prop
  | .rest => Rest t
  | .bidding β => Bidding β
  | .settling => Settling t

/-- The family of invariants, on the storage and the balance of the account. -/
def EscrowQ (t : ℕ) (ph : Phase) (st : Storage) (b : ℕ) : Prop :=
  phaseProp t ph (fun k => st.getD k ⟨0⟩) b

/-- The block time as the contract reads it. -/
def nowOf (H : BlockHeader) : ℕ := (UInt256.ofNat H.timestamp).toNat

theorem phaseProp_mono (t : ℕ) (ph : Phase) (f : Slots) {b b' : ℕ} (hb : b ≤ b')
    (h : phaseProp t ph f b) : phaseProp t ph f b' := by
  cases ph with
  | rest => exact ⟨h.1, fun hs => le_trans (h.2.1 hs) hb, h.2.2⟩
  | bidding β => exact ⟨h.1, le_trans h.2.1 hb, h.2.2⟩
  | settling => exact h

theorem escrowQ_mono (t : ℕ) (ph : Phase) : BalMono (EscrowQ t ph) :=
  fun _ _ _ hb h => phaseProp_mono t ph _ hb h

/-- The slots written by the assignments to `_paused`, `_owner`, `timeBuffer`, `reservePrice`
and `minBidIncrementPercentage`. -/
def AdminSlot (k : UInt256) : Prop :=
  k = ⟨51⟩ ∨ k = ⟨151⟩ ∨ k = ⟨203⟩ ∨ k = ⟨204⟩ ∨ k = ⟨205⟩

/-- The slots of the `auction` struct. -/
def AuctionSlot (k : UInt256) : Prop :=
  k = ⟨207⟩ ∨ k = ⟨208⟩ ∨ k = ⟨209⟩ ∨ k = ⟨210⟩ ∨ k = ⟨211⟩

/-- A property of the slots and the balance that only reads the initializer flags, `_status` and
the `auction` struct, and that holds once the auction has been reset. -/
structure PhaseOK (P : Slots → ℕ → Prop) : Prop where
  /-- The property reads only slots 0, 101 and 207–211. -/
  congr : ∀ (f f' : Slots) (b : ℕ), f' ⟨0⟩ = f ⟨0⟩ → f' ⟨101⟩ = f ⟨101⟩ →
    (∀ k, AuctionSlot k → f' k = f k) → P f b → P f' b
  /-- It holds of a new auction: amount zero, not settled. -/
  reset : ∀ (f f' : Slots) (b : ℕ), f' ⟨0⟩ = f ⟨0⟩ → f' ⟨101⟩ = f ⟨101⟩ →
    amountOf f' = 0 → ¬ Settled f' → P f b → P f' b

theorem guardInv_congr {s : UInt256} {f f' : Slots} (h0 : f' ⟨0⟩ = f ⟨0⟩)
    (h101 : f' ⟨101⟩ = f ⟨101⟩) (h : GuardInv s f) : GuardInv s f' := by
  unfold GuardInv Initialized at *
  rw [h0, h101]
  exact h

theorem settled_congr {f f' : Slots} (h : f' ⟨211⟩ = f ⟨211⟩) : Settled f' ↔ Settled f := by
  unfold Settled
  rw [h]

theorem phaseOK (t : ℕ) (ph : Phase) : PhaseOK (phaseProp t ph) := by
  constructor
  · intro f f' b h0 h101 ha h
    have h208 : amountOf f' = amountOf f := by
      unfold amountOf; rw [ha _ (Or.inr (Or.inl rfl))]
    have h210 : endTimeOf f' = endTimeOf f := by
      unfold endTimeOf; rw [ha _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]
    have h211 : Settled f' ↔ Settled f :=
      settled_congr (ha _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    cases ph with
    | rest =>
      exact ⟨guardInv_congr h0 h101 h.1, fun hs => h208 ▸ h.2.1 (fun hs' => hs (h211.mpr hs')),
        fun hs => h210 ▸ h.2.2 (h211.mp hs)⟩
    | bidding β => exact ⟨guardInv_congr h0 h101 h.1, h.2.1, fun hs => h.2.2 (h211.mp hs)⟩
    | settling =>
      refine ⟨guardInv_congr h0 h101 h.1, ?_, fun hs => h210 ▸ h.2.2 (h211.mp hs)⟩
      rcases h.2.1 with hs | hz
      · exact Or.inl (h211.mpr hs)
      · exact Or.inr (h208 ▸ hz)
  · intro f f' b h0 h101 hamt hns h
    cases ph with
    | rest =>
      exact ⟨guardInv_congr h0 h101 h.1, fun _ => by rw [hamt]; exact Nat.zero_le _,
        fun hs => absurd hs hns⟩
    | bidding β => exact ⟨guardInv_congr h0 h101 h.1, h.2.1, hns⟩
    | settling => exact ⟨guardInv_congr h0 h101 h.1, Or.inr hamt, fun hs => absurd hs hns⟩

/-! ## The `settled` flag in the packed slot -/

/-- Setting `auction.settled` sets the flag. -/
theorem settled_setTrue (w : UInt256) :
    (setBoolTrueOffset20Word w).toNat / 2 ^ 160 % 256 ≠ 0 := by
  rw [setBoolTrueOffset20Word_toNat]
  have h : (w.toNat % 2 ^ 160 + 2 ^ 160 + w.toNat / 2 ^ 168 * 2 ^ 168) / 2 ^ 160 % 256 = 1 := by
    have hlt : w.toNat % 2 ^ 160 < 2 ^ 160 := Nat.mod_lt _ (by positivity)
    have h168 : (2 : ℕ) ^ 168 = 2 ^ 160 * 256 := by norm_num
    rw [h168]
    omega
  rw [h]
  decide

/-- Clearing `auction.settled` clears the flag. -/
theorem settled_clear (w : UInt256) : (clearSettledWord w).toNat / 2 ^ 160 % 256 = 0 := by
  unfold clearSettledWord
  have hlt : w.toNat % 2 ^ 160 + 2 ^ 168 * (w.toNat / 2 ^ 168) < UInt256.size := by
    have hw : w.toNat < UInt256.size := w.val.isLt
    have h168 : (2 : ℕ) ^ 168 = 2 ^ 160 * 256 := by norm_num
    have hsize : UInt256.size = 2 ^ 168 * 2 ^ 88 := by norm_num [UInt256.size]
    have hmod : w.toNat % 2 ^ 160 < 2 ^ 160 := Nat.mod_lt _ (by positivity)
    have hdiv := Nat.div_add_mod w.toNat (2 ^ 168)
    have hmod168 : w.toNat % 2 ^ 168 < 2 ^ 168 := Nat.mod_lt _ (by positivity)
    omega
  rw [ulit_toNat' _ hlt]
  have hmod : w.toNat % 2 ^ 160 < 2 ^ 160 := Nat.mod_lt _ (by positivity)
  have h168 : (2 : ℕ) ^ 168 = 2 ^ 160 * 256 := by norm_num
  rw [h168]
  omega

/-- Writing `auction.bidder` keeps the flag. -/
theorem settled_setAddress (w addr : UInt256) (hcanon : addr.toNat < EVM.addressModulus) :
    (setAddressOffset0Word w addr).toNat / 2 ^ 160 % 256 = w.toNat / 2 ^ 160 % 256 := by
  rw [setAddressOffset0Word_toNat w addr hcanon]
  have hlt : addr.toNat < 2 ^ 160 := hcanon
  omega

/-! ## The state of a run -/

section Run

variable {a : AccountAddress} {code : ByteArray} {H : BlockHeader} {T : ℕ} {I : ExecutionEnv}

/-- The state of a run of the auction house in the account `a`: the environment is that of the
call, the total balance is at most `T`, and `a` holds `code`. -/
structure Run (a : AccountAddress) (code : ByteArray) (T : ℕ) (I : ExecutionEnv)
    (evm : EVM.State) : Prop where
  env : evm.executionEnv = I
  total : totalEth evm.accountMap ≤ T
  code : (evm.accountMap.getD a default).code = code

/-- `P` holds of the slots and the balance of `a`. -/
def At (P : Slots → ℕ → Prop) (a : AccountAddress) (evm : EVM.State) : Prop :=
  P (slotsOf evm.accountMap a) (balOf evm.accountMap a)

theorem Run.codeOwner (howner : I.codeOwner = a) {evm : EVM.State} (h : Run a code T I evm) :
    evm.executionEnv.codeOwner = a := by
  rw [h.env, howner]

/-- A read of a slot of the contract. -/
theorem Run.load (howner : I.codeOwner = a) {evm : EVM.State} (h : Run a code T I evm)
    (k : UInt256) :
    Stele.EVM.storageLoad evm evm.executionEnv.codeOwner k = slotsOf evm.accountMap a k := by
  rw [h.codeOwner howner, storageLoad_eq_slotsOf]

/-- After a write to one slot of the contract. -/
theorem Run.store₀ (hcode0 : code.size ≠ 0) (howner : I.codeOwner = a) {evm : EVM.State}
    (h : Run a code T I evm) (k w : UInt256) :
    Run a code T I (Stele.EVM.storageStore evm evm.executionEnv.codeOwner k w) ∧
      slotsOf (Stele.EVM.storageStore evm evm.executionEnv.codeOwner k w).accountMap a =
        Function.update (slotsOf evm.accountMap a) k w ∧
      balOf (Stele.EVM.storageStore evm evm.executionEnv.codeOwner k w).accountMap a =
        balOf evm.accountMap a := by
  rw [h.codeOwner howner]
  obtain ⟨acc, hacc⟩ := exists_account_of_holds (P := fun _ => True) hcode0 ⟨h.code, trivial⟩
  refine ⟨⟨(storageStore_executionEnv evm a k w).trans h.env, ?_,
    (code_storageStore evm a k w a).trans h.code⟩, slotsOf_storageStore hacc k w,
    balOf_storageStore evm a k w a⟩
  rw [totalEth_storageStore]; exact h.total

/-- `Run.store₀` for a state given by an equation. -/
theorem Run.step (hcode0 : code.size ≠ 0) (howner : I.codeOwner = a) {evm evm' : EVM.State}
    (h : Run a code T I evm) {k w : UInt256}
    (he : evm' = Stele.EVM.storageStore evm evm.executionEnv.codeOwner k w) :
    Run a code T I evm' ∧
      slotsOf evm'.accountMap a = Function.update (slotsOf evm.accountMap a) k w ∧
      balOf evm'.accountMap a = balOf evm.accountMap a := by
  subst he
  exact h.store₀ hcode0 howner k w

/-- After a write to one slot of the contract: the slot is updated and the balance is the
same. -/
theorem Run.store (hcode0 : code.size ≠ 0) (howner : I.codeOwner = a) {evm : EVM.State}
    (h : Run a code T I evm) (k w : UInt256) {P : Slots → ℕ → Prop}
    (hP : P (Function.update (slotsOf evm.accountMap a) k w) (balOf evm.accountMap a)) :
    Run a code T I (Stele.EVM.storageStore evm evm.executionEnv.codeOwner k w) ∧
      At P a (Stele.EVM.storageStore evm evm.executionEnv.codeOwner k w) := by
  rw [h.codeOwner howner]
  obtain ⟨acc, hacc⟩ := exists_account_of_holds (P := fun _ => True) hcode0 ⟨h.code, trivial⟩
  refine ⟨⟨(storageStore_executionEnv evm a k w).trans h.env, ?_,
    (code_storageStore evm a k w a).trans h.code⟩, ?_⟩
  · rw [totalEth_storageStore]; exact h.total
  · unfold At
    rw [slotsOf_storageStore hacc k w, balOf_storageStore]
    exact hP

/-- **A low-level call made by the contract.**  A call that fails changes no account.  A phase
that holds of the balance without the value sent holds after the call. -/
theorem call_keeps (hcons : EthConserved) (hT : T < UInt256.size) (howner : I.codeOwner = a)
    (hH : I.header = H)
    (hrely : CallsKeep a code H T (EscrowQ (nowOf H)) (I.depth.val + 1))
    {evm evm' : EVM.State} {target : EVM.Address} {value : ℤ} {calldata : EVM.Bytes} {z : Bool}
    {out : EVM.Bytes} {perm : Bool} (hrun : Run a code T I evm)
    (hsize : calldata.size < UInt256.size)
    (h : callViaEVM fork evm target value calldata (z, evm', out) perm) :
    (z = false → Run a code T I evm' ∧ evm'.accountMap = evm.accountMap) ∧
      ∀ ph, phaseProp (nowOf H) ph (slotsOf evm.accountMap a)
          (balOf evm.accountMap a - (EVM.wordOfInt value).toNat) →
        Run a code T I evm' ∧ At (phaseProp (nowOf H) ph) a evm' := by
  obtain ⟨henv, htot, hfalse, hkeep⟩ := callViaEVM_keeps (Q := EscrowQ (nowOf H)) hcons hT
    (fun i => escrowQ_mono _ i) (by rw [hrun.env]; exact hrely) (hrun.codeOwner howner)
    (by rw [hrun.env]; exact hH) (fun _ => hsize) hrun.total hrun.code h
  refine ⟨fun hz => ?_, fun ph hph => ?_⟩
  · have hmap := hfalse hz
    exact ⟨⟨henv.trans hrun.env, htot, by rw [hmap]; exact hrun.code⟩, hmap⟩
  · have hholds := hkeep ph hph
    exact ⟨⟨henv.trans hrun.env, htot, hholds.1⟩, hholds.2⟩

/-- `call_keeps` for a typed external call. -/
theorem typedCall_keeps (hcons : EthConserved) (hT : T < UInt256.size)
    (howner : I.codeOwner = a) (hH : I.header = H)
    (hrely : CallsKeep a code H T (EscrowQ (nowOf H)) (I.depth.val + 1))
    {evm evm' : EVM.State} {target : EVM.Address} {name : Ident} {value : ℤ}
    {args : List Value} {z : Bool} {out : EVM.Bytes} {perm : Bool} (hrun : Run a code T I evm)
    (h : typedCallViaEVM fork auctionConfig evm target name value args (z, evm', out) perm) :
    (z = false → Run a code T I evm' ∧ evm'.accountMap = evm.accountMap) ∧
      ∀ ph, phaseProp (nowOf H) ph (slotsOf evm.accountMap a)
          (balOf evm.accountMap a - (EVM.wordOfInt value).toNat) →
        Run a code T I evm' ∧ At (phaseProp (nowOf H) ph) a evm' := by
  obtain ⟨calldata, henc, hcall⟩ := h
  exact call_keeps hcons hT howner hH hrely hrun (encode_size henc) hcall

end Run

/-! ## Reading the snapshot of the auction -/

section Reads

variable {evm : EVM.State} {locals : Store} {s : Snapshot}

set_option maxRecDepth 4096 in
/-- The `settled` byte of a snapshot. -/
theorem settledByte_toNat (s : Snapshot) :
    s.settledByte.toNat = s.packed.toNat / 2 ^ 160 % 256 := by
  have h255 : (⟨255⟩ : UInt256).toNat = 2 ^ 8 - 1 := by decide
  have h160 : (⟨2 ^ 160⟩ : UInt256).toNat = 2 ^ 160 := by decide
  unfold Snapshot.settledByte Snapshot.settledSourceWord
  rw [uland_toNat, udiv_toNat, h255, h160]
  exact nat_land_mask_eq_mod _ 8

theorem settledByte_eq_zero_iff (s : Snapshot) :
    s.settledByte = ⟨0⟩ ↔ s.packed.toNat / 2 ^ 160 % 256 = 0 := by
  rw [← settledByte_toNat]
  constructor
  · intro h; rw [h]; rfl
  · intro h; exact u256_inj h

/-- `require(block.timestamp < _auction.endTime)`. -/
theorem eval_timeGuard (hs : locals.get? "_auction" = some s.value) :
    evalExpr? auctionConfig { contract := auctionContract, locals := locals } evm
      (.binary .lt now (auctionMemField "endTime")) =
      .ok (.bool (decide
        ((UInt256.ofNat evm.executionEnv.header.timestamp).toNat < s.endTime.toNat))) := by
  simp only [now, evalExpr?, snapshotEndSource hs, envValue, pure, bind, EvalResult.bind,
    evalBinaryOp?, Int.ofNat_eq_natCast, Int.ofNat_lt]

/-- When the minimum-bid check of `createBid` passes, the value sent is at least the amount of the
last bid. -/
theorem eval_minimumGuard_true (hs : locals.get? "_auction" = some s.value)
    (hpct : locals.get? "minBidIncrementPercentage" = none)
    (h : evalExpr? auctionConfig { contract := auctionContract, locals := locals } evm
      bidMinimumGuard = .ok (.bool true)) :
    s.amount.toNat ≤ evm.executionEnv.weiValue.toNat := by
  have hp : evalExpr? auctionConfig { contract := auctionContract, locals := locals } evm
      (.storage minBidIncRef) = .ok (.int (Int.ofNat
        (UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨205⟩)
          ⟨255⟩).toNat)) := by
    rw [minBidIncRef, scalarRead evm locals "minBidIncrementPercentage" (.int uint8Int)
      (auctionUint8LocAt ⟨205⟩ 0) hpct (by decide) rfl, loadUint8]
  have ha := snapshotAmountSource (evm := evm) hs
  by_cases hmul : s.amount.toNat *
      (UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨205⟩) ⟨255⟩).toNat <
        UInt256.size
  · have hprod := checkedMulSourceOk ha hp hmul
    have hd := divSourceOk hprod (b := ⟨100⟩) (rhs := .intLit 100)
      (by simp only [evalExpr?, pure]; rfl) (by decide)
    by_cases hadd : s.amount.toNat + (UInt256.div (UInt256.mul s.amount
        (UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨205⟩) ⟨255⟩))
          ⟨100⟩).toNat < UInt256.size
    · have hsum := checkedAddSourceOk ha hd hadd
      change evalExpr? _ _ _ bidMinimumExpr = _ at hsum
      change evalExpr? _ _ _ (.binary .ge (.env .callvalue) _) = _ at h
      simp only [evalExpr?, hsum, envValue, pure, bind, EvalResult.bind, evalBinaryOp?,
        Int.ofNat_eq_natCast, Int.ofNat_le] at h
      have hle : (s.amount + UInt256.div (UInt256.mul s.amount
          (UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨205⟩) ⟨255⟩))
            ⟨100⟩).toNat ≤ evm.executionEnv.weiValue.toNat := by
        simpa using h
      have hw : (s.amount + UInt256.div (UInt256.mul s.amount
          (UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨205⟩) ⟨255⟩))
            ⟨100⟩).toNat = s.amount.toNat + (UInt256.div (UInt256.mul s.amount
          (UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨205⟩) ⟨255⟩))
            ⟨100⟩).toNat := addWord_toNat _ _ hadd
      rw [hw] at hle
      omega
    · have hsum := checkedAddSourceOverflow ha hd (Nat.le_of_not_lt hadd)
      change evalExpr? _ _ _ bidMinimumExpr = _ at hsum
      change evalExpr? _ _ _ (.binary .ge (.env .callvalue) _) = _ at h
      simp only [evalExpr?, hsum, envValue, pure, bind, EvalResult.bind] at h
      cases h
  · have hprod := checkedMulSourceOverflow ha hp (Nat.le_of_not_lt hmul)
    change evalExpr? _ _ _ bidProductExpr = .revert at hprod
    simp only [bidMinimumGuard, bidMinimumExpr, u256, evalExpr?, hprod, envValue, ha, pure,
      bind, EvalResult.bind] at h
    cases h

end Reads

/-! ## Frames and exact writes -/

section Writes

variable {evm evm' : EVM.State} {L : Store} {stele' : Frame}

/-- A frame that agrees with a frame of the auction house is one. -/
theorem agrees_literal {N : List Ident} {s : Frame}
    (h : FrameAgrees N { contract := auctionContract, locals := L } s) :
    s = { contract := auctionContract, locals := s.locals } :=
  frame_eq_of_contract h.1 h.2.1

/-- An assignment to a field of `auction` whose stored word is known. -/
theorem write_field {stele : Frame} {evm'' : EVM.State} {name : Ident} {ty : StorageType}
    {loc : StorageLoc} {value : Value} (hc : stele.contract = auctionContract)
    (ha : stele.locals.get? "auction" = none)
    (hty : storageTypeAt? auctionContract.storage
      { base := "auction", steps := [.field name] } = some ty)
    (hloc : auctionStorageLayout { base := "auction", steps := [.field name] } =
      some (.leaf loc))
    (hleaf : (∃ t, ty = .elem t) ∨ (∃ n, ty = .contract n))
    (hstore : storageLocStore evm loc value = some evm'')
    (h : assignStorageRef? auctionConfig stele evm .storage (aField name) value =
      .ok (stele', evm')) :
    stele' = stele ∧ evm' = evm'' := by
  have hval := assignStorageRef_storage_scalar_value (cfg := auctionConfig)
    (layout := auctionStorageLayout) (stele := stele) (evm := evm) (slot := aField name)
    (er := ({ base := "auction", steps := [.field name] } : EvaledStorageRef)) (ty := ty)
    (loc := loc) ha
    (by simp [aField, evalStorageRef, evalStorageRefSteps, evalStorageRefStep, EvalResult.bind,
      pure, bind])
    (by rw [hc]; exact hty) rfl hloc hleaf hstore
  rw [hval] at h
  simp only [EvalResult.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

variable {stele : Frame}

/-- `auction.amount = word`. -/
theorem write_amount (hc : stele.contract = auctionContract)
    (ha : stele.locals.get? "auction" = none) (word : UInt256)
    (h : assignStorageRef? auctionConfig stele evm .storage (aField "amount")
      (.int (Int.ofNat word.toNat)) = .ok (stele', evm')) :
    stele' = stele ∧
      evm' = Stele.EVM.storageStore evm evm.executionEnv.codeOwner ⟨208⟩ word :=
  write_field (ty := uint256St) (loc := auctionUint256Loc ⟨208⟩) hc ha (by decide) rfl
    (Or.inl ⟨_, rfl⟩) (storageLocStore_uint256 evm ⟨208⟩ word) h

/-- `auction.settled = true`. -/
theorem write_settled_true (hc : stele.contract = auctionContract)
    (ha : stele.locals.get? "auction" = none)
    (h : assignStorageRef? auctionConfig stele evm .storage (aField "settled") (.bool true) =
      .ok (stele', evm')) :
    stele' = stele ∧
      evm' = Stele.EVM.storageStore evm evm.executionEnv.codeOwner ⟨211⟩
        (setBoolTrueOffset20Word
          (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨211⟩)) :=
  write_field (ty := boolSt) (loc := auctionBoolLocAt ⟨211⟩ 20) hc ha (by decide) rfl
    (Or.inl ⟨_, rfl⟩) (storageLocStore_bool_true_offset20 evm ⟨211⟩) h

/-- `auction.settled = false`. -/
theorem write_settled_false (hc : stele.contract = auctionContract)
    (ha : stele.locals.get? "auction" = none)
    (h : assignStorageRef? auctionConfig stele evm .storage (aField "settled") (.bool false) =
      .ok (stele', evm')) :
    stele' = stele ∧
      evm' = Stele.EVM.storageStore evm evm.executionEnv.codeOwner ⟨211⟩
        (clearSettledWord (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨211⟩)) :=
  write_field (ty := boolSt) (loc := auctionBoolLocAt ⟨211⟩ 20) hc ha (by decide) rfl
    (Or.inl ⟨_, rfl⟩) (storageLocStore_settledFalse evm ⟨211⟩) h

/-- `auction.bidder = msg.sender`. -/
theorem write_bidder (hc : stele.contract = auctionContract)
    (ha : stele.locals.get? "auction" = none)
    (h : assignStorageRef? auctionConfig stele evm .storage (aField "bidder")
      (.address evm.executionEnv.source) = .ok (stele', evm')) :
    stele' = stele ∧
      evm' = Stele.EVM.storageStore evm evm.executionEnv.codeOwner ⟨211⟩
        (setAddressOffset0Word (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨211⟩)
          (solcSourceWord evm.executionEnv)) := by
  have hw := storageLocStore_address_offset0 evm ⟨211⟩ (solcSourceWord evm.executionEnv)
    (solcSourceWord_canonical evm.executionEnv)
  rw [solcSource_ofNat] at hw
  exact write_field (ty := addrSt) (loc := auctionAddrLoc ⟨211⟩) hc ha (by decide) rfl
    (Or.inl ⟨_, rfl⟩) hw h

end Writes

/-! ## Paying out, while bidding -/

section Bidding

variable {a : AccountAddress} {code : ByteArray} {H : BlockHeader} {T : ℕ} {I : ExecutionEnv}

/-- The value of the local `amount`, as the word a call sends. -/
theorem eval_amount_local {evm : EVM.State} {L : Store} {x : UInt256} {sendVal : ℤ}
    (hamount : L.get? "amount" = some (.int (Int.ofNat x.toNat)))
    (h : evalExpr? auctionConfig { contract := auctionContract, locals := L } evm
      (.var "amount") = .ok (.int sendVal)) : EVM.wordOfInt sendVal = x := by
  simp only [evalExpr?, hamount, EvalResult.ofOption, EvalResult.ok.injEq, Value.int.injEq] at h
  rw [← h]
  exact wordOfInt_ofNat_toNat x

/-- **`_safeTransferETHWithFallback`, called by `createBid`.**  The function sends `amount` wei
once: with the low-level call, or, if that call fails, to `weth`.  So if the contract holds
`β + amount` before, it holds at least `β` after, whatever the code it calls does. -/
theorem safeTransfer_bidding (hcons : EthConserved) (hT : T < UInt256.size)
    (howner : I.codeOwner = a) (hH : I.header = H)
    (hrely : CallsKeep a code H T (EscrowQ (nowOf H)) (I.depth.val + 1))
    {evm evm' : EVM.State} {L : Store} {x : UInt256} {β : ℕ} {r : ExecResult}
    (hrun : Run a code T I evm) (hat : At (Bidding (β + x.toNat)) a evm)
    (hamount : L.get? "amount" = some (.int (Int.ofNat x.toNat)))
    (h : ExecBlock fork auctionConfig { contract := auctionContract, locals := L } evm
      safeTransferETHWithFallback.body r)
    (hr : resultState? r = some evm') :
    Run a code T I evm' ∧ At (Bidding β) a evm' := by
  -- what `Bidding` says once `x` wei have left
  have hdebit : ∀ {e : EVM.State}, At (Bidding (β + x.toNat)) a e →
      phaseProp (nowOf H) (.bidding β) (slotsOf e.accountMap a)
        (balOf e.accountMap a - x.toNat) := fun hb => ⟨hb.1, by have := hb.2.1; omega, hb.2.2⟩
  have hweaken : ∀ {e : EVM.State}, At (Bidding (β + x.toNat)) a e → At (Bidding β) a e :=
    fun hb => ⟨hb.1, by have := hb.2.1; omega, hb.2.2⟩
  -- _freePtr = _freePtr + 32
  obtain ⟨f₁, hf₁, h⟩ := quiet_prefix (N := ["_freePtr"])
    (pre := [advanceFreePtr (.intLit 32)]) (.cons (.assignLocal (by simp)) .nil)
    (.cons .assign .nil) h hr
  have hamount₁ : f₁.locals.get? "amount" = some (.int (Int.ofNat x.toNat)) :=
    (hf₁.2.2 "amount" (by simp)).trans hamount
  rw [agrees_literal hf₁] at h
  -- (success, _data) = to.call{value: amount}("")
  obtain ⟨target, sendVal, calldata, z, evm₁, out, -, heth, hdata, hcall, h⟩ :=
    execBlock_lowLevelCall_cons_state h hr
  have hx := eval_amount_local hamount₁ heth
  obtain ⟨hfalse, hkeep⟩ := call_keeps hcons hT howner hH hrely hrun
    (rawData_size (Or.inl rfl) hdata) hcall
  rw [hx] at hkeep
  obtain ⟨hrun₁, hat₁⟩ := hkeep (.bidding β) (hdebit hat)
  have hat₁' : z = false → At (Bidding (β + x.toNat)) a evm₁ := by
    intro hz
    have hmap := (hfalse hz).2
    unfold At
    rw [hmap]
    exact hat
  -- if (_data.length != 0) { _freePtr = … }
  obtain ⟨f₂, hf₂, h⟩ := quiet_prefix (N := ["_freePtr"])
    (pre := [.ite (.binary .ne (localBytesLength "_data") (.intLit 0))
      [advanceFreePtr (wordRoundedSize (.binary .add (localBytesLength "_data") (.intLit 32)))]
      []])
    (.cons (.ite (.cons (.assignLocal (by simp)) .nil) .nil) .nil)
    (.cons (.ite (.cons .assign .nil) .nil) .nil) h hr
  have hamount₂ : f₂.locals.get? "amount" = some (.int (Int.ofNat x.toNat)) := by
    rw [hf₂.2.2 "amount" (by simp)]
    exact (store_get_ne _ _ (by decide)).trans ((store_get_ne _ _ (by decide)).trans hamount₁)
  have hsuccess₂ : f₂.locals.get? "success" = some (.bool z) := by
    rw [hf₂.2.2 "success" (by simp)]
    exact (store_get_ne _ _ (by decide)).trans (store_get_self _ _ _)
  have hf₂lit : f₂ = { contract := auctionContract, locals := f₂.locals } :=
    frame_eq_of_contract hf₂.1 hf₂.2.1
  rw [hf₂lit] at h
  -- if (!success) { weth.deposit{value: amount}(); weth.transfer(to, amount) }
  have hfinal : ∃ f₃ e₃, (Run a code T I e₃ ∧ At (Bidding β) a e₃) ∧
      ExecBlock fork auctionConfig f₃ e₃ [.return [.var "_freePtr"]] r := by
    rcases execBlock_ite_cons_state
        (.cons .require (.cons .externalCall (.cons .lowLevelCall
          (.cons .require (.cons .assign (.cons .letDecl .nil)))))) .nil h hr with
      ⟨hcond, f₃, e₃, hthen, hrest⟩ | ⟨-, f₃, e₃, helse, hrest⟩
    · -- the low-level call failed: nothing was sent
      have hz : z = false := by
        simp only [evalExpr?, hsuccess₂, EvalResult.ofOption, bind, EvalResult.bind,
          evalUnaryOp?] at hcond
        cases z
        · rfl
        · simp at hcond
      have hr₃ : resultState? (ExecResult.ok f₃ e₃) = some e₃ := rfl
      obtain ⟨-, hthen⟩ := execBlock_require_cons_state hthen hr₃
      -- weth.deposit{value: amount}()
      obtain ⟨target₂, sendVal₂, argVals₂, evm₂, out₂, value₂, -, heth₂, -, hcall₂, -, hthen⟩ :=
        execBlock_externalCall_cons_state hthen hr₃
      have hx₂ := eval_amount_local hamount₂ heth₂
      obtain ⟨-, hkeep₂⟩ := typedCall_keeps hcons hT howner hH hrely hrun₁ hcall₂
      rw [hx₂] at hkeep₂
      obtain ⟨hrun₂, hat₂⟩ := hkeep₂ (.bidding β) (hdebit (hat₁' hz))
      -- weth.transfer(to, amount)
      obtain ⟨target₃, sendVal₃, calldata₃, z₃, evm₃, out₃, -, heth₃, hdata₃, hcall₃, hthen⟩ :=
        execBlock_lowLevelCall_cons_state hthen hr₃
      have hzero : EVM.wordOfInt sendVal₃ = ⟨0⟩ := by
        simp only [evalExpr?, pure, EvalResult.ok.injEq, Value.int.injEq] at heth₃
        rw [← heth₃]
        rfl
      obtain ⟨-, hkeep₃⟩ := call_keeps hcons hT howner hH hrely hrun₂
        (rawData_size (Or.inr rfl) hdata₃) hcall₃
      rw [hzero] at hkeep₃
      obtain ⟨hrun₃, hat₃⟩ := hkeep₃ (.bidding β) (by
        have h0 : (⟨0⟩ : UInt256).toNat = 0 := rfl
        rw [h0, Nat.sub_zero]
        exact hat₂)
      -- require(_transferSuccess); _freePtr = …; bool _xfer = …
      obtain ⟨f₄, -, hnil⟩ := quiet_prefix (N := ["_freePtr", "_xfer"])
        (pre := [.require (.var "_transferSuccess"),
          advanceFreePtr (wordRoundedSize (localBytesLength "_transferData")),
          .letDecl "_xfer" (some boolTy) (.abiDecode boolTy (.var "_transferData"))])
        (rest := [])
        (.cons .require (.cons (.assignLocal (by simp)) (.cons (.letDecl (by simp)) .nil)))
        (.cons .require (.cons .assign (.cons .letDecl .nil))) hthen hr₃
      cases execBlock_nil_state hnil
      exact ⟨_, _, ⟨hrun₃, hat₃⟩, hrest⟩
    · -- the low-level call succeeded
      cases execBlock_nil_state helse
      exact ⟨_, _, ⟨hrun₁, hat₁⟩, hrest⟩
  obtain ⟨f₃, e₃, hgoal, hret⟩ := hfinal
  rcases execBlock_return_cons hret with rfl | ⟨vs, -, rfl⟩
  · simp at hr
  · simp only [resultState?_returned, Option.some.injEq] at hr
    subst hr
    exact hgoal

end Bidding

/-! ## Settling and creating an auction -/

section Settling

variable {a : AccountAddress} {code : ByteArray} {H : BlockHeader} {T : ℕ} {I : ExecutionEnv}

/-- While settling, every call the contract makes keeps `Settling`: it does not read the
balance. -/
theorem settlingRules (hcons : EthConserved) (hT : T < UInt256.size) (howner : I.codeOwner = a)
    (hH : I.header = H)
    (hrely : CallsKeep a code H T (EscrowQ (nowOf H)) (I.depth.val + 1)) :
    EffectRules fork auctionConfig auctionContract storageNames (fun _ => False) RawData
      (fun evm evm' => Run a code T I evm ∧ At (Settling (nowOf H)) a evm →
        Run a code T I evm' ∧ At (Settling (nowOf H)) a evm') where
  refl _ h := h
  trans h₁ h₂ h := h₂ (h₁ h)
  assign _ _ href _ _ := href.elim
  typedCall := by
    intro evm target name value args z evm' out perm h hst
    exact (typedCall_keeps hcons hT howner hH hrely hst.1 h).2 .settling hst.2
  rawCall := by
    intro stele evm cdata target value calldata z evm' out perm hc hD heval h hst
    exact (call_keeps hcons hT howner hH hrely hst.1 (rawData_size hD heval) h).2 .settling hst.2

/-- The statements of `_settleAuction` after `auction.settled = true`: the calls to `nouns` and
the payment to the owner. -/
def settleTail : List Stmt :=
  settleAuctionFn.body.drop 6

theorem effects_settleTail :
    EffectsBlock auctionContract storageNames (fun _ => False) RawData settleTail :=
  .cons
    (.ite (.cons .require (.cons (.externalCall (by simp [storageNames])) .nil))
      (.cons .require (.cons (.externalCall (by simp [storageNames])) .nil)))
    (.cons (.ite (.cons (effects_call_safeTransfer (by simp [storageNames])) .nil) .nil)
      (.cons .return .nil))

/-- **`_settleAuction`.**  It marks the auction settled after checking that it has ended, and
only then calls other code.  From there on `Settling` holds. -/
theorem settle_body (hcons : EthConserved) (hT : T < UInt256.size) (hcode0 : code.size ≠ 0)
    (howner : I.codeOwner = a) (hH : I.header = H)
    (hrely : CallsKeep a code H T (EscrowQ (nowOf H)) (I.depth.val + 1))
    {evm evm' : EVM.State} {L : Store} {r : ExecResult}
    (hrun : Run a code T I evm) (hguard : GuardInv ⟨2⟩ (slotsOf evm.accountMap a))
    (hns : NoShadow storageNames L)
    (h : ExecBlock fork auctionConfig { contract := auctionContract, locals := L } evm
      settleAuctionFn.body r)
    (hr : resultState? r = some evm') :
    Run a code T I evm' ∧ At (Settling (nowOf H)) a evm' := by
  -- Auction memory _auction = auction
  obtain ⟨v, hv, h⟩ := execBlock_letDecl_cons_state h hr
  rw [snapshotSourceRead evm L (hns "auction" (by simp [storageNames]))] at hv
  cases hv
  -- _freePtr = _freePtr + 192
  obtain ⟨f₁, hf₁, h⟩ := quiet_prefix (N := ["_freePtr"])
    (pre := [advanceFreePtr (.intLit 192)]) (.cons (.assignLocal (by simp)) .nil)
    (.cons .assign .nil) h hr
  have hsnap : f₁.locals.get? "_auction" = some (snapshotOfState evm).value :=
    (hf₁.2.2 "_auction" (by simp)).trans (store_get_self _ _ _)
  have hns₁ : NoShadow storageNames f₁.locals :=
    hf₁.noShadow (by decide) (hns.insert (by simp [storageNames]) _)
  rw [agrees_literal hf₁] at h
  -- require(_auction.startTime != 0); require(!_auction.settled)
  obtain ⟨-, h⟩ := execBlock_require_cons_state h hr
  obtain ⟨-, h⟩ := execBlock_require_cons_state h hr
  -- require(block.timestamp >= _auction.endTime)
  obtain ⟨hend, h⟩ := execBlock_require_cons_state h hr
  rw [settleEndGuardSource hsnap] at hend
  have hendle : (snapshotOfState evm).endTime.toNat ≤ nowOf H := by
    have hle : (snapshotOfState evm).endTime.toNat ≤
        (UInt256.ofNat evm.executionEnv.header.timestamp).toNat := by simpa using hend
    rw [hrun.env, hH] at hle
    exact hle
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
    (P := Settling (nowOf H))
    ⟨guardInv_congr (Function.update_of_ne (by decide) _ _)
        (Function.update_of_ne (by decide) _ _) hguard,
      Or.inl (by unfold Settled; rw [Function.update_self]; exact settled_setTrue _),
      fun _ => by
        unfold endTimeOf
        rw [Function.update_of_ne (by decide), ← hrun.load howner ⟨210⟩]
        exact hendle⟩
  -- the calls to `nouns` and the payment to the owner
  exact Post.of_resultState
    (ExecBlock.effects (settlingRules hcons hT howner hH hrely) h rfl hns₁ effects_settleTail)
    hr ⟨hrun₂, hat₂⟩

/-- **`_createAuction`.**  It calls `nouns.mint()` and then starts a new auction, with amount
zero and not settled, or pauses the contract.  Each phase holds again afterwards. -/
theorem create_body (hcons : EthConserved) (hT : T < UInt256.size) (hcode0 : code.size ≠ 0)
    (howner : I.codeOwner = a) (hH : I.header = H)
    (hrely : CallsKeep a code H T (EscrowQ (nowOf H)) (I.depth.val + 1)) (ph : Phase)
    {evm evm' : EVM.State} {L : Store} {r : ExecResult}
    (hrun : Run a code T I evm) (hat : At (phaseProp (nowOf H) ph) a evm)
    (hns : NoShadow storageNames L)
    (h : ExecBlock fork auctionConfig { contract := auctionContract, locals := L } evm
      createAuctionFn.body r)
    (hr : resultState? r = some evm') :
    Run a code T I evm' ∧ At (phaseProp (nowOf H) ph) a evm' := by
  have hok := phaseOK (nowOf H) ph
  obtain ⟨target, sendVal, argVals, -, heth, -, hcases⟩ :=
    execBlock_checkedCall_cons_state (by repeat constructor) (by repeat constructor) h hr
  have hzero : EVM.wordOfInt sendVal = ⟨0⟩ := by
    simp only [evalExpr?, pure, EvalResult.ok.injEq, Value.int.injEq] at heth
    rw [← heth]
    rfl
  have hbal0 : phaseProp (nowOf H) ph (slotsOf evm.accountMap a)
      (balOf evm.accountMap a - (EVM.wordOfInt sendVal).toNat) := by
    have h0 : (⟨0⟩ : UInt256).toNat = 0 := rfl
    rw [hzero, h0, Nat.sub_zero]
    exact hat
  rcases hcases with ⟨evm₁, out, value, f₁, e₁, hcall, -, hb, hrest⟩ |
    ⟨evm₁, out, f₁, e₁, hcall, hb, hrest⟩
  · -- `nouns.mint()` succeeded: a new auction
    obtain ⟨hrun₁, hat₁⟩ := (typedCall_keeps hcons hT howner hH hrely hrun hcall).2 ph hbal0
    cases execBlock_nil_state hrest
    simp only [resultState?_ok, Option.some.injEq] at hr
    subst hr
    have hr₁ : resultState? (ExecResult.ok f₁ e₁) = some e₁ := rfl
    obtain ⟨f₂, hf₂, hb⟩ := quiet_prefix (N := ["startTime", "endTime"])
      (pre := [.letDecl "startTime" (some uint256) now,
        .letDecl "endTime" (some uint256)
          (u256 (.binary .add (.var "startTime") (.storage durationRef)))])
      (.cons (.letDecl (by simp)) (.cons (.letDecl (by simp)) .nil))
      (.cons .letDecl (.cons .letDecl .nil)) hb hr₁
    have hns₂ : NoShadow storageNames f₂.locals :=
      hf₂.noShadow (by decide) (hns.insert (by simp [storageNames]) _)
    have hauc := hns₂ "auction" (by simp [storageNames])
    have hc₂ : f₂.contract = auctionContract := hf₂.1
    -- auction.nounId = nounId
    obtain ⟨v₁, s₁, m₁, -, ha₁, hb1⟩ := execBlock_assign_cons_state hb hr₁
    obtain ⟨rfl, w₁, hm₁⟩ := assign_field (ty := uint256St) (loc := auctionUint256Loc ⟨207⟩) hc₂
      hauc (by decide) rfl (Or.inl ⟨_, rfl⟩) ha₁
    obtain ⟨hrunA, hsA, hbA⟩ := hrun₁.step hcode0 howner hm₁
    -- auction.amount = 0
    obtain ⟨v₂, s₂, m₂, hv₂, ha₂, hb2⟩ := execBlock_assign_cons_state hb1 hr₁
    have hv₂' : v₂ = .int (Int.ofNat (⟨0⟩ : UInt256).toNat) := by
      simp only [evalExpr?, pure] at hv₂
      cases hv₂
      rfl
    subst hv₂'
    obtain ⟨rfl, hm₂⟩ := write_amount hc₂ hauc ⟨0⟩ ha₂
    obtain ⟨hrunB, hsB, hbB⟩ := hrunA.step hcode0 howner hm₂
    -- auction.startTime = startTime
    obtain ⟨v₃, s₃, m₃, -, ha₃, hb3⟩ := execBlock_assign_cons_state hb2 hr₁
    obtain ⟨rfl, w₃, hm₃⟩ := assign_field (ty := uint256St) (loc := auctionUint256Loc ⟨209⟩) hc₂
      hauc (by decide) rfl (Or.inl ⟨_, rfl⟩) ha₃
    obtain ⟨hrunC, hsC, hbC⟩ := hrunB.step hcode0 howner hm₃
    -- auction.endTime = endTime
    obtain ⟨v₄, s₄, m₄, -, ha₄, hb4⟩ := execBlock_assign_cons_state hb3 hr₁
    obtain ⟨rfl, w₄, hm₄⟩ := assign_field (ty := uint256St) (loc := auctionUint256Loc ⟨210⟩) hc₂
      hauc (by decide) rfl (Or.inl ⟨_, rfl⟩) ha₄
    obtain ⟨hrunD, hsD, hbD⟩ := hrunC.step hcode0 howner hm₄
    -- auction.bidder = address(0)
    obtain ⟨v₅, s₅, m₅, -, ha₅, hb5⟩ := execBlock_assign_cons_state hb4 hr₁
    obtain ⟨rfl, w₅, hm₅⟩ := assign_field (ty := addrSt) (loc := auctionAddrLoc ⟨211⟩) hc₂
      hauc (by decide) rfl (Or.inl ⟨_, rfl⟩) ha₅
    obtain ⟨hrunE, hsE, hbE⟩ := hrunD.step hcode0 howner hm₅
    -- auction.settled = false
    obtain ⟨v₆, s₆, m₆, hv₆, ha₆, hb6⟩ := execBlock_assign_cons_state hb5 hr₁
    have hv₆' : v₆ = .bool false := by
      simp only [evalExpr?, pure] at hv₆
      cases hv₆
      rfl
    subst hv₆'
    obtain ⟨rfl, hm₆⟩ := write_settled_false hc₂ hauc ha₆
    obtain ⟨hrunF, hsF, hbF⟩ := hrunE.step hcode0 howner hm₆
    cases execBlock_nil_state hb6
    refine ⟨hrunF, ?_⟩
    unfold At
    rw [hbF, hbE, hbD, hbC, hbB, hbA]
    refine hok.reset (slotsOf evm₁.accountMap a) _ _ ?_ ?_ ?_ ?_ hat₁
    · rw [hsF, hsE, hsD, hsC, hsB, hsA]
      repeat rw [Function.update_of_ne (by decide)]
    · rw [hsF, hsE, hsD, hsC, hsB, hsA]
      repeat rw [Function.update_of_ne (by decide)]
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
  · -- `nouns.mint()` failed: nothing changed, and the contract may be paused
    obtain ⟨hrun₁, hmap⟩ := (typedCall_keeps hcons hT howner hH hrely hrun hcall).1 rfl
    have hat₁ : At (phaseProp (nowOf H) ph) a evm₁ := by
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
      exact hrun₁.store hcode0 howner ⟨51⟩ w
        (hok.congr _ _ _ (Function.update_of_ne (by decide) _ _)
          (Function.update_of_ne (by decide) _ _)
          (fun k hk => Function.update_of_ne (by
            rcases hk with rfl | rfl | rfl | rfl | rfl <;> decide) _ _) hat₁)
    · -- any other failure reverts
      obtain ⟨hfalse, -⟩ := execBlock_require_cons_state helse
        (rfl : resultState? (ExecResult.ok f₂ e₂) = some e₂)
      simp only [evalExpr?, pure, EvalResult.ok.injEq, Value.bool.injEq] at hfalse
      cases hfalse

end Settling

/-! ## `createBid` -/

section CreateBid

variable {a : AccountAddress} {code : ByteArray} {H : BlockHeader} {T : ℕ} {I : ExecutionEnv}

/-- The parameter `amount` of `_safeTransferETHWithFallback`, when `createBid` calls it: the
amount of the last bid. -/
theorem refund_amount_local {evm : EVM.State} {L : Store} {s : Snapshot} {argVals : List Value}
    {locals : Store} (hsnap : L.get? "_auction" = some s.value)
    (hargs : evalExprs? auctionConfig { contract := auctionContract, locals := L } evm
      [.var "lastBidder", auctionMemField "amount", .intLit 320] = .ok argVals)
    (hbind : bindParams? safeTransferETHWithFallback.toCallable.params argVals = some locals) :
    locals.get? "amount" = some (.int (Int.ofNat s.amount.toNat)) := by
  unfold evalExprs? at hargs
  cases h1 : evalExpr? auctionConfig { contract := auctionContract, locals := L } evm
      (.var "lastBidder") with
  | ok v1 =>
    simp only [h1, bind, EvalResult.bind] at hargs
    unfold evalExprs? at hargs
    simp only [snapshotAmountSource hsnap, bind, EvalResult.bind] at hargs
    unfold evalExprs? at hargs
    simp only [evalExpr?, evalExprs?, pure, bind, EvalResult.bind, EvalResult.ok.injEq] at hargs
    subst hargs
    simp only [bindParams?, FunctionDecl.toCallable, safeTransferETHWithFallback, bind,
      Option.bind, pure, Option.some.injEq] at hbind
    subst hbind
    exact (store_get_ne _ _ (by decide)).trans (store_get_self _ _ _)
  | revert => simp [h1, bind, EvalResult.bind] at hargs
  | error e => simp [h1, bind, EvalResult.bind] at hargs

set_option maxHeartbeats 2000000 in
/-- **`createBid`, with the guard free.**  The run starts after the value of the call has been
credited: the balance is `b₀` plus the value, and `Rest` holds of `b₀`.  The previous bid is paid
back before the new one is recorded; the contract then holds at least the value sent, which is
the new amount. -/
theorem createBid_rest (hcons : EthConserved) (hT : T < UInt256.size) (hcode0 : code.size ≠ 0)
    (howner : I.codeOwner = a) (hH : I.header = H)
    (hrely : CallsKeep a code H T (EscrowQ (nowOf H)) (I.depth.val + 1))
    {evm evm' : EVM.State} {L : Store} {b₀ : ℕ} {r : ExecResult}
    (hrun : Run a code T I evm)
    (hbal : balOf evm.accountMap a = b₀ + I.weiValue.toNat)
    (hrest : Rest (nowOf H) (slotsOf evm.accountMap a) b₀)
    (hns : NoShadow storageNames L)
    (h : ExecBlock fork auctionConfig { contract := auctionContract, locals := L } evm
      createBidTransition.body r)
    (hr : resultState? r = some evm') :
    Run a code T I evm' ∧ At (Rest (nowOf H)) a evm' := by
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
  obtain ⟨hrun1, hs1, hb1⟩ := hrun.step hcode0 howner hm1
  -- Auction memory _auction = auction
  obtain ⟨vs, hvs, h3⟩ := execBlock_letDecl_cons_state
    (name := "_auction") (ty := none) (e := .storage auctionRef) h2 hr
  rw [snapshotSourceRead m1 L (hns "auction" (by simp [storageNames]))] at hvs
  cases hvs
  have hsnap : (L.insert "_auction" (snapshotOfState m1).value).get? "_auction" =
      some (snapshotOfState m1).value := store_get_self _ _ _
  have hns1 : NoShadow storageNames (L.insert "_auction" (snapshotOfState m1).value) :=
    hns.insert (by simp [storageNames]) _
  -- the slots the snapshot was read from
  have hamt : (snapshotOfState m1).amount.toNat = amountOf (slotsOf evm.accountMap a) := by
    show (Stele.EVM.storageLoad m1 m1.executionEnv.codeOwner ⟨208⟩).toNat = _
    rw [hrun1.load howner, hs1, Function.update_of_ne (by decide)]
    rfl
  have hendt : (snapshotOfState m1).endTime.toNat = endTimeOf (slotsOf evm.accountMap a) := by
    show (Stele.EVM.storageLoad m1 m1.executionEnv.codeOwner ⟨210⟩).toNat = _
    rw [hrun1.load howner, hs1, Function.update_of_ne (by decide)]
    rfl
  -- require(_auction.nounId == nounId)
  obtain ⟨-, h4⟩ := execBlock_require_cons_state h3 hr
  -- require(block.timestamp < _auction.endTime)
  obtain ⟨htime, h5⟩ := execBlock_require_cons_state h4 hr
  rw [eval_timeGuard hsnap] at htime
  have hlt : nowOf H < endTimeOf (slotsOf evm.accountMap a) := by
    have hlt' : (UInt256.ofNat m1.executionEnv.header.timestamp).toNat <
        (snapshotOfState m1).endTime.toNat := by simpa using htime
    rw [hrun1.env, hH, hendt] at hlt'
    exact hlt'
  -- so the auction is not settled, and the balance covers the last bid
  have hunsettled : ¬ Settled (slotsOf evm.accountMap a) := fun hs => by
    have := hrest.2.2 hs
    omega
  have hcover : amountOf (slotsOf evm.accountMap a) ≤ b₀ := hrest.2.1 hunsettled
  -- require(msg.value >= reservePrice)
  obtain ⟨-, h6⟩ := execBlock_require_cons_state h5 hr
  -- require(msg.value >= _auction.amount + _auction.amount * minBidIncrementPercentage / 100)
  obtain ⟨hmin, h7⟩ := execBlock_require_cons_state h6 hr
  have hvalue : amountOf (slotsOf evm.accountMap a) ≤ I.weiValue.toNat := by
    have := eval_minimumGuard_true hsnap
      ((store_get_ne _ _ (by decide)).trans
        (hns "minBidIncrementPercentage" (by simp [storageNames]))) hmin
    rw [hamt, hrun1.env] at this
    exact this
  -- address lastBidder = _auction.bidder
  obtain ⟨vb, -, h8⟩ := execBlock_letDecl_cons_state h7 hr
  have hns2 : NoShadow storageNames
      ((L.insert "_auction" (snapshotOfState m1).value).insert "lastBidder" vb) :=
    hns1.insert (by simp [storageNames]) _
  -- the state when the refund starts
  have hat1 : At (Bidding (I.weiValue.toNat + (snapshotOfState m1).amount.toNat)) a m1 := by
    unfold At
    rw [hs1, hb1, hbal, hamt]
    refine ⟨hrest.1.set ⟨2⟩, by omega, ?_⟩
    unfold Settled
    rw [Function.update_of_ne (by decide)]
    exact hunsettled
  -- if (lastBidder != address(0)) { _safeTransferETHWithFallback(lastBidder, _auction.amount) }
  have hrefund : ∃ f9 e9, f9.contract = auctionContract ∧ NoShadow storageNames f9.locals ∧
      Run a code T I e9 ∧ At (Bidding I.weiValue.toNat) a e9 ∧
      ExecBlock fork auctionConfig f9 e9
        ([ .assign .storage (aField "amount") (.env .callvalue),
          .assign .storage (aField "bidder") sender,
          .letDecl "extended" (some boolTy)
            (.binary .lt (.binary .sub (auctionMemField "endTime") now)
              (.storage timeBufferRef)),
          .ite (.var "extended")
            [ .assign .storage (aField "endTime")
                (u256 (.binary .add now (.storage timeBufferRef))) ] [],
          guardExit ]) r := by
    rcases execBlock_ite_cons_state (.cons .internalCall .nil) .nil h8 hr with
      ⟨-, f9, e9, hthen, h9⟩ | ⟨-, f9, e9, helse, h9⟩
    · obtain ⟨argVals, callee, locals, cs, ce, value, hargs, hlook, hbind, hbody, hnil⟩ :=
        execBlock_internalCall_cons_state hthen
          (rfl : resultState? (ExecResult.ok f9 e9) = some e9)
      have hlook' : lookupCallable? auctionContract "_safeTransferETHWithFallback" =
          some callee := hlook
      rw [lookup_safeTransfer] at hlook'
      cases hlook'
      have hamount := refund_amount_local
        ((store_get_ne _ _ (by decide)).trans hsnap) hargs hbind
      obtain ⟨r', hb', hr'⟩ := execFuncBody_block hbody
      obtain ⟨hrun9, hat9⟩ := safeTransfer_bidding hcons hT howner hH hrely hrun1 hat1 hamount
        hb' (hr'.trans (resultState?_returned _ _ _))
      cases execBlock_nil_state hnil
      exact ⟨_, _, rfl, hns2.insert (by simp [storageNames]) _, hrun9, hat9, h9⟩
    · cases execBlock_nil_state helse
      exact ⟨_, _, rfl, hns2, hrun1,
        ⟨hat1.1, by have := hat1.2.1; omega, hat1.2.2⟩, h9⟩
  obtain ⟨f9, e9, hc9, hns9, hrun9, hat9, h9⟩ := hrefund
  have hauc9 := hns9 "auction" (by simp [storageNames])
  -- auction.amount = msg.value
  obtain ⟨va, sa, ma, hva, haa, h10⟩ := execBlock_assign_cons_state h9 hr
  have hva' : va = .int (Int.ofNat e9.executionEnv.weiValue.toNat) := by
    simp only [evalExpr?, envValue, pure] at hva
    cases hva
    rfl
  subst hva'
  obtain ⟨hsa, hma⟩ := write_amount hc9 hauc9 e9.executionEnv.weiValue haa
  rw [hsa] at h10
  obtain ⟨hrunA, hsA, hbA⟩ := hrun9.step hcode0 howner hma
  -- auction.bidder = msg.sender
  obtain ⟨vw, sb, mb, hvw, hab, h11⟩ := execBlock_assign_cons_state h10 hr
  have hvw' : vw = .address ma.executionEnv.source := by
    simp only [sender, evalExpr?, envValue, pure] at hvw
    cases hvw
    rfl
  subst hvw'
  obtain ⟨hsb, hmb⟩ := write_bidder hc9 hauc9 hab
  rw [hsb] at h11
  obtain ⟨hrunB, hsB, hbB⟩ := hrunA.step hcode0 howner hmb
  -- what holds once the bid is recorded
  have hslotsB : slotsOf mb.accountMap a =
      Function.update (Function.update (slotsOf e9.accountMap a) ⟨208⟩ e9.executionEnv.weiValue)
        ⟨211⟩ (setAddressOffset0Word
          (Stele.EVM.storageLoad ma ma.executionEnv.codeOwner ⟨211⟩)
          (solcSourceWord ma.executionEnv)) := by
    rw [hsB, hsA]
  have hguardB : GuardInv ⟨2⟩ (slotsOf mb.accountMap a) := by
    rw [hslotsB]
    exact guardInv_congr (by repeat rw [Function.update_of_ne (by decide)])
      (by repeat rw [Function.update_of_ne (by decide)]) hat9.1
  have hunsettledB : ¬ Settled (slotsOf mb.accountMap a) := by
    unfold Settled
    rw [hslotsB, Function.update_self, settled_setAddress _ _ (solcSourceWord_canonical _),
      hrunA.load howner, hsA, Function.update_of_ne (by decide)]
    exact hat9.2.2
  have hamountB : amountOf (slotsOf mb.accountMap a) = I.weiValue.toNat := by
    unfold amountOf
    rw [hslotsB, Function.update_of_ne (by decide), Function.update_self, hrun9.env]
  have hbalB : I.weiValue.toNat ≤ balOf mb.accountMap a := by
    rw [hbB, hbA]
    exact hat9.2.1
  -- bool extended = …
  obtain ⟨ve, -, h12⟩ := execBlock_letDecl_cons_state h11 hr
  have hc12 : ({ f9 with locals := f9.locals.insert "extended" ve } : Frame).contract =
      auctionContract := hc9
  have hns12 : NoShadow storageNames
      ({ f9 with locals := f9.locals.insert "extended" ve } : Frame).locals :=
    hns9.insert (by simp [storageNames]) _
  -- if (extended) { auction.endTime = block.timestamp + timeBuffer }
  have hextend : ∃ f13 e13, f13.contract = auctionContract ∧ NoShadow storageNames f13.locals ∧
      Run a code T I e13 ∧ GuardInv ⟨2⟩ (slotsOf e13.accountMap a) ∧
      ¬ Settled (slotsOf e13.accountMap a) ∧
      amountOf (slotsOf e13.accountMap a) = I.weiValue.toNat ∧
      I.weiValue.toNat ≤ balOf e13.accountMap a ∧
      ExecBlock fork auctionConfig f13 e13 [guardExit] r := by
    rcases execBlock_ite_cons_state (.cons .assign .nil) .nil h12 hr with
      ⟨-, f13, e13, hthen, h13⟩ | ⟨-, f13, e13, helse, h13⟩
    · obtain ⟨vt, st, mt, -, hat', hnil⟩ := execBlock_assign_cons_state hthen
        (rfl : resultState? (ExecResult.ok f13 e13) = some e13)
      obtain ⟨hst, w, hmt⟩ := assign_field (ty := uint256St) (loc := auctionUint256Loc ⟨210⟩)
        hc12 (hns12 "auction" (by simp [storageNames])) (by decide) rfl (Or.inl ⟨_, rfl⟩) hat'
      rw [hst] at hnil
      obtain ⟨hrunT, hsT, hbT⟩ := hrunB.step hcode0 howner hmt
      cases execBlock_nil_state hnil
      refine ⟨_, _, hc12, hns12, hrunT, ?_, ?_, ?_, ?_, h13⟩
      · rw [hsT]
        exact guardInv_congr (Function.update_of_ne (by decide) _ _)
          (Function.update_of_ne (by decide) _ _) hguardB
      · unfold Settled
        rw [hsT, Function.update_of_ne (by decide)]
        exact hunsettledB
      · unfold amountOf
        rw [hsT, Function.update_of_ne (by decide)]
        exact hamountB
      · rw [hbT]
        exact hbalB
    · cases execBlock_nil_state helse
      exact ⟨_, _, hc12, hns12, hrunB, hguardB, hunsettledB, hamountB, hbalB, h13⟩
  obtain ⟨f13, e13, hc13, hns13, hrun13, hguard13, hunsettled13, hamount13, hbal13, h13⟩ :=
    hextend
  -- _status = 1
  obtain ⟨vx, sx, mx, hvx, hax, h14⟩ := execBlock_assign_cons_state h13 hr
  have hvx' : vx = .int (Int.ofNat (⟨1⟩ : UInt256).toNat) := by
    simp only [notEntered, evalExpr?, pure] at hvx
    cases hvx
    rfl
  subst hvx'
  obtain ⟨hsx, hmx⟩ := assign_status_value hc13 hns13 ⟨1⟩ hax
  rw [hsx] at h14
  obtain ⟨hrunX, hsX, hbX⟩ := hrun13.step hcode0 howner hmx
  cases execBlock_nil_state h14
  simp only [resultState?_ok, Option.some.injEq] at hr
  subst hr
  refine ⟨hrunX, ?_⟩
  unfold At
  rw [hsX, hbX]
  refine ⟨hguard13.set ⟨1⟩, fun _ => ?_, fun hs => ?_⟩
  · unfold amountOf
    rw [Function.update_of_ne (by decide)]
    have := hamount13
    unfold amountOf at this
    rw [this]
    exact hbal13
  · exfalso
    apply hunsettled13
    unfold Settled at hs ⊢
    rw [Function.update_of_ne (by decide)] at hs
    exact hs

end CreateBid

/-! ## The other functions -/

section Others

variable {a : AccountAddress} {code : ByteArray} {H : BlockHeader} {T : ℕ} {I : ExecutionEnv}

/-- A function that is not payable runs only when no value is sent. -/
theorem nonpayable_value {stele : Frame} {evm evm' : EVM.State} {rest : List Stmt}
    {r : ExecResult} (h : ExecBlock fork auctionConfig stele evm (nonpayable :: rest) r)
    (hr : resultState? r = some evm') :
    evm.executionEnv.weiValue = ⟨0⟩ ∧ ExecBlock fork auctionConfig stele evm rest r := by
  obtain ⟨hg, h'⟩ := execBlock_require_cons_state h hr
  refine ⟨?_, h'⟩
  by_contra hne
  rw [evalCallvalueEq_false hne] at hg
  cases hg

/-- A guarded function reverts while the guard is taken. -/
theorem guard_reverts {stele : Frame} {evm : EVM.State} {rest : List Stmt} {r : ExecResult}
    (hc : stele.contract = auctionContract) (hns : NoShadow storageNames stele.locals)
    (hguard : slotsOf evm.accountMap evm.executionEnv.codeOwner ⟨101⟩ = ⟨2⟩)
    (h : ExecBlock fork auctionConfig stele evm (guardEnter ++ rest) r) :
    resultState? r = none := by
  rcases execBlock_require_cons h with rfl | ⟨hg, -⟩
  · rfl
  rw [eval_statusGuard hc hns, hguard] at hg
  simp at hg

/-- The storage variables set by the owner's functions. -/
def AdminRef (ref : StorageRef) : Prop :=
  ref = pausedRef ∨ ref = ownerRef ∨ ref = timeBufferRef ∨ ref = reservePriceRef ∨
    ref = minBidIncRef

theorem assign_adminRef {stele stele' : Frame} {evm evm' : EVM.State} {value : Value}
    {ref : StorageRef} (hc : stele.contract = auctionContract)
    (hns : NoShadow storageNames stele.locals) (href : AdminRef ref)
    (h : assignStorageRef? auctionConfig stele evm .storage ref value = .ok (stele', evm')) :
    ∃ k w : UInt256, AdminSlot k ∧
      evm' = Stele.EVM.storageStore evm evm.executionEnv.codeOwner k w := by
  rcases href with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨-, w, rfl⟩ := assign_scalar (ty := boolSt) (loc := auctionBoolLoc ⟨51⟩) hc
      (hns "_paused" (by simp [storageNames])) (by decide) rfl (Or.inl ⟨_, rfl⟩) h
    exact ⟨⟨51⟩, w, by simp [AdminSlot], rfl⟩
  · obtain ⟨-, w, rfl⟩ := assign_scalar (ty := addrSt) (loc := auctionAddrLoc ⟨151⟩) hc
      (hns "_owner" (by simp [storageNames])) (by decide) rfl (Or.inl ⟨_, rfl⟩) h
    exact ⟨⟨151⟩, w, by simp [AdminSlot], rfl⟩
  · obtain ⟨-, w, rfl⟩ := assign_scalar (ty := uint256St) (loc := auctionUint256Loc ⟨203⟩) hc
      (hns "timeBuffer" (by simp [storageNames])) (by decide) rfl (Or.inl ⟨_, rfl⟩) h
    exact ⟨⟨203⟩, w, by simp [AdminSlot], rfl⟩
  · obtain ⟨-, w, rfl⟩ := assign_scalar (ty := uint256St) (loc := auctionUint256Loc ⟨204⟩) hc
      (hns "reservePrice" (by simp [storageNames])) (by decide) rfl (Or.inl ⟨_, rfl⟩) h
    exact ⟨⟨204⟩, w, by simp [AdminSlot], rfl⟩
  · obtain ⟨-, w, rfl⟩ := assign_scalar (ty := uint8St) (loc := auctionUint8LocAt ⟨205⟩ 0) hc
      (hns "minBidIncrementPercentage" (by simp [storageNames])) (by decide) rfl
      (Or.inl ⟨_, rfl⟩) h
    exact ⟨⟨205⟩, w, by simp [AdminSlot], rfl⟩

/-- A write to an admin slot keeps a phase. -/
theorem PhaseOK.admin {P : Slots → ℕ → Prop} (hP : PhaseOK P) {f : Slots} {b : ℕ} {k : UInt256}
    (w : UInt256) (hk : AdminSlot k) (h : P f b) : P (Function.update f k w) b := by
  refine hP.congr f _ b (Function.update_of_ne ?_ _ _) (Function.update_of_ne ?_ _ _)
    (fun k' hk' => Function.update_of_ne ?_ _ _) h
  · rcases hk with rfl | rfl | rfl | rfl | rfl <;> decide
  · rcases hk with rfl | rfl | rfl | rfl | rfl <;> decide
  · rcases hk with rfl | rfl | rfl | rfl | rfl <;>
      rcases hk' with rfl | rfl | rfl | rfl | rfl <;> decide

/-- **The owner's setters**: some checks, then one write to an admin slot. -/
theorem admin_block (hcode0 : code.size ≠ 0) (howner : I.codeOwner = a)
    {P : Slots → ℕ → Prop} (hP : PhaseOK P) {pre : List Stmt} {ref : StorageRef} {e : Expr}
    (hq : QuietBlock [] pre) (hs : StraightBlock pre) (href : AdminRef ref)
    {stele : Frame} {evm evm' : EVM.State} {r : ExecResult}
    (hc : stele.contract = auctionContract) (hns : NoShadow storageNames stele.locals)
    (hrun : Run a code T I evm) (hat : At P a evm)
    (h : ExecBlock fork auctionConfig stele evm (pre ++ [.assign .storage ref e]) r)
    (hr : resultState? r = some evm') :
    Run a code T I evm' ∧ At P a evm' := by
  obtain ⟨f₁, hf₁, h1⟩ := quiet_prefix hq hs h hr
  obtain ⟨v, s', m', -, hassign, hnil⟩ := execBlock_assign_cons_state h1 hr
  obtain ⟨k, w, hk, hm⟩ := assign_adminRef (hf₁.1.trans hc)
    (hf₁.noShadow (fun _ _ => by simp) hns) href hassign
  subst hm
  cases execBlock_nil_state hnil
  simp only [resultState?_ok, Option.some.injEq] at hr
  subst hr
  exact hrun.store hcode0 howner k w (hP.admin w hk hat)

/-- A call to `_settleAuction`. -/
theorem settle_call (hcons : EthConserved) (hT : T < UInt256.size) (hcode0 : code.size ≠ 0)
    (howner : I.codeOwner = a) (hH : I.header = H)
    (hrely : CallsKeep a code H T (EscrowQ (nowOf H)) (I.depth.val + 1))
    {evm evm' : EVM.State} {L : Store} {args : List Expr} {retVar : Ident} {rest : List Stmt}
    {r : ExecResult} (hret : retVar ∉ storageNames)
    (hrun : Run a code T I evm) (hguard : GuardInv ⟨2⟩ (slotsOf evm.accountMap a))
    (hns : NoShadow storageNames L)
    (h : ExecBlock fork auctionConfig { contract := auctionContract, locals := L } evm
      (.internalCall "_settleAuction" args retVar :: rest) r)
    (hr : resultState? r = some evm') :
    ∃ L' e, NoShadow storageNames L' ∧ Run a code T I e ∧ At (Settling (nowOf H)) a e ∧
      ExecBlock fork auctionConfig { contract := auctionContract, locals := L' } e rest r := by
  obtain ⟨argVals, callee, locals, cs, ce, value, -, hlook, hbind, hbody, hrest⟩ :=
    execBlock_internalCall_cons_state h hr
  have hlook' : lookupCallable? auctionContract "_settleAuction" = some callee := hlook
  rw [lookup_settle] at hlook'
  cases hlook'
  have hnsc : NoShadow storageNames locals := noShadow_of_bindParams hbind (by
    simp [FunctionDecl.toCallable, settleAuctionFn, storageNames])
  obtain ⟨r', hb', hr'⟩ := execFuncBody_block hbody
  obtain ⟨hrun', hat'⟩ := settle_body hcons hT hcode0 howner hH hrely hrun hguard hnsc hb'
    (hr'.trans (resultState?_returned _ _ _))
  exact ⟨_, _, hns.insert hret _, hrun', hat', hrest⟩

/-- A call to `_createAuction`. -/
theorem create_call (hcons : EthConserved) (hT : T < UInt256.size) (hcode0 : code.size ≠ 0)
    (howner : I.codeOwner = a) (hH : I.header = H)
    (hrely : CallsKeep a code H T (EscrowQ (nowOf H)) (I.depth.val + 1)) (ph : Phase)
    {evm evm' : EVM.State} {L : Store} {args : List Expr} {retVar : Ident} {rest : List Stmt}
    {r : ExecResult} (hret : retVar ∉ storageNames)
    (hrun : Run a code T I evm) (hat : At (phaseProp (nowOf H) ph) a evm)
    (hns : NoShadow storageNames L)
    (h : ExecBlock fork auctionConfig { contract := auctionContract, locals := L } evm
      (.internalCall "_createAuction" args retVar :: rest) r)
    (hr : resultState? r = some evm') :
    ∃ L' e, NoShadow storageNames L' ∧ Run a code T I e ∧ At (phaseProp (nowOf H) ph) a e ∧
      ExecBlock fork auctionConfig { contract := auctionContract, locals := L' } e rest r := by
  obtain ⟨argVals, callee, locals, cs, ce, value, -, hlook, hbind, hbody, hrest⟩ :=
    execBlock_internalCall_cons_state h hr
  have hlook' : lookupCallable? auctionContract "_createAuction" = some callee := hlook
  rw [lookup_create] at hlook'
  cases hlook'
  have hnsc : NoShadow storageNames locals := noShadow_of_bindParams hbind (by
    simp [FunctionDecl.toCallable, createAuctionFn, storageNames])
  obtain ⟨r', hb', hr'⟩ := execFuncBody_block hbody
  obtain ⟨hrun', hat'⟩ := create_body hcons hT hcode0 howner hH hrely ph hrun hat hnsc hb'
    (hr'.trans (resultState?_returned _ _ _))
  exact ⟨_, _, hns.insert hret _, hrun', hat', hrest⟩

/-- Releasing the guard after settling: `Rest` holds again. -/
theorem exit_settling (hcode0 : code.size ≠ 0) (howner : I.codeOwner = a)
    {evm evm' : EVM.State} {L : Store} {r : ExecResult}
    (hrun : Run a code T I evm) (hat : At (Settling (nowOf H)) a evm)
    (hns : NoShadow storageNames L)
    (h : ExecBlock fork auctionConfig { contract := auctionContract, locals := L } evm
      [guardExit] r)
    (hr : resultState? r = some evm') :
    Run a code T I evm' ∧ At (Rest (nowOf H)) a evm' := by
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
  refine hrun.store hcode0 howner ⟨101⟩ ⟨1⟩ ⟨hat.1.set ⟨1⟩, fun hns' => ?_, fun hs => ?_⟩
  · unfold amountOf
    rw [Function.update_of_ne (by decide)]
    rcases hat.2.1 with hs | hz
    · exfalso
      apply hns'
      unfold Settled at hs ⊢
      rw [Function.update_of_ne (by decide)]
      exact hs
    · have hz' : (slotsOf evm.accountMap a ⟨208⟩).toNat = 0 := hz
      rw [hz']
      exact Nat.zero_le _
  · unfold endTimeOf
    rw [Function.update_of_ne (by decide)]
    apply hat.2.2
    unfold Settled at hs ⊢
    rw [Function.update_of_ne (by decide)] at hs
    exact hs

/-- Taking the guard: `require(_status != 2); _status = 2`, with the guard free. -/
theorem enter_guard (hcode0 : code.size ≠ 0) (howner : I.codeOwner = a)
    {evm evm' : EVM.State} {L : Store} {rest : List Stmt} {r : ExecResult}
    (hrun : Run a code T I evm) (hguard : GuardInv ⟨1⟩ (slotsOf evm.accountMap a))
    (hns : NoShadow storageNames L)
    (h : ExecBlock fork auctionConfig { contract := auctionContract, locals := L } evm
      (guardEnter ++ rest) r)
    (hr : resultState? r = some evm') :
    ∃ e, Run a code T I e ∧ GuardInv ⟨2⟩ (slotsOf e.accountMap a) ∧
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
  obtain ⟨hrun1, hs1, -⟩ := hrun.step hcode0 howner hm1
  exact ⟨m1, hrun1, by rw [hs1]; exact hguard.set ⟨2⟩, h2⟩

/-- Every phase says that the contract is initialized. -/
theorem phaseProp_initialized {t : ℕ} {ph : Phase} {f : Slots} {b : ℕ}
    (h : phaseProp t ph f b) : Initialized f := by
  cases ph with
  | rest => exact h.1.1
  | bidding β => exact h.1.1
  | settling => exact h.1.1

/-- In the phases other than `rest` the guard is taken. -/
theorem phaseProp_taken {t : ℕ} {ph : Phase} {f : Slots} {b : ℕ} (h : phaseProp t ph f b)
    (hph : ph ≠ .rest) : f ⟨101⟩ = ⟨2⟩ := by
  cases ph with
  | rest => exact absurd rfl hph
  | bidding β => exact h.1.2
  | settling => exact h.1.2

/-- **Every function keeps every phase.**  The run starts after the value of the call has been
credited: the balance is `b₀` plus the value, and the phase holds of `b₀`. -/
theorem transition_keeps (hcons : EthConserved) (hT : T < UInt256.size)
    (hcode0 : code.size ≠ 0) (howner : I.codeOwner = a) (hH : I.header = H)
    (hrely : CallsKeep a code H T (EscrowQ (nowOf H)) (I.depth.val + 1))
    {t : TransitionDecl} (ht : t ∈ auctionContract.transitions) (ph : Phase)
    {evm evm' : EVM.State} {L : Store} {b₀ : ℕ} {r : ExecResult}
    (hrun : Run a code T I evm) (hbal : balOf evm.accountMap a = b₀ + I.weiValue.toNat)
    (hQ : phaseProp (nowOf H) ph (slotsOf evm.accountMap a) b₀)
    (hns : NoShadow storageNames L)
    (h : ExecBlock fork auctionConfig { contract := auctionContract, locals := L } evm t.body r)
    (hr : resultState? r = some evm') :
    Run a code T I evm' ∧ At (phaseProp (nowOf H) ph) a evm' := by
  have hok := phaseOK (nowOf H) ph
  have hco : evm.executionEnv.codeOwner = a := hrun.codeOwner howner
  -- when no value is sent, the phase holds of the balance
  have hat₀ : evm.executionEnv.weiValue = ⟨0⟩ → At (phaseProp (nowOf H) ph) a evm := by
    intro h0
    unfold At
    rw [hrun.env] at h0
    rw [hbal, h0]
    exact hQ
  -- a guarded function reverts in the phases with the guard taken
  have hrevert : ph ≠ .rest → ∀ {stele : Frame} {e : EVM.State} {rest : List Stmt},
      stele.contract = auctionContract → NoShadow storageNames stele.locals → e = evm →
      ExecBlock fork auctionConfig stele e (guardEnter ++ rest) r → False := by
    intro hph stele e rest hc hns' he hb
    subst he
    have hnone := guard_reverts hc hns' (by rw [hco]; exact phaseProp_taken hQ hph) hb
    rw [hr] at hnone
    cases hnone
  -- the owner's setters
  have hadmin : ∀ {pre : List Stmt} {ref : StorageRef} {e : Expr}, QuietBlock [] pre →
      StraightBlock pre → AdminRef ref →
      ExecBlock fork auctionConfig { contract := auctionContract, locals := L } evm
        (nonpayable :: (pre ++ [.assign .storage ref e])) r →
      Run a code T I evm' ∧ At (phaseProp (nowOf H) ph) a evm' := by
    intro pre ref e hq hs href hb
    obtain ⟨h0, hb1⟩ := nonpayable_value hb hr
    exact admin_block hcode0 howner hok hq hs href rfl hns hrun (hat₀ h0) hb1 hr
  -- the getters
  have hgetter : ∀ {es : List Expr},
      ExecBlock fork auctionConfig { contract := auctionContract, locals := L } evm
        [nonpayable, .return es] r →
      Run a code T I evm' ∧ At (phaseProp (nowOf H) ph) a evm' := by
    intro es hb
    obtain ⟨h0, hb1⟩ := nonpayable_value hb hr
    have heq := ExecBlock.quiet_state (N := []) hb1 (.cons .return .nil) hr
    subst heq
    exact ⟨hrun, hat₀ h0⟩
  simp only [auctionContract, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- initialize
    have hnone := initialize_block rfl hns (by rw [hco]; exact phaseProp_initialized hQ) h
    rw [hr] at hnone
    cases hnone
  · -- createBid
    cases ph with
    | rest => exact createBid_rest hcons hT hcode0 howner hH hrely hrun hbal hQ hns h hr
    | bidding β =>
      rw [createBid_body] at h
      exact (hrevert (by simp) rfl hns rfl h).elim
    | settling =>
      rw [createBid_body] at h
      exact (hrevert (by simp) rfl hns rfl h).elim
  · -- settleCurrentAndCreateNewAuction
    rw [settleAndCreate_body] at h
    obtain ⟨h0, hb1⟩ := nonpayable_value h hr
    cases ph with
    | rest =>
      obtain ⟨e1, hrun1, hguard1, hb2⟩ := enter_guard hcode0 howner hrun (hat₀ h0).1 hns hb1 hr
      obtain ⟨-, hb3⟩ := execBlock_require_cons_state hb2 hr
      obtain ⟨L2, e2, hns2, hrun2, hat2, hb4⟩ := settle_call hcons hT hcode0 howner hH hrely
        (by simp [storageNames]) hrun1 hguard1 hns hb3 hr
      obtain ⟨L3, e3, hns3, hrun3, hat3, hb5⟩ := create_call hcons hT hcode0 howner hH hrely
        .settling (by simp [storageNames]) hrun2 hat2 hns2 hb4 hr
      exact exit_settling hcode0 howner hrun3 hat3 hns3 hb5 hr
    | bidding β => exact (hrevert (by simp) rfl hns rfl hb1).elim
    | settling => exact (hrevert (by simp) rfl hns rfl hb1).elim
  · -- settleAuction
    rw [settleAuction_body] at h
    obtain ⟨h0, hb1⟩ := nonpayable_value h hr
    obtain ⟨-, hb1'⟩ := execBlock_require_cons_state hb1 hr
    cases ph with
    | rest =>
      obtain ⟨e1, hrun1, hguard1, hb2⟩ := enter_guard hcode0 howner hrun (hat₀ h0).1 hns hb1' hr
      obtain ⟨L2, e2, hns2, hrun2, hat2, hb4⟩ := settle_call hcons hT hcode0 howner hH hrely
        (by simp [storageNames]) hrun1 hguard1 hns hb2 hr
      exact exit_settling hcode0 howner hrun2 hat2 hns2 hb4 hr
    | bidding β => exact (hrevert (by simp) rfl hns rfl hb1').elim
    | settling => exact (hrevert (by simp) rfl hns rfl hb1').elim
  · -- pause
    exact hadmin (.cons .require (.cons .require .nil)) (.cons .require (.cons .require .nil))
      (Or.inl rfl) h
  · -- unpause
    obtain ⟨h0, hb1⟩ := nonpayable_value h hr
    obtain ⟨-, hb2⟩ := execBlock_require_cons_state hb1 hr
    obtain ⟨-, hb3⟩ := execBlock_require_cons_state hb2 hr
    obtain ⟨v, s', m', -, hassign, hb4⟩ := execBlock_assign_cons_state hb3 hr
    have hs' := assignStorage_frame hassign
    rw [hs'] at hb4
    obtain ⟨k, w, hk, hm⟩ := assign_adminRef rfl hns (Or.inl rfl) hassign
    obtain ⟨hrunP, hatP⟩ := hrun.store hcode0 howner k w (hok.admin w hk (hat₀ h0))
    rw [← hm] at hrunP hatP
    rcases execBlock_ite_cons_state (.cons .internalCall .nil) .nil hb4 hr with
      ⟨-, f5, e5, hthen, hnil⟩ | ⟨-, f5, e5, helse, hnil⟩
    · obtain ⟨L6, e6, -, hrun6, hat6, hnil'⟩ := create_call hcons hT hcode0 howner hH hrely ph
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

end Others

/-! ## The whole ABI -/

/-- **Every run of the specification keeps every phase**, provided the message calls it makes
do.  In particular a run that starts at rest, with the highest bid covered by the balance, ends
at rest with the highest bid covered. -/
theorem auction_spec_keeps_escrow (hcons : EthConserved) {T : ℕ} (hT : T < UInt256.size)
    (a : AccountAddress) {code : ByteArray} (hcode0 : code.size ≠ 0) (H : BlockHeader) :
    SpecKeeps auctionConfig auctionContract ∅ a code H T (EscrowQ (nowOf H)) := by
  intro ph fork σ σ₀ g A I b₀ frame final ret rc howner hH htot hcode hbal hQ hrely hexec
  suffices hgoal : Run a code T I final ∧ At (phaseProp (nowOf H) ph) a final from
    ⟨hgoal.1.code, hgoal.2⟩
  cases hexec with
  | intro hsel hsig hdec hst hbody =>
    subst hsig hst
    rw [selectorDispatchMsg_eq_dispatchList] at hsel
    have hmem := dispatchList_some_mem hsel
    have hns := noShadow_callargs hmem hdec
    obtain ⟨r, hb, hr⟩ := execFuncBody_block hbody
    exact transition_keeps hcons hT hcode0 howner hH hrely hmem ph (h := hb)
      (hr := hr.trans (resultState?_returned _ _ _)) (hrun := by exact ⟨rfl, htot, hcode⟩)
      (hbal := by exact hbal) (hQ := by exact hQ) (hns := hns)
  | fallback _ _ hfb _ _ _ _ =>
    rw [show auctionContract.fallback = none from rfl] at hfb
    cases hfb
  | receive hrecv _ _ _ _ =>
    have hnone : receiveDispatchMsg auctionContract I.calldata = none := by
      unfold receiveDispatchMsg; split <;> rfl
    rw [hnone] at hrecv
    cases hrecv

end Auction
