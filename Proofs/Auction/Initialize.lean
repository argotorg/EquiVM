import Proofs.Auction.Escrow

/-!
# Nouns auction house — what `initialize` does

`Proofs.Auction.Spec` shows that `initialize` reverts once the contract is initialized.  This
file is about the other case: the contract is not initialized (`Uninit`, both initializer flags
are zero).  A run of `initialize` that does not revert then

* leaves the contract initialized (`_initialized` set, `_initializing` clear);
* leaves `_status = 1`;
* writes only the slots of `InitSlot`: the flags, `_paused`, `_status`, `_owner`, `nouns`, `weth`,
  `timeBuffer`, `reservePrice`, `minBidIncrementPercentage` and `duration`;
* changes no balance.

`initialize` makes no external call, so the statement needs no assumption about other code.
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach CallDepth

namespace Auction

variable {fork : Ethereum.Fork}

/-! ## The slots -/

/-- The contract is not initialized: `_initialized` and `_initializing` (bytes 0 and 1 of slot 0)
are both zero. -/
def Uninit (f : Slots) : Prop :=
  UInt256.land (f ⟨0⟩) ⟨255⟩ = ⟨0⟩ ∧ UInt256.land (UInt256.div (f ⟨0⟩) ⟨256⟩) ⟨255⟩ = ⟨0⟩

/-- A contract is not both initialized and not initialized. -/
theorem Uninit.not_initialized {f : Slots} (h : Uninit f) : ¬ Initialized f :=
  fun hi => hi.1 h.1

/-- The storage variables `initialize` sets, other than the flags and `_status`. -/
def ParamRef (ref : StorageRef) : Prop :=
  AdminRef ref ∨ ref = nounsRef ∨ ref = wethRef ∨ ref = durationRef

/-- Their slots. -/
def ParamSlot (k : UInt256) : Prop :=
  AdminSlot k ∨ k = ⟨201⟩ ∨ k = ⟨202⟩ ∨ k = ⟨206⟩

/-- The slots `initialize` writes. -/
def InitSlot (k : UInt256) : Prop :=
  k = ⟨0⟩ ∨ k = ⟨101⟩ ∨ ParamSlot k

theorem ParamSlot.ne_zero {k : UInt256} (h : ParamSlot k) : k ≠ ⟨0⟩ := by
  rcases h with (rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl <;> decide

theorem ParamSlot.ne_status {k : UInt256} (h : ParamSlot k) : k ≠ ⟨101⟩ := by
  rcases h with (rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl <;> decide

/-- The low byte of a word. -/
theorem land255_toNat (x : UInt256) : (UInt256.land x ⟨255⟩).toNat = x.toNat % 256 := by
  have h255 : (⟨255⟩ : UInt256).toNat = 2 ^ 8 - 1 := by decide
  rw [uland_toNat, h255]
  exact nat_land_mask_eq_mod _ 8

/-- The flags `initialize` leaves: `_initialized` was set and `_initializing` was cleared
afterwards. -/
theorem initialized_of_flags {f : Slots} {w : UInt256}
    (h : f ⟨0⟩ =
      setBoolOffset1Word (UInt256.lor (UInt256.land w (UInt256.lnot ⟨255⟩)) ⟨1⟩) false) :
    Initialized f := by
  have h256 : (⟨256⟩ : UInt256).toNat = 256 := by decide
  have hw := setBoolOffset1Word_toNat (UInt256.lor (UInt256.land w (UInt256.lnot ⟨255⟩)) ⟨1⟩)
    false
  rw [packedSetTrueWord_toNat] at hw
  simp only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at hw
  unfold Initialized
  rw [h]
  constructor
  · intro hz
    have hn := congrArg UInt256.toNat hz
    rw [land255_toNat, hw] at hn
    have h0 : (⟨0⟩ : UInt256).toNat = 0 := rfl
    rw [h0] at hn
    omega
  · apply u256_inj
    rw [land255_toNat, udiv_toNat, h256, hw]
    have h0 : (⟨0⟩ : UInt256).toNat = 0 := rfl
    rw [h0]
    omega

/-! ## Assignments -/

section Assign

variable {stele stele' : Frame} {evm evm' : EVM.State}

/-- `_initializing = b`. -/
theorem assign_initializing (hc : stele.contract = auctionContract)
    (hns : NoShadow storageNames stele.locals) (b : Bool)
    (h : assignStorageRef? auctionConfig stele evm .storage initializingRef (.bool b) =
      .ok (stele', evm')) :
    stele' = stele ∧
      evm' = Stele.EVM.storageStore evm evm.executionEnv.codeOwner ⟨0⟩
        (setBoolOffset1Word (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩) b) := by
  have hval := assignStorageRef_storage_scalar_value (cfg := auctionConfig)
    (layout := auctionStorageLayout) (stele := stele) (evm := evm) (slot := initializingRef)
    (er := ({ base := "_initializing" } : EvaledStorageRef)) (ty := boolSt)
    (loc := auctionBoolLocAt ⟨0⟩ 1) (hns "_initializing" (by simp [storageNames]))
    (by simp [initializingRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
    (by rw [hc]; decide) rfl rfl (Or.inl ⟨_, rfl⟩) (storageLocStore_bool_offset1 evm ⟨0⟩ b)
  rw [hval] at h
  simp only [EvalResult.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- `_initialized = true`. -/
theorem assign_initialized (hc : stele.contract = auctionContract)
    (hns : NoShadow storageNames stele.locals)
    (h : assignStorageRef? auctionConfig stele evm .storage initializedRef (.bool true) =
      .ok (stele', evm')) :
    stele' = stele ∧
      evm' = Stele.EVM.storageStore evm evm.executionEnv.codeOwner ⟨0⟩
        (UInt256.lor (UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨0⟩)
          (UInt256.lnot ⟨255⟩)) ⟨1⟩) := by
  have hval := assignStorageRef_storage_scalar_value (cfg := auctionConfig)
    (layout := auctionStorageLayout) (stele := stele) (evm := evm) (slot := initializedRef)
    (er := ({ base := "_initialized" } : EvaledStorageRef)) (ty := boolSt)
    (loc := auctionBoolLoc ⟨0⟩) (hns "_initialized" (by simp [storageNames]))
    (by simp [initializedRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
    (by rw [hc]; decide) rfl rfl (Or.inl ⟨_, rfl⟩) (storageLocStore_bool_true_offset0 evm ⟨0⟩)
  rw [hval] at h
  simp only [EvalResult.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- An assignment to one of the other variables `initialize` sets writes its slot. -/
theorem assign_paramRef {value : Value} {ref : StorageRef}
    (hc : stele.contract = auctionContract) (hns : NoShadow storageNames stele.locals)
    (href : ParamRef ref)
    (h : assignStorageRef? auctionConfig stele evm .storage ref value = .ok (stele', evm')) :
    ∃ k w : UInt256, ParamSlot k ∧
      evm' = Stele.EVM.storageStore evm evm.executionEnv.codeOwner k w := by
  rcases href with href | rfl | rfl | rfl
  · obtain ⟨k, w, hk, rfl⟩ := assign_adminRef hc hns href h
    exact ⟨k, w, Or.inl hk, rfl⟩
  · obtain ⟨-, w, rfl⟩ := assign_scalar (ty := addrSt) (loc := auctionAddrLoc ⟨201⟩) hc
      (hns "nouns" (by simp [storageNames])) (by decide) rfl (Or.inl ⟨_, rfl⟩) h
    exact ⟨⟨201⟩, w, Or.inr (Or.inl rfl), rfl⟩
  · obtain ⟨-, w, rfl⟩ := assign_scalar (ty := addrSt) (loc := auctionAddrLoc ⟨202⟩) hc
      (hns "weth" (by simp [storageNames])) (by decide) rfl (Or.inl ⟨_, rfl⟩) h
    exact ⟨⟨202⟩, w, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
  · obtain ⟨-, w, rfl⟩ := assign_scalar (ty := uint256St) (loc := auctionUint256Loc ⟨206⟩) hc
      (hns "duration" (by simp [storageNames])) (by decide) rfl (Or.inl ⟨_, rfl⟩) h
    exact ⟨⟨206⟩, w, Or.inr (Or.inr (Or.inr rfl)), rfl⟩

/-- While `_initializing` is clear, `!_initializing` is true. -/
theorem eval_notInitializing (hc : stele.contract = auctionContract)
    (hns : NoShadow storageNames stele.locals)
    (h : UInt256.land
      (UInt256.div (slotsOf evm.accountMap evm.executionEnv.codeOwner ⟨0⟩) ⟨256⟩) ⟨255⟩ = ⟨0⟩) :
    evalExpr? auctionConfig stele evm (.unary .not (.storage initializingRef)) =
      .ok (.bool true) := by
  have h1 : evalExpr? auctionConfig stele evm (.storage initializingRef) = .ok (.bool false) := by
    rw [initializingRef, eval_scalar (t := .bool) (loc := auctionBoolLocAt ⟨0⟩ 1) hc
      (hns "_initializing" (by simp [storageNames])) (by decide) rfl, loadBoolAt,
      storageLoad_eq_slotsOf, wordToElemBool]
    have hpow : UInt256.ofNat (256 ^ (1 : Fin 32).val) = (⟨256⟩ : UInt256) := by decide
    rw [hpow, h]
    rfl
  simp only [evalExpr?, h1, EvalResult.bind, bind, evalUnaryOp?, EvalResult.ofOption]
  rfl

end Assign

/-! ## The body of `initialize` -/

section Body

variable {a : AccountAddress} {code : ByteArray} {T : ℕ} {I : ExecutionEnv}

/-- The state in the middle of `initialize`, for a run that started in `evm₀`: no balance has
changed, the word of slot 0 is `w0`, and only slots that `initialize` writes differ. -/
structure MidState (a : AccountAddress) (code : ByteArray) (T : ℕ) (I : ExecutionEnv)
    (evm₀ evm : EVM.State) (w0 : UInt256) : Prop where
  run : Run a code T I evm
  bal : balOf evm.accountMap a = balOf evm₀.accountMap a
  flags : slotsOf evm.accountMap a ⟨0⟩ = w0
  same : ∀ k, ¬ InitSlot k → slotsOf evm.accountMap a k = slotsOf evm₀.accountMap a k

/-- One assignment to a variable `initialize` sets: slot 0 and `_status` are as before. -/
theorem step_param (hcode0 : code.size ≠ 0) (howner : I.codeOwner = a)
    {stele : Frame} {evm₀ evm evm' : EVM.State} {w0 : UInt256} {ref : StorageRef} {e : Expr}
    {rest : List Stmt} {r : ExecResult} (hc : stele.contract = auctionContract)
    (hns : NoShadow storageNames stele.locals) (href : ParamRef ref)
    (hmid : MidState a code T I evm₀ evm w0)
    (h : ExecBlock fork auctionConfig stele evm (.assign .storage ref e :: rest) r)
    (hr : resultState? r = some evm') :
    ∃ e₁, MidState a code T I evm₀ e₁ w0 ∧
      slotsOf e₁.accountMap a ⟨101⟩ = slotsOf evm.accountMap a ⟨101⟩ ∧
      ExecBlock fork auctionConfig stele e₁ rest r := by
  obtain ⟨v, s', m', -, hassign, h'⟩ := execBlock_assign_cons_state h hr
  have hs' := assignStorage_frame hassign
  rw [hs'] at h'
  obtain ⟨k, w, hk, hm⟩ := assign_paramRef hc hns href hassign
  obtain ⟨hrun', hslots, hbal⟩ := hmid.run.step hcode0 howner hm
  refine ⟨m', ⟨hrun', hbal.trans hmid.bal, ?_, fun k' hk' => ?_⟩, ?_, h'⟩
  · rw [hslots, Function.update_of_ne (Ne.symm hk.ne_zero)]
    exact hmid.flags
  · have hne : k' ≠ k := fun he => hk' (by rw [he]; exact Or.inr (Or.inr hk))
    rw [hslots, Function.update_of_ne hne]
    exact hmid.same k' hk'
  · rw [hslots, Function.update_of_ne (Ne.symm hk.ne_status)]

/-- **`initialize` on a contract that is not initialized.**  A run that does not revert leaves the
contract initialized, with `_status = 1`.  It changes no balance, and only the slots of
`InitSlot`. -/
theorem initialize_run (hcode0 : code.size ≠ 0) (howner : I.codeOwner = a)
    {evm evm' : EVM.State} {L : Store} {r : ExecResult}
    (hrun : Run a code T I evm) (huninit : Uninit (slotsOf evm.accountMap a))
    (hns : NoShadow storageNames L)
    (h : ExecBlock fork auctionConfig { contract := auctionContract, locals := L } evm
      initializeTransition.body r)
    (hr : resultState? r = some evm') :
    Run a code T I evm' ∧ balOf evm'.accountMap a = balOf evm.accountMap a ∧
      Initialized (slotsOf evm'.accountMap a) ∧ slotsOf evm'.accountMap a ⟨101⟩ = ⟨1⟩ ∧
      ∀ k, ¬ InitSlot k → slotsOf evm'.accountMap a k = slotsOf evm.accountMap a k := by
  have hco : evm.executionEnv.codeOwner = a := hrun.codeOwner howner
  -- the function is not payable; require(_initializing || !_initialized)
  obtain ⟨-, h⟩ := execBlock_require_cons_state h hr
  obtain ⟨-, h⟩ := execBlock_require_cons_state h hr
  -- bool isTopLevelCall = !_initializing
  obtain ⟨v, hv, h⟩ := execBlock_letDecl_cons_state h hr
  have hvtrue : v = .bool true := by
    rw [eval_notInitializing rfl hns (by rw [hco]; exact huninit.2)] at hv
    cases hv
    rfl
  subst hvtrue
  have hns₁ : NoShadow storageNames (L.insert "isTopLevelCall" (.bool true)) :=
    hns.insert (by simp [storageNames]) _
  -- if (isTopLevelCall) { _initializing = true; _initialized = true }
  rcases execBlock_ite_cons_state (.cons .assign (.cons .assign .nil)) .nil h hr with
    ⟨-, f₁, e₁, hthen, h⟩ | ⟨hcond, -⟩
  swap
  · exact absurd hcond (by simp [evalExpr?, EvalResult.ofOption])
  have hr₁ : resultState? (ExecResult.ok f₁ e₁) = some e₁ := rfl
  obtain ⟨v1, s1, m1, hv1, ha1, hthen⟩ := execBlock_assign_cons_state hthen hr₁
  have hv1' : v1 = .bool true := by
    simp only [evalExpr?, pure] at hv1
    cases hv1
    rfl
  subst hv1'
  obtain ⟨rfl, hm1⟩ := assign_initializing rfl hns₁ true ha1
  obtain ⟨hrun1, hs1, hb1⟩ := hrun.step hcode0 howner hm1
  obtain ⟨v2, s2, m2, hv2, ha2, hthen⟩ := execBlock_assign_cons_state hthen hr₁
  have hv2' : v2 = .bool true := by
    simp only [evalExpr?, pure] at hv2
    cases hv2
    rfl
  subst hv2'
  obtain ⟨rfl, hm2⟩ := assign_initialized rfl hns₁ ha2
  obtain ⟨hrun2, hs2, hb2⟩ := hrun1.step hcode0 howner hm2
  have hmid : MidState a code T I evm m2
      (UInt256.lor (UInt256.land (Stele.EVM.storageLoad m1 m1.executionEnv.codeOwner ⟨0⟩)
        (UInt256.lnot ⟨255⟩)) ⟨1⟩) := by
    refine ⟨hrun2, hb2.trans hb1, ?_, fun k hk => ?_⟩
    · rw [hs2, Function.update_self]
    · have hne : k ≠ ⟨0⟩ := fun he => hk (Or.inl he)
      rw [hs2, Function.update_of_ne hne, hs1, Function.update_of_ne hne]
  cases execBlock_nil_state hthen
  -- _paused = false
  obtain ⟨e3, hmid, -, h⟩ := step_param hcode0 howner rfl hns₁ (Or.inl (Or.inl rfl)) hmid h hr
  -- _status = 1
  obtain ⟨vx, sx, mx, hvx, hax, h⟩ := execBlock_assign_cons_state h hr
  have hvx' : vx = .int (Int.ofNat (⟨1⟩ : UInt256).toNat) := by
    simp only [notEntered, evalExpr?, pure] at hvx
    cases hvx
    rfl
  subst hvx'
  obtain ⟨rfl, hmx⟩ := assign_status_value rfl hns₁ ⟨1⟩ hax
  obtain ⟨hrunx, hsx, hbx⟩ := hmid.run.step hcode0 howner hmx
  have hst : slotsOf mx.accountMap a ⟨101⟩ = ⟨1⟩ := by rw [hsx, Function.update_self]
  replace hmid : MidState a code T I evm mx
      (UInt256.lor (UInt256.land (Stele.EVM.storageLoad m1 m1.executionEnv.codeOwner ⟨0⟩)
        (UInt256.lnot ⟨255⟩)) ⟨1⟩) := by
    refine ⟨hrunx, hbx.trans hmid.bal, ?_, fun k hk => ?_⟩
    · rw [hsx, Function.update_of_ne (by decide)]
      exact hmid.flags
    · have hne : k ≠ ⟨101⟩ := fun he => hk (Or.inr (Or.inl he))
      rw [hsx, Function.update_of_ne hne]
      exact hmid.same k hk
  -- _owner = msg.sender
  obtain ⟨e5, hmid, hst5, h⟩ := step_param hcode0 howner rfl hns₁
    (Or.inl (Or.inr (Or.inl rfl))) hmid h hr
  replace hst := hst5.trans hst
  -- require(!_paused); _paused = true
  obtain ⟨-, h⟩ := execBlock_require_cons_state h hr
  obtain ⟨e6, hmid, hst6, h⟩ := step_param hcode0 howner rfl hns₁ (Or.inl (Or.inl rfl)) hmid h hr
  replace hst := hst6.trans hst
  -- nouns = _nouns
  obtain ⟨e7, hmid, hst7, h⟩ := step_param hcode0 howner rfl hns₁ (Or.inr (Or.inl rfl)) hmid h hr
  replace hst := hst7.trans hst
  -- weth = _weth
  obtain ⟨e8, hmid, hst8, h⟩ := step_param hcode0 howner rfl hns₁
    (Or.inr (Or.inr (Or.inl rfl))) hmid h hr
  replace hst := hst8.trans hst
  -- timeBuffer = _timeBuffer
  obtain ⟨e9, hmid, hst9, h⟩ := step_param hcode0 howner rfl hns₁
    (Or.inl (Or.inr (Or.inr (Or.inl rfl)))) hmid h hr
  replace hst := hst9.trans hst
  -- reservePrice = _reservePrice
  obtain ⟨e10, hmid, hst10, h⟩ := step_param hcode0 howner rfl hns₁
    (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hmid h hr
  replace hst := hst10.trans hst
  -- minBidIncrementPercentage = _minBidIncrementPercentage
  obtain ⟨e11, hmid, hst11, h⟩ := step_param hcode0 howner rfl hns₁
    (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) hmid h hr
  replace hst := hst11.trans hst
  -- duration = _duration
  obtain ⟨e12, hmid, hst12, h⟩ := step_param hcode0 howner rfl hns₁
    (Or.inr (Or.inr (Or.inr rfl))) hmid h hr
  replace hst := hst12.trans hst
  -- if (isTopLevelCall) { _initializing = false }
  rcases execBlock_ite_cons_state (.cons .assign .nil) .nil h hr with
    ⟨-, f₂, e₂, hthen, h⟩ | ⟨hcond, -⟩
  swap
  · exact absurd hcond (by simp [evalExpr?, EvalResult.ofOption])
  have hr₂ : resultState? (ExecResult.ok f₂ e₂) = some e₂ := rfl
  obtain ⟨v3, s3, m3, hv3, ha3, hthen⟩ := execBlock_assign_cons_state hthen hr₂
  have hv3' : v3 = .bool false := by
    simp only [evalExpr?, pure] at hv3
    cases hv3
    rfl
  subst hv3'
  obtain ⟨rfl, hm3⟩ := assign_initializing rfl hns₁ false ha3
  obtain ⟨hrun3, hs3, hb3⟩ := hmid.run.step hcode0 howner hm3
  cases execBlock_nil_state hthen
  cases execBlock_nil_state h
  simp only [resultState?_ok, Option.some.injEq] at hr
  subst hr
  refine ⟨hrun3, hb3.trans hmid.bal, ?_, ?_, fun k hk => ?_⟩
  · refine initialized_of_flags
      (w := Stele.EVM.storageLoad m1 m1.executionEnv.codeOwner ⟨0⟩) ?_
    rw [hs3, Function.update_self, hmid.run.load howner, hmid.flags]
  · rw [hs3, Function.update_of_ne (by decide)]
    exact hst
  · have hne : k ≠ ⟨0⟩ := fun he => hk (Or.inl he)
    rw [hs3, Function.update_of_ne hne]
    exact hmid.same k hk

end Body

end Auction
