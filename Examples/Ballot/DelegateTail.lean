import Examples.Ballot.DelegateLoop

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000
set_option maxHeartbeats 1000000

namespace Ballot

/-! ## Parameterized `delegate(address)` post-loop tail helpers -/

/-- Sender packed-slot value after setting `sender.voted = true` and
`sender.delegate = w`, where `w` is the final word found by the delegation loop. -/
def delegateTailSenderPackedStoreWord (σ : AccountMap) (I : ExecutionEnv)
    (w : UInt256) : UInt256 :=
  UInt256.lor ⟨1⟩
    (UInt256.lor
      (UInt256.mul (UInt256.land w solcAddrMask) ⟨256⟩)
      (UInt256.land
        (UInt256.lnot
          (UInt256.sub (UInt256.shiftLeft (⟨1⟩ : UInt256) ⟨168⟩) ⟨1⟩))
        (delegateSenderPackedWord σ I)))

/-- Account map after the shared sender packed-slot write, parameterized by the
post-loop final delegate word. -/
def delegateTailAfterSenderMap (σ : AccountMap) (I : ExecutionEnv)
    (w : UInt256) : AccountMap :=
  sstoreAccountMap I.codeOwner σ (delegateSenderPackedSlot I)
    (delegateTailSenderPackedStoreWord σ I w)

def delegateTailUpdatedVoterWeight (σ : AccountMap) (I : ExecutionEnv)
    (w : UInt256) : UInt256 :=
  UInt256.add (delegateVoterWeightWord (delegateTailAfterSenderMap σ I w) I w)
    (delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I)

def delegateTailFalseSuccessMap (σ : AccountMap) (I : ExecutionEnv)
    (w : UInt256) : AccountMap :=
  sstoreAccountMap I.codeOwner (delegateTailAfterSenderMap σ I w) (delegateVoterSlot w)
    (delegateTailUpdatedVoterWeight σ I w)

def delegateTailProposalsLengthWord (σ : AccountMap) (I : ExecutionEnv)
    (w : UInt256) : UInt256 :=
  (delegateTailAfterSenderMap σ I w).get? I.codeOwner |>.option ⟨0⟩ (fun acc =>
    acc.storage.getD ⟨2⟩ ⟨0⟩)

def delegateTailProposalCountSlot (σ : AccountMap) (I : ExecutionEnv)
    (w : UInt256) : UInt256 :=
  (⟨1⟩ : UInt256) +
    (UInt256.mul ⟨2⟩ (delegateVoterVoteWord (delegateTailAfterSenderMap σ I w) I w) +
      proposalsDataBase)

def delegateTailProposalCountWord (σ : AccountMap) (I : ExecutionEnv)
    (w : UInt256) : UInt256 :=
  (delegateTailAfterSenderMap σ I w).get? I.codeOwner |>.option ⟨0⟩ (fun acc =>
    acc.storage.getD (delegateTailProposalCountSlot σ I w) ⟨0⟩)

def delegateTailUpdatedProposalCount (σ : AccountMap) (I : ExecutionEnv)
    (w : UInt256) : UInt256 :=
  UInt256.add (delegateTailProposalCountWord σ I w)
    (delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I)

def delegateTailTrueSuccessMap (σ : AccountMap) (I : ExecutionEnv)
    (w : UInt256) : AccountMap :=
  sstoreAccountMap I.codeOwner (delegateTailAfterSenderMap σ I w)
    (delegateTailProposalCountSlot σ I w) (delegateTailUpdatedProposalCount σ I w)

def delegateTailVoterWeightAt (s : SlotMap) (w : UInt256) : UInt256 :=
  s.load (delegateVoterSlot w)

def delegateTailSenderPackedStoreAt (s : SlotMap) (I : ExecutionEnv) (w : UInt256) : UInt256 :=
  UInt256.lor ⟨1⟩
    (UInt256.lor
      (UInt256.mul (UInt256.land w solcAddrMask) ⟨256⟩)
      (UInt256.land
        (UInt256.lnot
          (UInt256.sub (UInt256.shiftLeft (⟨1⟩ : UInt256) ⟨168⟩) ⟨1⟩))
        (delegateSenderPackedAt s I)))

/-- The storage map after `sender.voted = true; sender.delegate = w`. -/
def delegateTailAfterSenderSlots (s : SlotMap) (I : ExecutionEnv) (w : UInt256) : SlotMap :=
  s.store (delegateSenderPackedSlot I) (delegateTailSenderPackedStoreAt s I w)

def delegateTailVoterPackedAt (s : SlotMap) (w : UInt256) : UInt256 :=
  s.load (delegateVoterPackedSlot w)

def delegateTailVoterVotedByteAt (s : SlotMap) (w : UInt256) : UInt256 :=
  UInt256.land ⟨255⟩ (delegateTailVoterPackedAt s w)

def delegateTailVoterVoteAt (s : SlotMap) (w : UInt256) : UInt256 :=
  s.load (delegateVoterVoteSlot w)

def delegateTailUpdatedVoterWeightAt (s : SlotMap) (I : ExecutionEnv) (w : UInt256) : UInt256 :=
  UInt256.add (delegateTailVoterWeightAt (delegateTailAfterSenderSlots s I w) w)
    (delegateSenderWeightAt (delegateTailAfterSenderSlots s I w) I)

/-- The storage map after the final delegate's weight is increased. -/
def delegateTailFalseSuccessSlots (s : SlotMap) (I : ExecutionEnv) (w : UInt256) : SlotMap :=
  (delegateTailAfterSenderSlots s I w).store (delegateVoterSlot w)
    (delegateTailUpdatedVoterWeightAt s I w)

def delegateTailProposalsLengthAt (s : SlotMap) : UInt256 :=
  s.load ⟨2⟩

def delegateTailProposalCountSlotAt (s : SlotMap) (I : ExecutionEnv) (w : UInt256) : UInt256 :=
  (⟨1⟩ : UInt256) +
    (UInt256.mul ⟨2⟩ (delegateTailVoterVoteAt (delegateTailAfterSenderSlots s I w) w) +
      proposalsDataBase)

def delegateTailProposalCountAt (s : SlotMap) (I : ExecutionEnv) (w : UInt256) : UInt256 :=
  (delegateTailAfterSenderSlots s I w).load (delegateTailProposalCountSlotAt s I w)

def delegateTailProposalCountEvaledRef (s : SlotMap) (I : ExecutionEnv) (w : UInt256) :
    EvaledStorageRef :=
  { base := "proposals",
    steps := [.aindex (.int
      (Int.ofNat (delegateTailVoterVoteAt (delegateTailAfterSenderSlots s I w) w).toNat)),
      .field "voteCount"] }

def delegateTailUpdatedProposalCountAt (s : SlotMap) (I : ExecutionEnv) (w : UInt256) : UInt256 :=
  UInt256.add (delegateTailProposalCountAt s I w)
    (delegateSenderWeightAt (delegateTailAfterSenderSlots s I w) I)

/-- The storage map after the proposal's vote count is increased. -/
def delegateTailTrueSuccessSlots (s : SlotMap) (I : ExecutionEnv) (w : UInt256) : SlotMap :=
  (delegateTailAfterSenderSlots s I w).store (delegateTailProposalCountSlotAt s I w)
    (delegateTailUpdatedProposalCountAt s I w)

@[simp] theorem delegateTailSenderPackedStoreWord_to_initial (σ : AccountMap)
    (I : ExecutionEnv) :
    delegateTailSenderPackedStoreWord σ I (delegateToWord I) =
      delegateSenderPackedStoreWord σ I := by
  rfl

@[simp] theorem delegateTailAfterSenderMap_to_initial (σ : AccountMap) (I : ExecutionEnv) :
    delegateTailAfterSenderMap σ I (delegateToWord I) = delegateAfterSenderMap σ I := by
  rfl

@[simp] theorem delegateTailSenderPackedStoreAt_to_initial (s : SlotMap)
    (I : ExecutionEnv) :
    delegateTailSenderPackedStoreAt s I (delegateToWord I) =
      delegateSenderPackedStoreAt s I := by
  rfl

@[simp] theorem delegateTailAfterSenderSlots_to_initial (s : SlotMap)
    (I : ExecutionEnv) :
    delegateTailAfterSenderSlots s I (delegateToWord I) =
      delegateAfterSenderSlots s I := by
  rfl

section Stele

variable {evm₀ : EVM.State}

theorem evalStorageRef_delegate_tail_voter (evm : EVM.State) (I : ExecutionEnv)
    (w : UInt256) :
    evalStorageRef ballotConfig { contract := ballotContract, locals := delegateCurrentWithSenderStore I w }
      evm (voterRef (.var "to")) = .ok (delegateCurrentVoterRef w) := by
  simp only [evalStorageRef, evalStorageRefSteps.eq_def, evalStorageRefStep.eq_def, voterRef,
    evalExpr_delegate_current_to evm I w, delegateCurrentToValue, valueToKey?,
    EvalResult.ofOption, EvalResult.bind, bind, pure, List.nil_append]
  simp [delegateCurrentVoterRef]

theorem resolveStorageRef_delegate_tail_voter (evm : EVM.State) (I : ExecutionEnv)
    (w : UInt256) :
    resolveStorageRef? ballotConfig
        { contract := ballotContract, locals := delegateCurrentWithSenderStore I w }
        evm (voterRef (.var "to")) =
      .ok (delegateCurrentVoterRef w, voterStructTy) := by
  exact resolveStorageRef?_ok
    (hbase := by simp [delegateCurrentWithSenderStore, delegateCurrentStore, voterRef])
    (her := evalStorageRef_delegate_tail_voter evm I w)
    (hty := by
      simp [delegateCurrentVoterRef, storageTypeAt?, storageTypeStep?, ballotContract,
        ballotStorageDecls, voterStructTy])

theorem resolveStorageRef_delegate_tail_delegateField (evm : EVM.State) (I : ExecutionEnv)
    (w : UInt256) (field : Ident) (ty : StorageType)
    (hty : storageTypeStep? voterStructTy (.field field) = some ty) :
    resolveStorageRef? ballotConfig
        { contract := ballotContract, locals := delegateCurrentWithDelegateStore I w }
        evm (aliasF "delegate_" field) =
      .ok (delegateCurrentVoterFieldRef w field, ty) := by
  rw [resolveStorageRef?]
  have hget :
      (delegateCurrentWithDelegateStore I w).get? "delegate_" =
        some (.storageRef (delegateCurrentVoterRef w) voterStructTy) := by
    simp [delegateCurrentWithDelegateStore]
  change
    (match (delegateCurrentWithDelegateStore I w).get? "delegate_" with
    | some (.storageRef er ty') =>
        evalStorageRefFrom? ballotConfig
          { contract := ballotContract, locals := delegateCurrentWithDelegateStore I w } evm er ty'
          [StorageRefStep.field field]
    | _ =>
        match
          evalStorageRef ballotConfig
            { contract := ballotContract, locals := delegateCurrentWithDelegateStore I w } evm
            (aliasF "delegate_" field) with
        | .ok er => do
            let ty' <- EvalResult.ofOption EvalError.storageError
              (storageTypeAt? ballotContract.storage er)
            pure (er, ty')
        | .revert => .revert
        | .error e => .error e) = .ok (delegateCurrentVoterFieldRef w field, ty)
  rw [hget]
  simp [evalStorageRefFrom?, evalStorageRefStep, delegateCurrentVoterRef,
    delegateCurrentVoterFieldRef, EvalResult.bind, EvalResult.ofOption, bind, pure, hty]

theorem resolveStorageRef_delegate_tail_senderField_afterDelegate (evm : EVM.State)
    (I : ExecutionEnv) (w : UInt256) (field : Ident) (ty : StorageType)
    (hty : storageTypeStep? voterStructTy (.field field) = some ty) :
    resolveStorageRef? ballotConfig
        { contract := ballotContract, locals := delegateCurrentWithDelegateStore I w }
        evm (aliasF "sender" field) = .ok (delegateSenderFieldRef I field, ty) := by
  rw [resolveStorageRef?]
  have hget :
      (delegateCurrentWithDelegateStore I w).get? "sender" =
        some (.storageRef (delegateSenderRef I) voterStructTy) := by
    unfold delegateCurrentWithDelegateStore delegateCurrentWithSenderStore
    rw [store_get_ne ((delegateCurrentStore w).insert "sender"
      (.storageRef (delegateSenderRef I) voterStructTy))
      (.storageRef (delegateCurrentVoterRef w) voterStructTy) (by decide)]
    exact store_get_self (delegateCurrentStore w) "sender"
      (.storageRef (delegateSenderRef I) voterStructTy)
  change
    (match (delegateCurrentWithDelegateStore I w).get? "sender" with
    | some (.storageRef er ty') =>
        evalStorageRefFrom? ballotConfig
          { contract := ballotContract, locals := delegateCurrentWithDelegateStore I w } evm er ty'
          [StorageRefStep.field field]
    | _ =>
        match
          evalStorageRef ballotConfig
            { contract := ballotContract, locals := delegateCurrentWithDelegateStore I w } evm
            (aliasF "sender" field) with
        | .ok er => do
            let ty' <- EvalResult.ofOption EvalError.storageError
              (storageTypeAt? ballotContract.storage er)
            pure (er, ty')
        | .revert => .revert
        | .error e => .error e) = .ok (delegateSenderFieldRef I field, ty)
  rw [hget]
  simp [evalStorageRefFrom?, evalStorageRefStep, delegateSenderRef, delegateSenderFieldRef,
    EvalResult.bind, EvalResult.ofOption, bind, pure, hty]

theorem evalExpr_delegate_tail_to_afterDelegate (evm : EVM.State) (I : ExecutionEnv)
    (w : UInt256) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateCurrentWithDelegateStore I w }
      evm (.var "to") = .ok (delegateCurrentToValue w) := by
  rw [evalExpr?]
  change EvalResult.ofOption EvalError.unboundVariable
      ((delegateCurrentWithDelegateStore I w).get? "to") = .ok (delegateCurrentToValue w)
  rw [delegateCurrentWithDelegateStore_to]
  rfl

theorem delegateAssignTailVoted (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv)
    (w : UInt256) :
    assignStorageRef? ballotConfig
      { contract := ballotContract, locals := delegateCurrentWithDelegateStore I w }
      (evm₀.setStorage s) .storage (aliasF "sender" "voted") (.bool true) =
        .ok ({ contract := ballotContract, locals := delegateCurrentWithDelegateStore I w },
          evm₀.setStorage (delegateAfterVotedSlots s I)) := by
  rw [assignStorageRef?]
  simp only [resolveStorageRef_delegate_tail_senderField_afterDelegate
    (evm₀.setStorage s) I w "voted"
    (.elem .bool) (by rfl), bind, EvalResult.bind, EvalResult.ofOption, pure]
  rw [show ballotConfig.storageBackend = solidityStorageBackend ballotStorageLayout from rfl]
  rw [storage_setStorage hex]
  rw [solidityStorageBackend_write_elem
    (loc := { slot := delegateSenderPackedSlot I, offset := 0, size := 1, hbound := by decide, type := .bool })
    (hloc := by rfl)
    (hstore := storageLocStore_bool_true_offset0' s (delegateSenderPackedSlot I))]
  simp [delegateAfterVotedSlots, delegateSenderVotedStoreAt, delegateSenderPackedAt]

theorem delegateAssignTailDelegate (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv)
    (w : UInt256) (hcanon : w.toNat < EVM.addressModulus) :
    assignStorageRef? ballotConfig
      { contract := ballotContract, locals := delegateCurrentWithDelegateStore I w }
      (evm₀.setStorage (delegateAfterVotedSlots s I)) .storage
      (aliasF "sender" "delegate") (delegateCurrentToValue w) =
        .ok ({ contract := ballotContract, locals := delegateCurrentWithDelegateStore I w },
          evm₀.setStorage (delegateTailAfterSenderSlots s I w)) := by
  rw [assignStorageRef?]
  simp only [resolveStorageRef_delegate_tail_senderField_afterDelegate
    (evm₀.setStorage (delegateAfterVotedSlots s I))
    I w "delegate" (.elem .address) (by rfl), bind, EvalResult.bind, EvalResult.ofOption, pure]
  rw [show ballotConfig.storageBackend = solidityStorageBackend ballotStorageLayout from rfl]
  rw [storage_setStorage hex]
  rw [solidityStorageBackend_write_elem
    (loc := { slot := delegateSenderPackedSlot I, offset := 1, size := 20, hbound := by decide, type := .address })
    (s' := delegateTailAfterSenderSlots s I w)
    (hloc := by rfl)
    (hstore := by
      have h := storageLocStore_address_offset1_after_bool_true (hbound := by decide) s
        (delegateSenderPackedSlot I) w hcanon
      have h2 : (delegateAfterVotedSlots s I).store (delegateSenderPackedSlot I)
          (delegateTailSenderPackedStoreAt s I w) = delegateTailAfterSenderSlots s I w := by
        unfold delegateAfterVotedSlots delegateTailAfterSenderSlots
        exact SlotMap.store_store_self _ _ _ _
      rw [← h2]
      exact h)]
  simp [delegateTailAfterSenderSlots, delegateAfterVotedSlots]

theorem evalExpr_delegate_tail_delegate_weight (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv)
    (w : UInt256) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateCurrentWithDelegateStore I w }
      (evm₀.setStorage s) (.storage (aliasF "delegate_" "weight")) =
        .ok (.int (Int.ofNat (delegateTailVoterWeightAt s w).toNat)) := by
  have hresolve := resolveStorageRef_delegate_tail_delegateField (evm₀.setStorage s) I w "weight"
    (.elem (.int uint256Int)) (by rfl)
  have hread :
      ballotConfig.storageBackend.read (delegateCurrentVoterFieldRef w "weight")
          (.elem (.int uint256Int)) (evm₀.setStorage s).storage =
        .ok (.int (Int.ofNat (delegateTailVoterWeightAt s w).toNat)) := by
    rw [readStorage?_elem (hbackend := rfl) (hloc := by rfl)]
    change EvalResult.ok (storageLocLoad (evm₀.setStorage s).storage (uint256Loc (delegateVoterSlot w))) = _
    rw [storage_setStorage hex, storageLocLoad_uint256]
    rfl
  rw [evalExpr?]
  simp only [hresolve, hread, bind, EvalResult.bind]

theorem evalExpr_delegate_tail_delegate_weight_ge_true (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv)
    (w : UInt256) (hweight : delegateTailVoterWeightAt s w ≠ ⟨0⟩) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateCurrentWithDelegateStore I w }
      (evm₀.setStorage s) (.binary .ge (.storage (aliasF "delegate_" "weight")) (.intLit 1)) =
        .ok (.bool true) := by
  have hnat : 1 ≤ (delegateTailVoterWeightAt s w).toNat := by
    have hnz : (delegateTailVoterWeightAt s w).toNat ≠ 0 := by
      intro hz
      apply hweight
      apply u256_inj
      exact hz
    omega
  have hstorage := evalExpr_delegate_tail_delegate_weight hex s I w
  simp [evalExpr?, EvalResult.bind, bind, pure, evalBinaryOp?, hstorage, hnat]

theorem evalExpr_delegate_tail_delegate_weight_ge_false (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv)
    (w : UInt256) (hweight : delegateTailVoterWeightAt s w = ⟨0⟩) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateCurrentWithDelegateStore I w }
      (evm₀.setStorage s) (.binary .ge (.storage (aliasF "delegate_" "weight")) (.intLit 1)) =
        .ok (.bool false) := by
  have hstorage := evalExpr_delegate_tail_delegate_weight hex s I w
  simp [evalExpr?, EvalResult.bind, bind, pure, evalBinaryOp?, hstorage, hweight]

theorem evalExpr_delegate_tail_delegate_voted_false (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv)
    (w : UInt256) (hzero : delegateTailVoterVotedByteAt s w = ⟨0⟩) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateCurrentWithDelegateStore I w }
      (evm₀.setStorage s) (.storage (aliasF "delegate_" "voted")) = .ok (.bool false) := by
  have hresolve := resolveStorageRef_delegate_tail_delegateField (evm₀.setStorage s) I w "voted" (.elem .bool)
    (by rfl)
  have hread :
      ballotConfig.storageBackend.read (delegateCurrentVoterFieldRef w "voted") (.elem .bool) (evm₀.setStorage s).storage =
        .ok (.bool false) := by
    rw [show ballotConfig.storageBackend = solidityStorageBackend ballotStorageLayout from rfl,
      solidityStorageBackend_read_elem (hloc := by rfl)]
    change EvalResult.ok (storageLocLoad (evm₀.setStorage s).storage
        { slot := delegateVoterPackedSlot w, offset := 0, size := 1, hbound := _, type := .bool }) =
      EvalResult.ok (Value.bool false)
    rw [storage_setStorage hex, storageLocLoad_bool_offset0_false' s (delegateVoterPackedSlot w)
      (by rw [u256_land_comm]; exact hzero)]
  rw [evalExpr?]
  simp only [hresolve, hread, bind, EvalResult.bind]

theorem evalExpr_delegate_tail_delegate_voted_true (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv)
    (w : UInt256) (hnz : delegateTailVoterVotedByteAt s w ≠ ⟨0⟩) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateCurrentWithDelegateStore I w }
      (evm₀.setStorage s) (.storage (aliasF "delegate_" "voted")) = .ok (.bool true) := by
  have hresolve := resolveStorageRef_delegate_tail_delegateField (evm₀.setStorage s) I w "voted" (.elem .bool)
    (by rfl)
  have hread :
      ballotConfig.storageBackend.read (delegateCurrentVoterFieldRef w "voted") (.elem .bool) (evm₀.setStorage s).storage =
        .ok (.bool true) := by
    rw [show ballotConfig.storageBackend = solidityStorageBackend ballotStorageLayout from rfl,
      solidityStorageBackend_read_elem (hloc := by rfl)]
    change EvalResult.ok (storageLocLoad (evm₀.setStorage s).storage
        { slot := delegateVoterPackedSlot w, offset := 0, size := 1, hbound := _, type := .bool }) =
      EvalResult.ok (Value.bool true)
    rw [storage_setStorage hex, storageLocLoad_bool_offset0_true' s (delegateVoterPackedSlot w)
      (by rw [u256_land_comm]; exact hnz)]
  rw [evalExpr?]
  simp only [hresolve, hread, bind, EvalResult.bind]

theorem evalExpr_delegate_tail_sender_weight_afterDelegate (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (w : UInt256) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateCurrentWithDelegateStore I w }
      (evm₀.setStorage s) (.storage (aliasF "sender" "weight")) =
        .ok (.int (Int.ofNat (delegateSenderWeightAt s I).toNat)) := by
  have hresolve := resolveStorageRef_delegate_tail_senderField_afterDelegate (evm₀.setStorage s) I w "weight"
    (.elem (.int uint256Int)) (by rfl)
  have hread :
      ballotConfig.storageBackend.read (delegateSenderFieldRef I "weight")
          (.elem (.int uint256Int)) (evm₀.setStorage s).storage =
        .ok (.int (Int.ofNat (delegateSenderWeightAt s I).toNat)) := by
    rw [readStorage?_elem (hbackend := rfl) (hloc := by rfl)]
    change EvalResult.ok (storageLocLoad (evm₀.setStorage s).storage (uint256Loc (delegateSenderSlot I))) = _
    rw [storage_setStorage hex, storageLocLoad_uint256]
    rfl
  rw [evalExpr?]
  simp only [hresolve, hread, bind, EvalResult.bind]

theorem evalExpr_delegate_tail_delegate_weight_add (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv)
    (w : UInt256)
    (hfit :
      (delegateTailVoterWeightAt s w).toNat +
          (delegateSenderWeightAt s I).toNat < UInt256.size) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateCurrentWithDelegateStore I w }
      (evm₀.setStorage s)
      (u256 (.binary .add (.storage (aliasF "delegate_" "weight"))
        (.storage (aliasF "sender" "weight")))) =
        .ok (.int (Int.ofNat (UInt256.add (delegateTailVoterWeightAt s w)
          (delegateSenderWeightAt s I)).toNat)) := by
  have hdel := evalExpr_delegate_tail_delegate_weight hex s I w
  have hsender := evalExpr_delegate_tail_sender_weight_afterDelegate hex s I w
  have hlt : ¬ Int.ofNat ((delegateTailVoterWeightAt s w).toNat +
      (delegateSenderWeightAt s I).toNat) ≥ (2 : Int) ^ 256 := by
    exact not_le.mpr (Int.ofNat_lt.mpr (by simpa [UInt256.size] using hfit))
  have hnonneg : ¬ Int.ofNat ((delegateTailVoterWeightAt s w).toNat +
      (delegateSenderWeightAt s I).toNat) < 0 := by
    exact not_lt.mpr (Int.natCast_nonneg _)
  have hadd :
      Int.ofNat (delegateTailVoterWeightAt s w).toNat +
          Int.ofNat (delegateSenderWeightAt s I).toNat =
        Int.ofNat ((delegateTailVoterWeightAt s w).toNat +
          (delegateSenderWeightAt s I).toNat) := by
    exact (Int.natCast_add _ _).symm
  have hword :
      (UInt256.add (delegateTailVoterWeightAt s w)
          (delegateSenderWeightAt s I)).toNat =
        (delegateTailVoterWeightAt s w).toNat +
          (delegateSenderWeightAt s I).toNat := by
    change ((delegateTailVoterWeightAt s w) + (delegateSenderWeightAt s I)).toNat = _
    rw [uadd_toNat]
    exact Nat.mod_eq_of_lt hfit
  simp [u256, evalExpr?, EvalResult.bind, bind, hdel, hsender, evalBinaryOp?, uint256Int,
    hadd, hword]
  rw [if_neg]
  · rfl
  · intro hbad
    rcases hbad with hbad | hbad
    · exact hnonneg hbad
    · exact hlt hbad

theorem evalExpr_delegate_tail_delegate_weight_add_revert (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (w : UInt256)
    (hover : UInt256.size ≤
      (delegateTailVoterWeightAt s w).toNat +
        (delegateSenderWeightAt s I).toNat) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateCurrentWithDelegateStore I w }
      (evm₀.setStorage s)
      (u256 (.binary .add (.storage (aliasF "delegate_" "weight"))
        (.storage (aliasF "sender" "weight")))) = .revert := by
  have hdel := evalExpr_delegate_tail_delegate_weight hex s I w
  have hsender := evalExpr_delegate_tail_sender_weight_afterDelegate hex s I w
  have hge : Int.ofNat ((delegateTailVoterWeightAt s w).toNat +
      (delegateSenderWeightAt s I).toNat) ≥ (2 : Int) ^ 256 := by
    rw [UInt256.size] at hover
    exact Int.ofNat_le.mpr hover
  have hadd :
      Int.ofNat (delegateTailVoterWeightAt s w).toNat +
          Int.ofNat (delegateSenderWeightAt s I).toNat =
        Int.ofNat ((delegateTailVoterWeightAt s w).toNat +
          (delegateSenderWeightAt s I).toNat) := by
    exact (Int.natCast_add _ _).symm
  simp [u256, evalExpr?, EvalResult.bind, bind, hdel, hsender, evalBinaryOp?, uint256Int,
    hadd]
  intro _
  exact_mod_cast hover

theorem delegateAssignTailVoterWeight (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv)
    (w : UInt256) :
    assignStorageRef? ballotConfig
      { contract := ballotContract, locals := delegateCurrentWithDelegateStore I w }
      (evm₀.setStorage (delegateTailAfterSenderSlots s I w)) .storage (aliasF "delegate_" "weight")
      (.int (Int.ofNat (delegateTailUpdatedVoterWeightAt s I w).toNat)) =
        .ok ({ contract := ballotContract, locals := delegateCurrentWithDelegateStore I w },
          evm₀.setStorage (delegateTailFalseSuccessSlots s I w)) := by
  rw [assignStorageRef?]
  simp only [resolveStorageRef_delegate_tail_delegateField (evm₀.setStorage (delegateTailAfterSenderSlots s I w))
    I w "weight" (.elem (.int uint256Int)) (by rfl), bind, EvalResult.bind,
    EvalResult.ofOption, pure]
  rw [show ballotConfig.storageBackend = solidityStorageBackend ballotStorageLayout from rfl]
  rw [storage_setStorage hex]
  rw [solidityStorageBackend_write_elem
    (loc := wordLoc (delegateVoterSlot w)) (hloc := by rfl)
    (hstore := storageLocStore_uint256 _ (delegateVoterSlot w) (delegateTailUpdatedVoterWeightAt s I w))]
  simp [delegateTailFalseSuccessSlots]

theorem evalExpr_delegate_tail_delegate_vote (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv)
    (w : UInt256) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateCurrentWithDelegateStore I w }
      (evm₀.setStorage s) (.storage (aliasF "delegate_" "vote")) =
        .ok (.int (Int.ofNat (delegateTailVoterVoteAt s w).toNat)) := by
  have hresolve := resolveStorageRef_delegate_tail_delegateField (evm₀.setStorage s) I w "vote"
    (.elem (.int uint256Int)) (by rfl)
  have hread :
      ballotConfig.storageBackend.read (delegateCurrentVoterFieldRef w "vote")
          (.elem (.int uint256Int)) (evm₀.setStorage s).storage =
        .ok (.int (Int.ofNat (delegateTailVoterVoteAt s w).toNat)) := by
    rw [readStorage?_elem (hbackend := rfl) (hloc := by rfl)]
    change EvalResult.ok (storageLocLoad (evm₀.setStorage s).storage (uint256Loc (delegateVoterVoteSlot w))) = _
    rw [storage_setStorage hex, storageLocLoad_uint256]
    rfl
  rw [evalExpr?]
  simp only [hresolve, hread, bind, EvalResult.bind]

theorem delegateTailProposalCountSlotAt_spec (s : SlotMap) (I : ExecutionEnv)
    (w : UInt256) :
    delegateTailProposalCountSlotAt s I w =
      proposalElemSlot
          (.int (Int.ofNat
            (delegateTailVoterVoteAt (delegateTailAfterSenderSlots s I w) w).toNat)) +
        ⟨1⟩ := by
  unfold delegateTailProposalCountSlotAt proposalElemSlot
  rw [keyValueToWord_uint256,
    u256_mul_comm ⟨2⟩
      (delegateTailVoterVoteAt (delegateTailAfterSenderSlots s I w) w),
    u256_mul_two_ofNat]
  rw [u256_add_comm (UInt256.ofNat
    ((delegateTailVoterVoteAt (delegateTailAfterSenderSlots s I w) w).toNat * 2))
    proposalsDataBase]
  exact u256_add_comm _ _

theorem delegateTailArrayIndexInBounds_ok (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv)
    (w : UInt256)
    (hbound :
      (delegateTailVoterVoteAt (delegateTailAfterSenderSlots s I w) w).toNat <
        (delegateTailProposalsLengthAt (delegateTailAfterSenderSlots s I w)).toNat) :
    arrayIndexInBounds? ballotConfig.storageBackend (evm₀.setStorage (delegateTailAfterSenderSlots s I w)).storage ballotContract.storage
      "proposals" []
      (.int (Int.ofNat
        (delegateTailVoterVoteAt (delegateTailAfterSenderSlots s I w) w).toNat)) =
        .ok () := by
  have hboundStorage :
      (delegateTailVoterVoteAt (delegateTailAfterSenderSlots s I w) w).toNat <
        UInt256.toNat ((evm₀.setStorage (delegateTailAfterSenderSlots s I w)).storage.load ⟨2⟩) := by
    rw [storage_setStorage hex]
    exact hbound
  simp [arrayIndexInBounds?, storageTypeAt?, ballotContract, ballotStorageDecls]
  rw [ballotProposalsLength]
  simp only [if_pos hboundStorage]

theorem delegateTailArrayIndexInBounds_revert (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv)
    (w : UInt256)
    (hbound :
      ¬ (delegateTailVoterVoteAt (delegateTailAfterSenderSlots s I w) w).toNat <
        (delegateTailProposalsLengthAt (delegateTailAfterSenderSlots s I w)).toNat) :
    arrayIndexInBounds? ballotConfig.storageBackend (evm₀.setStorage (delegateTailAfterSenderSlots s I w)).storage ballotContract.storage
      "proposals" []
      (.int (Int.ofNat
        (delegateTailVoterVoteAt (delegateTailAfterSenderSlots s I w) w).toNat)) =
        .revert := by
  have hboundStorage :
      ¬ (delegateTailVoterVoteAt (delegateTailAfterSenderSlots s I w) w).toNat <
        UInt256.toNat ((evm₀.setStorage (delegateTailAfterSenderSlots s I w)).storage.load ⟨2⟩) := by
    rw [storage_setStorage hex]
    exact hbound
  simp [arrayIndexInBounds?, storageTypeAt?, ballotContract, ballotStorageDecls]
  rw [ballotProposalsLength]
  simp only [if_neg hboundStorage]

theorem evalStorageRef_delegate_tail_proposalCount (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (w : UInt256)
    (hbound :
      (delegateTailVoterVoteAt (delegateTailAfterSenderSlots s I w) w).toNat <
        (delegateTailProposalsLengthAt (delegateTailAfterSenderSlots s I w)).toNat) :
    evalStorageRef ballotConfig { contract := ballotContract, locals := delegateCurrentWithDelegateStore I w }
      (evm₀.setStorage (delegateTailAfterSenderSlots s I w))
      (proposalF (.storage (aliasF "delegate_" "vote")) "voteCount") =
        .ok (delegateTailProposalCountEvaledRef s I w) := by
  have hvote := evalExpr_delegate_tail_delegate_vote hex (delegateTailAfterSenderSlots s I w) I w
  have hboundsOk :
      arrayIndexInBounds? ballotConfig.storageBackend (evm₀.setStorage (delegateTailAfterSenderSlots s I w)).storage ballotContract.storage
        "proposals" []
        (.int (Int.ofNat
          (delegateTailVoterVoteAt (delegateTailAfterSenderSlots s I w) w).toNat)) =
          .ok () :=
    delegateTailArrayIndexInBounds_ok hex s I w hbound
  simp only [proposalF, evalStorageRef, evalStorageRefSteps.eq_def, evalStorageRefStep.eq_def,
    hvote, valueToKey?, EvalResult.ofOption, EvalResult.bind, bind, pure, List.nil_append]
  rw [hboundsOk]
  simp [delegateTailProposalCountEvaledRef]

theorem evalStorageRef_delegate_tail_proposalCount_revert (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (w : UInt256)
    (hbound :
      ¬ (delegateTailVoterVoteAt (delegateTailAfterSenderSlots s I w) w).toNat <
        (delegateTailProposalsLengthAt (delegateTailAfterSenderSlots s I w)).toNat) :
    evalStorageRef ballotConfig { contract := ballotContract, locals := delegateCurrentWithDelegateStore I w }
      (evm₀.setStorage (delegateTailAfterSenderSlots s I w))
      (proposalF (.storage (aliasF "delegate_" "vote")) "voteCount") = .revert := by
  have hvote := evalExpr_delegate_tail_delegate_vote hex (delegateTailAfterSenderSlots s I w) I w
  have hboundsRevert :
      arrayIndexInBounds? ballotConfig.storageBackend (evm₀.setStorage (delegateTailAfterSenderSlots s I w)).storage ballotContract.storage
        "proposals" []
        (.int (Int.ofNat
          (delegateTailVoterVoteAt (delegateTailAfterSenderSlots s I w) w).toNat)) =
          .revert :=
    delegateTailArrayIndexInBounds_revert hex s I w hbound
  simp only [proposalF, evalStorageRef, evalStorageRefSteps.eq_def, evalStorageRefStep.eq_def,
    hvote, valueToKey?, EvalResult.ofOption, EvalResult.bind, bind, pure, List.nil_append]
  rw [hboundsRevert]

theorem evalExpr_delegate_tail_proposal_count (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (w : UInt256)
    (hbound :
      (delegateTailVoterVoteAt (delegateTailAfterSenderSlots s I w) w).toNat <
        (delegateTailProposalsLengthAt (delegateTailAfterSenderSlots s I w)).toNat) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateCurrentWithDelegateStore I w }
      (evm₀.setStorage (delegateTailAfterSenderSlots s I w))
      (.storage (proposalF (.storage (aliasF "delegate_" "vote")) "voteCount")) =
        .ok (.int (Int.ofNat
          (delegateTailProposalCountAt s I w).toNat)) := by
  have hbase :
      (delegateCurrentWithDelegateStore I w).get?
          (proposalF (.storage (aliasF "delegate_" "vote")) "voteCount").base = none := by
    simp [delegateCurrentWithDelegateStore, delegateCurrentWithSenderStore, delegateCurrentStore,
      proposalF]
  have hty :
      storageTypeAt? ballotContract.storage (delegateTailProposalCountEvaledRef s I w) =
        some (.elem (.int uint256Int)) := by
    simp [delegateTailProposalCountEvaledRef, storageTypeAt?, storageTypeStep?, ballotContract,
      ballotStorageDecls, proposalStructTy, uint256St]
  have hloc :
      ballotConfig.storageBackend.locate? (delegateTailProposalCountEvaledRef s I w) =
        some (.leaf (wordLoc (delegateTailProposalCountSlotAt s I w))) := by
    simp [delegateTailProposalCountEvaledRef, ballotConfig,
      delegateTailProposalCountSlotAt_spec, u256_add_comm]
  have hload :
      storageLocLoad (evm₀.setStorage (delegateTailAfterSenderSlots s I w)).storage
          (wordLoc (delegateTailProposalCountSlotAt s I w)) =
        .int (Int.ofNat
          (delegateTailProposalCountAt s I w).toNat) := by
    rw [storage_setStorage hex]
    exact storageLocLoad_uint256 (delegateTailAfterSenderSlots s I w)
      (delegateTailProposalCountSlotAt s I w)
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .int uint256Int) (hbase := hbase)
    (her := evalStorageRef_delegate_tail_proposalCount hex s I w hbound)
    (hty := hty) (hloc := hloc)]
  rw [hload]

theorem evalExpr_delegate_tail_proposal_count_add (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (w : UInt256)
    (hbound :
      (delegateTailVoterVoteAt (delegateTailAfterSenderSlots s I w) w).toNat <
        (delegateTailProposalsLengthAt (delegateTailAfterSenderSlots s I w)).toNat)
    (hfit :
      (delegateTailProposalCountAt s I w).toNat +
          (delegateSenderWeightAt (delegateTailAfterSenderSlots s I w) I).toNat <
        UInt256.size) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateCurrentWithDelegateStore I w }
      (evm₀.setStorage (delegateTailAfterSenderSlots s I w))
      (u256 (.binary .add
        (.storage (proposalF (.storage (aliasF "delegate_" "vote")) "voteCount"))
        (.storage (aliasF "sender" "weight")))) =
        .ok (.int (Int.ofNat (UInt256.add
          (delegateTailProposalCountAt s I w)
          (delegateSenderWeightAt (delegateTailAfterSenderSlots s I w) I)).toNat)) := by
  have hcount := evalExpr_delegate_tail_proposal_count hex s I w hbound
  have hweight :=
    evalExpr_delegate_tail_sender_weight_afterDelegate hex (delegateTailAfterSenderSlots s I w) I w
  have hlt : ¬ Int.ofNat
      ((delegateTailProposalCountAt s I w).toNat +
      (delegateSenderWeightAt (delegateTailAfterSenderSlots s I w) I).toNat) ≥
        (2 : Int) ^ 256 := by
    exact not_le.mpr (Int.ofNat_lt.mpr (by simpa [UInt256.size] using hfit))
  have hnonneg : ¬ Int.ofNat
      ((delegateTailProposalCountAt s I w).toNat +
      (delegateSenderWeightAt (delegateTailAfterSenderSlots s I w) I).toNat) < 0 := by
    exact not_lt.mpr (Int.natCast_nonneg _)
  have hadd :
      Int.ofNat (delegateTailProposalCountAt s I w).toNat +
          Int.ofNat (delegateSenderWeightAt (delegateTailAfterSenderSlots s I w) I).toNat =
        Int.ofNat ((delegateTailProposalCountAt s I w).toNat +
          (delegateSenderWeightAt (delegateTailAfterSenderSlots s I w) I).toNat) := by
    exact (Int.natCast_add _ _).symm
  have hword :
      (UInt256.add (delegateTailProposalCountAt s I w)
          (delegateSenderWeightAt (delegateTailAfterSenderSlots s I w) I)).toNat =
        (delegateTailProposalCountAt s I w).toNat +
          (delegateSenderWeightAt (delegateTailAfterSenderSlots s I w) I).toNat := by
    change ((delegateTailProposalCountAt s I w) +
        (delegateSenderWeightAt (delegateTailAfterSenderSlots s I w) I)).toNat = _
    rw [uadd_toNat]
    exact Nat.mod_eq_of_lt hfit
  simp [u256, evalExpr?, EvalResult.bind, bind, hcount, hweight, evalBinaryOp?, uint256Int,
    hadd, hword]
  rw [if_neg]
  · rfl
  · intro hbad
    rcases hbad with hbad | hbad
    · exact hnonneg hbad
    · exact hlt hbad

theorem evalExpr_delegate_tail_proposal_count_add_revert (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (w : UInt256)
    (hbound :
      (delegateTailVoterVoteAt (delegateTailAfterSenderSlots s I w) w).toNat <
        (delegateTailProposalsLengthAt (delegateTailAfterSenderSlots s I w)).toNat)
    (hover : UInt256.size ≤
      (delegateTailProposalCountAt s I w).toNat +
        (delegateSenderWeightAt (delegateTailAfterSenderSlots s I w) I).toNat) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateCurrentWithDelegateStore I w }
      (evm₀.setStorage (delegateTailAfterSenderSlots s I w))
      (u256 (.binary .add
        (.storage (proposalF (.storage (aliasF "delegate_" "vote")) "voteCount"))
        (.storage (aliasF "sender" "weight")))) = .revert := by
  have hcount := evalExpr_delegate_tail_proposal_count hex s I w hbound
  have hweight :=
    evalExpr_delegate_tail_sender_weight_afterDelegate hex (delegateTailAfterSenderSlots s I w) I w
  have hge : Int.ofNat
      ((delegateTailProposalCountAt s I w).toNat +
      (delegateSenderWeightAt (delegateTailAfterSenderSlots s I w) I).toNat) ≥
        (2 : Int) ^ 256 := by
    rw [UInt256.size] at hover
    exact Int.ofNat_le.mpr hover
  have hadd :
      Int.ofNat (delegateTailProposalCountAt s I w).toNat +
          Int.ofNat (delegateSenderWeightAt (delegateTailAfterSenderSlots s I w) I).toNat =
        Int.ofNat ((delegateTailProposalCountAt s I w).toNat +
          (delegateSenderWeightAt (delegateTailAfterSenderSlots s I w) I).toNat) := by
    exact (Int.natCast_add _ _).symm
  simp [u256, evalExpr?, EvalResult.bind, bind, hcount, hweight, evalBinaryOp?, uint256Int,
    hadd]
  intro _
  exact_mod_cast hover

theorem evalExpr_delegate_tail_proposal_count_add_oob_revert (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (w : UInt256)
    (hbound :
      ¬ (delegateTailVoterVoteAt (delegateTailAfterSenderSlots s I w) w).toNat <
        (delegateTailProposalsLengthAt (delegateTailAfterSenderSlots s I w)).toNat) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateCurrentWithDelegateStore I w }
      (evm₀.setStorage (delegateTailAfterSenderSlots s I w))
      (u256 (.binary .add
        (.storage (proposalF (.storage (aliasF "delegate_" "vote")) "voteCount"))
        (.storage (aliasF "sender" "weight")))) = .revert := by
  have hrevert := evalStorageRef_delegate_tail_proposalCount_revert hex s I w hbound
  have hbase :
      (delegateCurrentWithDelegateStore I w).get?
          (proposalF (.storage (aliasF "delegate_" "vote")) "voteCount").base = none := by
    simp [delegateCurrentWithDelegateStore, delegateCurrentWithSenderStore, delegateCurrentStore,
      proposalF]
  rw [u256, evalExpr?]
  simp only [evalExpr?, hbase, resolveStorageRef?, hrevert, EvalResult.bind, bind]

theorem delegateAssignTailProposalCount (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv)
    (w : UInt256)
    (hbound :
      (delegateTailVoterVoteAt (delegateTailAfterSenderSlots s I w) w).toNat <
        (delegateTailProposalsLengthAt (delegateTailAfterSenderSlots s I w)).toNat)
    (_hfit :
      (delegateTailProposalCountAt s I w).toNat +
          (delegateSenderWeightAt (delegateTailAfterSenderSlots s I w) I).toNat <
        UInt256.size) :
    assignStorageRef? ballotConfig { contract := ballotContract, locals := delegateCurrentWithDelegateStore I w }
      (evm₀.setStorage (delegateTailAfterSenderSlots s I w)) .storage
      (proposalF (.storage (aliasF "delegate_" "vote")) "voteCount")
      (.int (Int.ofNat (delegateTailUpdatedProposalCountAt s I w).toNat)) =
        .ok ({ contract := ballotContract, locals := delegateCurrentWithDelegateStore I w },
          evm₀.setStorage (delegateTailTrueSuccessSlots s I w)) := by
  apply assignStorageRef_storage_scalar (hbackend := rfl) (hleaf := Or.inl ⟨_, rfl⟩) (er := delegateTailProposalCountEvaledRef s I w)
      (loc := wordLoc (delegateTailProposalCountSlotAt s I w))
      (ty := .elem (.int uint256Int))
      (hbase := by
        simp [delegateCurrentWithDelegateStore, delegateCurrentWithSenderStore,
          delegateCurrentStore, proposalF])
      (her := evalStorageRef_delegate_tail_proposalCount hex s I w hbound)
      (hty := by simp [storageTypeAt?, delegateTailProposalCountEvaledRef, ballotContract,
        ballotStorageDecls, proposalStructTy, uint256St, storageTypeStep?])
      (hloc := by
        simp [delegateTailProposalCountEvaledRef,
          delegateTailProposalCountSlotAt_spec, u256_add_comm])
  exact storageLocStore_threaded hex (storageLocStore_uint256 _ _ _)

theorem ballotDelegateStele_tailAfterLoopDelegateWeight (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (w : UInt256)
    (hweight : delegateTailVoterWeightAt s w ≠ ⟨0⟩) :
    ExecBlock ballotConfig { contract := ballotContract, locals := delegateCurrentWithSenderStore I w }
      (evm₀.setStorage s)
      [ .letStorage "delegate_" (voterRef (.var "to")),
        .require (.binary .ge (.storage (aliasF "delegate_" "weight")) (.intLit 1)) ]
      (.ok { contract := ballotContract, locals := delegateCurrentWithDelegateStore I w } (evm₀.setStorage s)) := by
  refine ExecBlock.consNormal
    (ExecStmt.letStorage (resolveStorageRef_delegate_tail_voter (evm₀.setStorage s) I w)) ?_
  exact ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_tail_delegate_weight_ge_true hex s I w hweight))
    ExecBlock.nil

theorem ballotDelegateStele_tailDelegateWeightRevert (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (w : UInt256)
    (hweight : delegateTailVoterWeightAt s w = ⟨0⟩) :
    ExecBlock ballotConfig { contract := ballotContract, locals := delegateCurrentWithSenderStore I w }
      (evm₀.setStorage s)
      [ .letStorage "delegate_" (voterRef (.var "to")),
        .require (.binary .ge (.storage (aliasF "delegate_" "weight")) (.intLit 1)) ]
      .reverted := by
  refine ExecBlock.consNormal
    (ExecStmt.letStorage (resolveStorageRef_delegate_tail_voter (evm₀.setStorage s) I w)) ?_
  exact ExecBlock.consRevert
    (ExecStmt.requireFalse (evalExpr_delegate_tail_delegate_weight_ge_false hex s I w hweight))

theorem ballotDelegateBodyReverts_tailDelegateWeight (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (w : UInt256)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (hsrc : evm₀.executionEnv.source = I.source)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightAt s I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByteAt s I = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hwhile :
      ExecStmt ballotConfig { contract := ballotContract, locals := delegateWithSenderStore I  }
      (evm₀.setStorage s)
        (.while (.binary .ne (.storage (voterF (.var "to") "delegate")) zeroAddr)
          [ .assign .localVar { base := "to" } (.storage (voterF (.var "to") "delegate")),
            .require (.binary .ne (.var "to") sender) ])
        (.ok { contract := ballotContract, locals := delegateCurrentWithSenderStore I w } (evm₀.setStorage s)))
    (hdelegateWeight : delegateTailVoterWeightAt s w = ⟨0⟩) :
    ExecTransitionBody ballotConfig ballotContract (evm₀.setStorage s)
      (delegateStore I)
      delegateTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true (by simpa using hwv))) ?_
  refine ExecBlock.consNormal (ExecStmt.letStorage (resolveStorageRef_delegate_sender (evm₀.setStorage s) I (by simpa using hsrc))) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_sender_weight_zero_false hex s I hweight)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_sender_not_voted_true hex s I hvoted)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_to_ne_sender_true (evm₀.setStorage s) I (by simpa using hsrc) hcanon hnotself)) ?_
  refine ExecBlock.consNormal hwhile ?_
  refine ExecBlock.consNormal
    (ExecStmt.letStorage (resolveStorageRef_delegate_tail_voter (evm₀.setStorage s) I w)) ?_
  exact ExecBlock.consRevert
    (ExecStmt.requireFalse (evalExpr_delegate_tail_delegate_weight_ge_false hex s I w hdelegateWeight))

theorem ballotDelegateBodyReturns_tailNotVoted (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv)
    (w : UInt256)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (hsrc : evm₀.executionEnv.source = I.source)
    (hcanonInit : (delegateToWord I).toNat < EVM.addressModulus)
    (hcanonTail : w.toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightAt s I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByteAt s I = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hwhile :
      ExecStmt ballotConfig { contract := ballotContract, locals := delegateWithSenderStore I  }
      (evm₀.setStorage s)
        (.while (.binary .ne (.storage (voterF (.var "to") "delegate")) zeroAddr)
          [ .assign .localVar { base := "to" } (.storage (voterF (.var "to") "delegate")),
            .require (.binary .ne (.var "to") sender) ])
        (.ok { contract := ballotContract, locals := delegateCurrentWithSenderStore I w } (evm₀.setStorage s)))
    (hdelegateWeight : delegateTailVoterWeightAt s w ≠ ⟨0⟩)
    (hdelegateNotVoted :
      delegateTailVoterVotedByteAt (delegateTailAfterSenderSlots s I w) w = ⟨0⟩)
    (hfit :
      (delegateTailVoterWeightAt (delegateTailAfterSenderSlots s I w) w).toNat +
          (delegateSenderWeightAt (delegateTailAfterSenderSlots s I w) I).toNat <
        UInt256.size)
    (hperm : evm₀.executionEnv.perm = true) :
    ExecTransitionBody ballotConfig ballotContract (evm₀.setStorage s)
      (delegateStore I)
      delegateTransition.body
      (.returned { contract := ballotContract, locals := delegateCurrentWithDelegateStore I w }
        (evm₀.setStorage (delegateTailFalseSuccessSlots s I w)) none) := by
  refine ExecFuncBody.execBlockOK ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true (by simpa using hwv))) ?_
  refine ExecBlock.consNormal (ExecStmt.letStorage (resolveStorageRef_delegate_sender (evm₀.setStorage s) I (by simpa using hsrc))) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_sender_weight_zero_false hex s I hweight)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_sender_not_voted_true hex s I hvoted)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_to_ne_sender_true (evm₀.setStorage s) I (by simpa using hsrc) hcanonInit hnotself)) ?_
  refine ExecBlock.consNormal hwhile ?_
  refine ExecBlock.consNormal (ExecStmt.letStorage (resolveStorageRef_delegate_tail_voter (evm₀.setStorage s) I w)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_tail_delegate_weight_ge_true hex s I w
      hdelegateWeight)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa using hperm))
      (by simp [evalExpr?, pure]) (delegateAssignTailVoted hex s I w)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa using hperm))
      (evalExpr_delegate_tail_to_afterDelegate (evm₀.setStorage (delegateAfterVotedSlots s I)) I w)
      (delegateAssignTailDelegate hex s I w hcanonTail)) ?_
  refine ExecBlock.consNormal ?_ ExecBlock.nil
  refine ExecStmt.iteFalse
    (evalExpr_delegate_tail_delegate_voted_false hex (delegateTailAfterSenderSlots s I w) I w
      hdelegateNotVoted) ?_
  exact ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa using hperm))
      (evalExpr_delegate_tail_delegate_weight_add hex (delegateTailAfterSenderSlots s I w) I w
        hfit)
      (delegateAssignTailVoterWeight hex s I w)) ExecBlock.nil

theorem ballotDelegateBodyReverts_tailNotVotedOverflow (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (w : UInt256)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (hsrc : evm₀.executionEnv.source = I.source)
    (hcanonInit : (delegateToWord I).toNat < EVM.addressModulus)
    (hcanonTail : w.toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightAt s I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByteAt s I = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hwhile :
      ExecStmt ballotConfig { contract := ballotContract, locals := delegateWithSenderStore I  }
      (evm₀.setStorage s)
        (.while (.binary .ne (.storage (voterF (.var "to") "delegate")) zeroAddr)
          [ .assign .localVar { base := "to" } (.storage (voterF (.var "to") "delegate")),
            .require (.binary .ne (.var "to") sender) ])
        (.ok { contract := ballotContract, locals := delegateCurrentWithSenderStore I w } (evm₀.setStorage s)))
    (hdelegateWeight : delegateTailVoterWeightAt s w ≠ ⟨0⟩)
    (hdelegateNotVoted :
      delegateTailVoterVotedByteAt (delegateTailAfterSenderSlots s I w) w = ⟨0⟩)
    (hover : UInt256.size ≤
      (delegateTailVoterWeightAt (delegateTailAfterSenderSlots s I w) w).toNat +
        (delegateSenderWeightAt (delegateTailAfterSenderSlots s I w) I).toNat)
    (hperm : evm₀.executionEnv.perm = true) :
    ExecTransitionBody ballotConfig ballotContract (evm₀.setStorage s)
      (delegateStore I)
      delegateTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true (by simpa using hwv))) ?_
  refine ExecBlock.consNormal (ExecStmt.letStorage (resolveStorageRef_delegate_sender (evm₀.setStorage s) I (by simpa using hsrc))) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_sender_weight_zero_false hex s I hweight)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_sender_not_voted_true hex s I hvoted)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_to_ne_sender_true (evm₀.setStorage s) I (by simpa using hsrc) hcanonInit hnotself)) ?_
  refine ExecBlock.consNormal hwhile ?_
  refine ExecBlock.consNormal (ExecStmt.letStorage (resolveStorageRef_delegate_tail_voter (evm₀.setStorage s) I w)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_tail_delegate_weight_ge_true hex s I w
      hdelegateWeight)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa using hperm))
      (by simp [evalExpr?, pure]) (delegateAssignTailVoted hex s I w)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa using hperm))
      (evalExpr_delegate_tail_to_afterDelegate (evm₀.setStorage (delegateAfterVotedSlots s I)) I w)
      (delegateAssignTailDelegate hex s I w hcanonTail)) ?_
  refine ExecBlock.consRevert ?_
  refine ExecStmt.iteFalse
    (evalExpr_delegate_tail_delegate_voted_false hex (delegateTailAfterSenderSlots s I w) I w
      hdelegateNotVoted) ?_
  exact ExecBlock.consRevert (ExecStmt.assignExprRevert
    (evalExpr_delegate_tail_delegate_weight_add_revert hex (delegateTailAfterSenderSlots s I w) I w
      hover))

theorem ballotDelegateBodyReturns_tailVoted (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv)
    (w : UInt256)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (hsrc : evm₀.executionEnv.source = I.source)
    (hcanonInit : (delegateToWord I).toNat < EVM.addressModulus)
    (hcanonTail : w.toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightAt s I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByteAt s I = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hwhile :
      ExecStmt ballotConfig { contract := ballotContract, locals := delegateWithSenderStore I  }
      (evm₀.setStorage s)
        (.while (.binary .ne (.storage (voterF (.var "to") "delegate")) zeroAddr)
          [ .assign .localVar { base := "to" } (.storage (voterF (.var "to") "delegate")),
            .require (.binary .ne (.var "to") sender) ])
        (.ok { contract := ballotContract, locals := delegateCurrentWithSenderStore I w } (evm₀.setStorage s)))
    (hdelegateWeight : delegateTailVoterWeightAt s w ≠ ⟨0⟩)
    (hdelegateVoted :
      delegateTailVoterVotedByteAt (delegateTailAfterSenderSlots s I w) w ≠ ⟨0⟩)
    (hbound :
      (delegateTailVoterVoteAt (delegateTailAfterSenderSlots s I w) w).toNat <
        (delegateTailProposalsLengthAt (delegateTailAfterSenderSlots s I w)).toNat)
    (hfit :
      (delegateTailProposalCountAt s I w).toNat +
          (delegateSenderWeightAt (delegateTailAfterSenderSlots s I w) I).toNat <
        UInt256.size)
    (hperm : evm₀.executionEnv.perm = true) :
    ExecTransitionBody ballotConfig ballotContract (evm₀.setStorage s)
      (delegateStore I)
      delegateTransition.body
      (.returned { contract := ballotContract, locals := delegateCurrentWithDelegateStore I w }
        (evm₀.setStorage (delegateTailTrueSuccessSlots s I w)) none) := by
  refine ExecFuncBody.execBlockOK ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true (by simpa using hwv))) ?_
  refine ExecBlock.consNormal (ExecStmt.letStorage (resolveStorageRef_delegate_sender (evm₀.setStorage s) I (by simpa using hsrc))) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_sender_weight_zero_false hex s I hweight)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_sender_not_voted_true hex s I hvoted)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_to_ne_sender_true (evm₀.setStorage s) I (by simpa using hsrc) hcanonInit hnotself)) ?_
  refine ExecBlock.consNormal hwhile ?_
  refine ExecBlock.consNormal (ExecStmt.letStorage (resolveStorageRef_delegate_tail_voter (evm₀.setStorage s) I w)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_tail_delegate_weight_ge_true hex s I w
      hdelegateWeight)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa using hperm))
      (by simp [evalExpr?, pure]) (delegateAssignTailVoted hex s I w)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa using hperm))
      (evalExpr_delegate_tail_to_afterDelegate (evm₀.setStorage (delegateAfterVotedSlots s I)) I w)
      (delegateAssignTailDelegate hex s I w hcanonTail)) ?_
  refine ExecBlock.consNormal ?_ ExecBlock.nil
  refine ExecStmt.iteTrue
    (evalExpr_delegate_tail_delegate_voted_true hex (delegateTailAfterSenderSlots s I w) I w
      hdelegateVoted) ?_
  exact ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa using hperm))
      (evalExpr_delegate_tail_proposal_count_add hex s I w hbound hfit)
      (delegateAssignTailProposalCount hex s I w hbound hfit)) ExecBlock.nil

theorem ballotDelegateBodyReverts_tailVotedOob (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (w : UInt256)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (hsrc : evm₀.executionEnv.source = I.source)
    (hcanonInit : (delegateToWord I).toNat < EVM.addressModulus)
    (hcanonTail : w.toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightAt s I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByteAt s I = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hwhile :
      ExecStmt ballotConfig { contract := ballotContract, locals := delegateWithSenderStore I  }
      (evm₀.setStorage s)
        (.while (.binary .ne (.storage (voterF (.var "to") "delegate")) zeroAddr)
          [ .assign .localVar { base := "to" } (.storage (voterF (.var "to") "delegate")),
            .require (.binary .ne (.var "to") sender) ])
        (.ok { contract := ballotContract, locals := delegateCurrentWithSenderStore I w } (evm₀.setStorage s)))
    (hdelegateWeight : delegateTailVoterWeightAt s w ≠ ⟨0⟩)
    (hdelegateVoted :
      delegateTailVoterVotedByteAt (delegateTailAfterSenderSlots s I w) w ≠ ⟨0⟩)
    (hbound :
      ¬ (delegateTailVoterVoteAt (delegateTailAfterSenderSlots s I w) w).toNat <
        (delegateTailProposalsLengthAt (delegateTailAfterSenderSlots s I w)).toNat)
    (hperm : evm₀.executionEnv.perm = true) :
    ExecTransitionBody ballotConfig ballotContract (evm₀.setStorage s)
      (delegateStore I)
      delegateTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true (by simpa using hwv))) ?_
  refine ExecBlock.consNormal (ExecStmt.letStorage (resolveStorageRef_delegate_sender (evm₀.setStorage s) I (by simpa using hsrc))) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_sender_weight_zero_false hex s I hweight)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_sender_not_voted_true hex s I hvoted)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_to_ne_sender_true (evm₀.setStorage s) I (by simpa using hsrc) hcanonInit hnotself)) ?_
  refine ExecBlock.consNormal hwhile ?_
  refine ExecBlock.consNormal (ExecStmt.letStorage (resolveStorageRef_delegate_tail_voter (evm₀.setStorage s) I w)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_tail_delegate_weight_ge_true hex s I w
      hdelegateWeight)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa using hperm))
      (by simp [evalExpr?, pure]) (delegateAssignTailVoted hex s I w)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa using hperm))
      (evalExpr_delegate_tail_to_afterDelegate (evm₀.setStorage (delegateAfterVotedSlots s I)) I w)
      (delegateAssignTailDelegate hex s I w hcanonTail)) ?_
  refine ExecBlock.consRevert ?_
  refine ExecStmt.iteTrue
    (evalExpr_delegate_tail_delegate_voted_true hex (delegateTailAfterSenderSlots s I w) I w
      hdelegateVoted) ?_
  exact ExecBlock.consRevert (ExecStmt.assignExprRevert
    (evalExpr_delegate_tail_proposal_count_add_oob_revert hex s I w hbound))

theorem ballotDelegateBodyReverts_tailVotedOverflow (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (w : UInt256)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (hsrc : evm₀.executionEnv.source = I.source)
    (hcanonInit : (delegateToWord I).toNat < EVM.addressModulus)
    (hcanonTail : w.toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightAt s I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByteAt s I = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hwhile :
      ExecStmt ballotConfig { contract := ballotContract, locals := delegateWithSenderStore I  }
      (evm₀.setStorage s)
        (.while (.binary .ne (.storage (voterF (.var "to") "delegate")) zeroAddr)
          [ .assign .localVar { base := "to" } (.storage (voterF (.var "to") "delegate")),
            .require (.binary .ne (.var "to") sender) ])
        (.ok { contract := ballotContract, locals := delegateCurrentWithSenderStore I w } (evm₀.setStorage s)))
    (hdelegateWeight : delegateTailVoterWeightAt s w ≠ ⟨0⟩)
    (hdelegateVoted :
      delegateTailVoterVotedByteAt (delegateTailAfterSenderSlots s I w) w ≠ ⟨0⟩)
    (hbound :
      (delegateTailVoterVoteAt (delegateTailAfterSenderSlots s I w) w).toNat <
        (delegateTailProposalsLengthAt (delegateTailAfterSenderSlots s I w)).toNat)
    (hover : UInt256.size ≤
      (delegateTailProposalCountAt s I w).toNat +
        (delegateSenderWeightAt (delegateTailAfterSenderSlots s I w) I).toNat)
    (hperm : evm₀.executionEnv.perm = true) :
    ExecTransitionBody ballotConfig ballotContract (evm₀.setStorage s)
      (delegateStore I)
      delegateTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true (by simpa using hwv))) ?_
  refine ExecBlock.consNormal (ExecStmt.letStorage (resolveStorageRef_delegate_sender (evm₀.setStorage s) I (by simpa using hsrc))) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_sender_weight_zero_false hex s I hweight)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_sender_not_voted_true hex s I hvoted)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_to_ne_sender_true (evm₀.setStorage s) I (by simpa using hsrc) hcanonInit hnotself)) ?_
  refine ExecBlock.consNormal hwhile ?_
  refine ExecBlock.consNormal (ExecStmt.letStorage (resolveStorageRef_delegate_tail_voter (evm₀.setStorage s) I w)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_tail_delegate_weight_ge_true hex s I w
      hdelegateWeight)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa using hperm))
      (by simp [evalExpr?, pure]) (delegateAssignTailVoted hex s I w)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa using hperm))
      (evalExpr_delegate_tail_to_afterDelegate (evm₀.setStorage (delegateAfterVotedSlots s I)) I w)
      (delegateAssignTailDelegate hex s I w hcanonTail)) ?_
  refine ExecBlock.consRevert ?_
  refine ExecStmt.iteTrue
    (evalExpr_delegate_tail_delegate_voted_true hex (delegateTailAfterSenderSlots s I w) I w
      hdelegateVoted) ?_
  exact ExecBlock.consRevert (ExecStmt.assignExprRevert
    (evalExpr_delegate_tail_proposal_count_add_revert hex s I w hbound hover))



end Stele

section Boundary

variable {σ : AccountMap} {I : ExecutionEnv} {acc : Account} {w : UInt256}

theorem delegateTailVoterWeightAt_of_get? (hacc : σ.get? I.codeOwner = some acc) :
    delegateTailVoterWeightAt acc.storage w = delegateVoterWeightWord σ I w :=
  (solcSlotWord_of_get? hacc _).symm

theorem delegateTailAfterSenderMap_eq (hacc : σ.get? I.codeOwner = some acc) :
    delegateTailAfterSenderMap σ I w =
      σ.insert I.codeOwner { acc with storage := delegateTailAfterSenderSlots acc.storage I w } := by
  unfold delegateTailAfterSenderMap delegateTailAfterSenderSlots
  rw [sstoreAccountMap_of_get? hacc, delegateTailSenderPackedStoreAt,
    delegateTailSenderPackedStoreWord, delegateSenderPackedAt_of_get? hacc]

theorem delegateTailVoterVotedByteAt_afterSender (hacc : σ.get? I.codeOwner = some acc) :
    delegateTailVoterVotedByteAt (delegateTailAfterSenderSlots acc.storage I w) w =
      delegateVoterVotedByte (delegateTailAfterSenderMap σ I w) I w := by
  rw [delegateTailAfterSenderMap_eq hacc]
  exact congrArg (fun x => UInt256.land ⟨255⟩ x)
    (solcSlotWord_insert_storage σ I acc _ _).symm

theorem delegateTailVoterWeightAt_afterSender (hacc : σ.get? I.codeOwner = some acc) :
    delegateTailVoterWeightAt (delegateTailAfterSenderSlots acc.storage I w) w =
      delegateVoterWeightWord (delegateTailAfterSenderMap σ I w) I w := by
  rw [delegateTailAfterSenderMap_eq hacc]
  exact (solcSlotWord_insert_storage σ I acc _ _).symm

theorem delegateTailSenderWeightAt_afterSender (hacc : σ.get? I.codeOwner = some acc) :
    delegateSenderWeightAt (delegateTailAfterSenderSlots acc.storage I w) I =
      delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I := by
  rw [delegateTailAfterSenderMap_eq hacc]
  exact (solcSlotWord_insert_storage σ I acc _ _).symm

theorem delegateTailVoterVoteAt_afterSender (hacc : σ.get? I.codeOwner = some acc) :
    delegateTailVoterVoteAt (delegateTailAfterSenderSlots acc.storage I w) w =
      delegateVoterVoteWord (delegateTailAfterSenderMap σ I w) I w := by
  rw [delegateTailAfterSenderMap_eq hacc]
  exact (solcSlotWord_insert_storage σ I acc _ _).symm

theorem delegateTailProposalsLengthAt_afterSender (hacc : σ.get? I.codeOwner = some acc) :
    delegateTailProposalsLengthAt (delegateTailAfterSenderSlots acc.storage I w) =
      delegateTailProposalsLengthWord σ I w := by
  unfold delegateTailProposalsLengthWord
  rw [delegateTailAfterSenderMap_eq hacc]
  exact (solcSlotWord_insert_storage σ I acc _ _).symm

theorem delegateTailProposalCountSlotAt_of_get? (hacc : σ.get? I.codeOwner = some acc) :
    delegateTailProposalCountSlotAt acc.storage I w = delegateTailProposalCountSlot σ I w := by
  unfold delegateTailProposalCountSlotAt delegateTailProposalCountSlot
  rw [delegateTailVoterVoteAt_afterSender hacc]

theorem delegateTailProposalCountAt_of_get? (hacc : σ.get? I.codeOwner = some acc) :
    delegateTailProposalCountAt acc.storage I w = delegateTailProposalCountWord σ I w := by
  unfold delegateTailProposalCountAt delegateTailProposalCountWord
  rw [delegateTailProposalCountSlotAt_of_get? hacc, delegateTailAfterSenderMap_eq hacc]
  exact (solcSlotWord_insert_storage σ I acc _ _).symm

theorem delegateTailFalseSuccessMap_eq (hacc : σ.get? I.codeOwner = some acc) :
    delegateTailFalseSuccessMap σ I w =
      σ.insert I.codeOwner { acc with storage := delegateTailFalseSuccessSlots acc.storage I w } := by
  have hword : delegateTailUpdatedVoterWeight σ I w =
      delegateTailUpdatedVoterWeightAt acc.storage I w := by
    unfold delegateTailUpdatedVoterWeight delegateTailUpdatedVoterWeightAt
    rw [delegateTailVoterWeightAt_afterSender hacc, delegateTailSenderWeightAt_afterSender hacc]
  unfold delegateTailFalseSuccessMap
  rw [hword, delegateTailAfterSenderMap_eq hacc, sstoreAccountMap_insert_storage]
  rfl

theorem delegateTailTrueSuccessMap_eq (hacc : σ.get? I.codeOwner = some acc) :
    delegateTailTrueSuccessMap σ I w =
      σ.insert I.codeOwner { acc with storage := delegateTailTrueSuccessSlots acc.storage I w } := by
  have hword : delegateTailUpdatedProposalCount σ I w =
      delegateTailUpdatedProposalCountAt acc.storage I w := by
    unfold delegateTailUpdatedProposalCount delegateTailUpdatedProposalCountAt
    rw [delegateTailProposalCountAt_of_get? hacc, delegateTailSenderWeightAt_afterSender hacc]
  unfold delegateTailTrueSuccessMap
  rw [hword, delegateTailAfterSenderMap_eq hacc, sstoreAccountMap_insert_storage,
    ← delegateTailProposalCountSlotAt_of_get? hacc]
  rfl

end Boundary

theorem ballotDelegateX_tailAfterDelegateWeightFrom1134 {σ σ₀ A I}
    {g : Sat256} {sel w : UInt256}
    (hcanon : w.toNat < EVM.addressModulus)
    (hdelegateWeight : delegateVoterWeightWord σ I w ≠ ⟨0⟩)
    (hreach : ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨1134⟩
      [delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨1174⟩
      [delegateVoterSlot w, delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, rd1134⟩ := hreach
  have hslot := delegateLoopVoterKeccakSlot w (delegateSourceWord I) hcanon
  have rd1160 := evm_run rd1134 with [
    jumpdest, push1 ⟨1⟩, push1 ⟨1⟩, push1 ⟨160⟩, shl, sub, dup3, and,
    push0, swap1, dup2,
    raw mstore 0 (delegateCurrentLoopMem I w)
      (UInt256.ofNat 3) (by decide) mem_cost (by
        change (UInt256.toByteArray (UInt256.land w solcAddrMask)).write 0
            (delegateCurrentLoopMem I w) 0 32 = delegateCurrentLoopMem I w
        rw [solcAddrMask_clean hcanon]
        unfold delegateCurrentLoopMem
        exact delegateLoopHashMem_writeKey w (delegateSourceWord I))
      (by decide) (by evm_ov),
    push1 ⟨1⟩, push1 ⟨32⟩, dup2, swap1,
    raw mstore 0 (delegateCurrentLoopMem I w)
      (UInt256.ofNat 3) (by decide) mem_cost (by
        unfold delegateCurrentLoopMem
        exact delegateLoopHashMem_writeBase w (delegateSourceWord I))
      (by decide) (by evm_ov),
    push1 ⟨64⟩, swap1, swap2,
    raw keccak256 0 (delegateVoterSlot w) (UInt256.ofNat 3)
      (by decide) mem_cost (by
        unfold delegateCurrentLoopMem
        exact hslot) (by decide) (by evm_ov) ]
  have rd1162 := evm_run rd1160 with [dup1]
  obtain ⟨_, _, rd1163₀⟩ := rd1162.sload (by decide) (by evm_ov)
  obtain ⟨_, _, rd1163⟩ : ∃ k C, RD ballotBytecode I g
      (initState σ σ₀ g A I) ⟨1163⟩
      [delegateVoterWeightWord σ I w, delegateVoterSlot w, ⟨1⟩, delegateSenderSlot I,
        w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty σ k C := by
    exact ⟨_, _, by
      unfold delegateCurrentLoopMem
      simpa [delegateVoterWeightWord, delegateVoterSlot, initState] using rd1163₀⟩
  have rd1167 := evm_run rd1163 with [swap1, swap2, gt, iszero]
  have hweightNat : 1 ≤ (delegateVoterWeightWord σ I w).toNat := by
    have hnz : (delegateVoterWeightWord σ I w).toNat ≠ 0 := by
      intro hzero
      apply hdelegateWeight
      apply u256_inj
      exact hzero
    omega
  have hgt : UInt256.gt (⟨1⟩ : UInt256) (delegateVoterWeightWord σ I w) = ⟨0⟩ :=
    Reasoning.Theory.ugt_zero (by
      change 1 ≤ (delegateVoterWeightWord σ I w).toNat
      exact hweightNat)
  have rd1167' := rd1167
  rw [hgt, show UInt256.isZero (⟨0⟩ : UInt256) = ⟨1⟩ from by decide] at rd1167'
  exact ⟨_, _, evm_run rd1167' with [push2 ⟨1174⟩, jumpiT (by decide) (by jump_dest)]⟩

theorem ballotDelegateX_tailDelegateWeightRevertFrom1134 {σ σ₀ A I}
    {g : Sat256} {sel w : UInt256}
    (hcanon : w.toNat < EVM.addressModulus)
    (hdelegateWeight : delegateVoterWeightWord σ I w = ⟨0⟩)
    (hreach : ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨1134⟩
      [delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev ballotBytecode g (initState σ σ₀ g A I) := by
  obtain ⟨_, _, rd1134⟩ := hreach
  have hslot := delegateLoopVoterKeccakSlot w (delegateSourceWord I) hcanon
  have rd1160 := evm_run rd1134 with [
    jumpdest, push1 ⟨1⟩, push1 ⟨1⟩, push1 ⟨160⟩, shl, sub, dup3, and,
    push0, swap1, dup2,
    raw mstore 0 (delegateCurrentLoopMem I w)
      (UInt256.ofNat 3) (by decide) mem_cost (by
        change (UInt256.toByteArray (UInt256.land w solcAddrMask)).write 0
            (delegateCurrentLoopMem I w) 0 32 = delegateCurrentLoopMem I w
        rw [solcAddrMask_clean hcanon]
        unfold delegateCurrentLoopMem
        exact delegateLoopHashMem_writeKey w (delegateSourceWord I))
      (by decide) (by evm_ov),
    push1 ⟨1⟩, push1 ⟨32⟩, dup2, swap1,
    raw mstore 0 (delegateCurrentLoopMem I w)
      (UInt256.ofNat 3) (by decide) mem_cost (by
        unfold delegateCurrentLoopMem
        exact delegateLoopHashMem_writeBase w (delegateSourceWord I))
      (by decide) (by evm_ov),
    push1 ⟨64⟩, swap1, swap2,
    raw keccak256 0 (delegateVoterSlot w) (UInt256.ofNat 3)
      (by decide) mem_cost (by
        unfold delegateCurrentLoopMem
        exact hslot) (by decide) (by evm_ov) ]
  have rd1162 := evm_run rd1160 with [dup1]
  obtain ⟨_, _, rd1163₀⟩ := rd1162.sload (by decide) (by evm_ov)
  obtain ⟨_, _, rd1163⟩ : ∃ k C, RD ballotBytecode I g
      (initState σ σ₀ g A I) ⟨1163⟩
      [delegateVoterWeightWord σ I w, delegateVoterSlot w, ⟨1⟩, delegateSenderSlot I,
        w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty σ k C := by
    exact ⟨_, _, by
      unfold delegateCurrentLoopMem
      simpa [delegateVoterWeightWord, delegateVoterSlot, initState] using rd1163₀⟩
  have rd1167 := evm_run rd1163 with [swap1, swap2, gt, iszero]
  have hgt : UInt256.gt (⟨1⟩ : UInt256) (delegateVoterWeightWord σ I w) = ⟨1⟩ := by
    rw [hdelegateWeight]
    decide
  have rd1167' := rd1167
  rw [hgt, show UInt256.isZero (⟨1⟩ : UInt256) = ⟨0⟩ from by decide] at rd1167'
  have rd1171 := evm_run rd1167' with [push2 ⟨1174⟩, jumpiNT (by decide)]
  exact rd1171.revertStub (by decide) (by decide) (by decide) (by evm_ov)

theorem ballotDelegateTailWeightRevertEquiv
    {σ σ₀ A I}
    {g : UInt256} {sel w : UInt256}
    (hcode : I.code = ballotBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : ((⟨#[0x5c, 0x19, 0xa9, 0x5c]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hsz36 : 36 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanonInit : (delegateToWord I).toNat < EVM.addressModulus)
    (hcanonTail : w.toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByte σ I = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hwhile :
      ExecStmt ballotConfig { contract := ballotContract, locals := delegateWithSenderStore I }
        (initState σ σ₀ (Sat256.ofUInt256 g) A I)
        (.while (.binary .ne (.storage (voterF (.var "to") "delegate")) zeroAddr)
          [ .assign .localVar { base := "to" } (.storage (voterF (.var "to") "delegate")),
            .require (.binary .ne (.var "to") sender) ])
        (.ok { contract := ballotContract, locals := delegateCurrentWithSenderStore I w }
          (initState σ σ₀ (Sat256.ofUInt256 g) A I)))
    (hdelegateWeight : delegateVoterWeightWord σ I w = ⟨0⟩)
    (hreach : ∃ k C, RD ballotBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨1134⟩
      [delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor ballotConfig ballotContract
      σ σ₀ g A I := by
  obtain ⟨acc, hacc⟩ := Option.ne_none_iff_exists'.1 hexists
  have hex := codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hd := ballotDispatch_delegate (cd := I.calldata) hsel
  have hdec := ballotDecode_delegate_ok (I := I) hsz36 hbig hcanonInit
  have hweightStele : delegateSenderWeightWord σ I ≠ ⟨0⟩ := by
    exact hweight
  have hvotedStele : delegateSenderVotedByte σ I = ⟨0⟩ := by
    exact hvoted
  have hdelegateWeightStele : delegateVoterWeightWord σ I w = ⟨0⟩ := by
    exact hdelegateWeight
  have hbody := ballotDelegateBodyReverts_tailDelegateWeight hex acc.storage I w
    (by simp only [initState]; exact hwv)
    (by simp [initState])
    hcanonInit
    (by rw [delegateSenderWeightAt_of_get? hacc]; exact hweight)
    (by rw [delegateSenderVotedByteAt_of_get? hacc]; exact hvoted)
    hnotself
    (by rw [setStorage_initState_self hacc]; exact hwhile)
    (by rw [delegateTailVoterWeightAt_of_get? hacc]; exact hdelegateWeight)
  rw [setStorage_initState_self hacc] at hbody
  exact (ballotDelegateX_tailDelegateWeightRevertFrom1134
      (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := Sat256.ofUInt256 g)
      (sel := sel) (w := w) hcanonTail hdelegateWeight hreach)
    |>.reEquivExecutionRevert hcode hd hdec hbody

theorem delegateLoopKeyMem_extract64_eq_delegateHashMem (old senderWord : UInt256) :
    (delegateLoopKeyMem old senderWord).extract 64 (delegateLoopKeyMem old senderWord).size =
      (delegateHashMem senderWord).extract 64 (delegateHashMem senderWord).size := by
  have hloop := delegateLoopKeyMem_read64 old senderWord
  rw [readWithPadding_eq_extract _ 64 (by rw [delegateLoopKeyMem_size])] at hloop
  have hhash := delegateHashMem_read64 senderWord
  rw [readWithPadding_eq_extract _ 64 (by rw [delegateHashMem_size])] at hhash
  rw [delegateLoopKeyMem_size, delegateHashMem_size]
  exact hloop.trans hhash.symm

set_option maxHeartbeats 4000000 in
theorem delegateHashMem_extract32_tail (senderWord : UInt256) :
    (delegateHashMem senderWord).extract 32 (delegateHashMem senderWord).size =
      UInt256.toByteArray (⟨1⟩ : UInt256) ++
        (delegateKeyMem senderWord).extract 64 (delegateKeyMem senderWord).size := by
  unfold delegateHashMem
  rw [write32_eq _ _ 32 (by rw [toByteArray_size]) (by rw [delegateKeyMem_size]; omega)]
  have hbaseFull :
      (UInt256.toByteArray (⟨1⟩ : UInt256)).extract 0 32 =
        UInt256.toByteArray (⟨1⟩ : UInt256) := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray (⟨1⟩ : UInt256)).size ≤ 32
      rw [toByteArray_size])
  rw [hbaseFull]
  have hprefixSize :
      ((delegateKeyMem senderWord).extract 0 32).size = 32 := by
    rw [ByteArray.size_extract, delegateKeyMem_size]
    omega
  let B :=
    UInt256.toByteArray (⟨1⟩ : UInt256) ++
      (delegateKeyMem senderWord).extract (32 + 32) (delegateKeyMem senderWord).size
  rw [ByteArray.append_assoc]
  rw [extract_append_right_window ((delegateKeyMem senderWord).extract 0 32)
    B
    32
    (((delegateKeyMem senderWord).extract 0 32) ++
      B).size
    (by rw [hprefixSize])]
  rw [hprefixSize]
  have hend :
      (((delegateKeyMem senderWord).extract 0 32 ++ B).size - 32) = B.size := by
    rw [ByteArray.size_append, hprefixSize]
    omega
  rw [hend]
  exact byteArray_extract_self B

set_option maxHeartbeats 4000000 in
theorem delegateLoopHashMem_extract32_eq_delegateHashMem (old senderWord : UInt256) :
    (delegateLoopHashMem old senderWord).extract 32 (delegateLoopHashMem old senderWord).size =
      (delegateHashMem senderWord).extract 32 (delegateHashMem senderWord).size := by
  unfold delegateLoopHashMem
  rw [write32_eq _ _ 32 (by rw [toByteArray_size])
      (by rw [delegateLoopKeyMem_size]; omega)]
  have hbaseFull :
      (UInt256.toByteArray (⟨1⟩ : UInt256)).extract 0 32 =
        UInt256.toByteArray (⟨1⟩ : UInt256) := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray (⟨1⟩ : UInt256)).size ≤ 32
      rw [toByteArray_size])
  rw [hbaseFull]
  have hprefixSize : ((delegateLoopKeyMem old senderWord).extract 0 32).size = 32 := by
    rw [ByteArray.size_extract, delegateLoopKeyMem_size]
    omega
  let B :=
    UInt256.toByteArray (⟨1⟩ : UInt256) ++
      (delegateLoopKeyMem old senderWord).extract (32 + 32)
        (delegateLoopKeyMem old senderWord).size
  rw [ByteArray.append_assoc]
  rw [extract_append_right_window ((delegateLoopKeyMem old senderWord).extract 0 32)
    B
    32
    (((delegateLoopKeyMem old senderWord).extract 0 32) ++
      B).size
    (by rw [hprefixSize])]
  rw [hprefixSize]
  have hend :
      (((delegateLoopKeyMem old senderWord).extract 0 32 ++ B).size - 32) = B.size := by
    rw [ByteArray.size_append, hprefixSize]
    omega
  rw [hend]
  rw [show 32 - 32 = 0 by omega]
  rw [byteArray_extract_self B]
  dsimp [B]
  rw [delegateLoopKeyMem_extract64_eq_delegateHashMem old senderWord]
  have hhash64 :
      (delegateHashMem senderWord).extract 64 (delegateHashMem senderWord).size =
        (delegateKeyMem senderWord).extract 64 (delegateKeyMem senderWord).size := by
    have hhash := delegateHashMem_read64 senderWord
    rw [readWithPadding_eq_extract _ 64 (by rw [delegateHashMem_size])] at hhash
    have hkey := delegateKeyMem_read64 senderWord
    rw [readWithPadding_eq_extract _ 64 (by rw [delegateKeyMem_size])] at hkey
    rw [delegateHashMem_size, delegateKeyMem_size]
    exact hhash.trans hkey.symm
  rw [hhash64]
  exact (delegateHashMem_extract32_tail senderWord).symm

theorem delegateLoopHashMem_writeKey_of_old (old w senderWord : UInt256) :
    (UInt256.toByteArray w).write 0 (delegateLoopHashMem old senderWord) 0 32 =
      delegateLoopKeyMem w senderWord := by
  rw [write32_eq _ _ 0 (by rw [toByteArray_size])
      (by rw [delegateLoopHashMem_size]; omega)]
  have hempty : (delegateLoopHashMem old senderWord).extract 0 0 = ByteArray.empty := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_empty_of_le (by omega)
  have hwFull : (UInt256.toByteArray w).extract 0 32 = UInt256.toByteArray w := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray w).size ≤ 32
      rw [toByteArray_size])
  rw [hempty, ByteArray.empty_append, hwFull]
  rw [show 0 + 32 = 32 from rfl, delegateLoopHashMem_size]
  rw [show (delegateLoopHashMem old senderWord).extract 32 96 =
      (delegateLoopHashMem old senderWord).extract 32
        (delegateLoopHashMem old senderWord).size by rw [delegateLoopHashMem_size]]
  rw [delegateLoopHashMem_extract32_eq_delegateHashMem old senderWord]
  unfold delegateLoopKeyMem
  rw [write32_eq _ _ 0 (by rw [toByteArray_size])
      (by rw [delegateHashMem_size]; omega)]
  have hbaseEmpty : (delegateHashMem senderWord).extract 0 0 = ByteArray.empty := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_empty_of_le (by omega)
  rw [hbaseEmpty, ByteArray.empty_append, hwFull, show 0 + 32 = 32 from rfl]

theorem delegateCurrentLoopMem_writeKey (I : ExecutionEnv) (old w : UInt256)
    (hcanon : w.toNat < EVM.addressModulus) :
    (UInt256.toByteArray (UInt256.land w solcAddrMask)).write 0
        (delegateCurrentLoopMem I old) 0 32 =
      delegateLoopKeyMem w (delegateSourceWord I) := by
  rw [solcAddrMask_clean hcanon]
  unfold delegateCurrentLoopMem
  exact delegateLoopHashMem_writeKey_of_old old w (delegateSourceWord I)

theorem delegateCurrentLoopMem_writeKey_leftMask (I : ExecutionEnv) (old w : UInt256)
    (hcanon : w.toNat < EVM.addressModulus) :
    (UInt256.toByteArray (UInt256.land solcAddrMask w)).write 0
        (delegateCurrentLoopMem I old) 0 32 =
      delegateLoopKeyMem w (delegateSourceWord I) := by
  rw [u256_land_comm solcAddrMask w]
  exact delegateCurrentLoopMem_writeKey I old w hcanon

theorem delegateCurrentLoopMem_writeBase_afterKey (I : ExecutionEnv) (old w : UInt256)
    (hcanon : w.toNat < EVM.addressModulus) :
    (UInt256.toByteArray (⟨1⟩ : UInt256)).write 0
        ((UInt256.toByteArray (UInt256.land w solcAddrMask)).write 0
          (delegateCurrentLoopMem I old) 0 32)
        32 32 =
      delegateCurrentLoopMem I w := by
  rw [delegateCurrentLoopMem_writeKey I old w hcanon]
  unfold delegateCurrentLoopMem delegateLoopHashMem
  rfl

set_option maxHeartbeats 4000000 in
theorem ballotDelegateX_loopExitFrom972Current {σ σ₀ A I} {g : Sat256}
    {sel old w : UInt256}
    (hcanon : w.toNat < EVM.addressModulus)
    (hdelegate : delegateVoterDelegateWord σ I w = ⟨0⟩)
    (hreach : ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨972⟩
      [delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I old) (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨1134⟩
      [delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, rd972⟩ := hreach
  have rd987 := evm_run rd972 with [
    jumpdest, push1 ⟨1⟩, push1 ⟨1⟩, push1 ⟨160⟩, shl, sub, dup3, dup2, and,
    push0, swap1, dup2 ]
  have rd995 := evm_run rd987 with [
    raw mstore 0 (delegateLoopKeyMem w (delegateSourceWord I))
      (UInt256.ofNat 3) (by decide) mem_cost (by
        exact delegateCurrentLoopMem_writeKey_leftMask I old w hcanon)
      (by decide) (by evm_ov),
    push1 ⟨1⟩, push1 ⟨32⟩, dup2, swap1,
    raw mstore 0 (delegateCurrentLoopMem I w)
      (UInt256.ofNat 3) (by decide) mem_cost (by
        unfold delegateCurrentLoopMem delegateLoopHashMem
        rfl)
      (by decide) (by evm_ov),
    push1 ⟨64⟩, swap1, swap2,
    raw keccak256 0 (delegateVoterSlot w) (UInt256.ofNat 3)
      (by decide) mem_cost
      (by
        unfold delegateCurrentLoopMem
        exact delegateLoopVoterKeccakSlot w (delegateSourceWord I) hcanon)
      (by decide) (by evm_ov),
    add ]
  obtain ⟨_, _, rd1002₀⟩ := rd995.sload (by decide) (by evm_ov)
  obtain ⟨_, _, rd1002⟩ : ∃ k C, RD ballotBytecode I g
      (initState σ σ₀ g A I) ⟨1002⟩
      [delegateVoterPackedWord σ I w, solcAddrMask, delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty σ k C := by
    exact ⟨_, _, by
      unfold delegateCurrentLoopMem
      simpa [delegateVoterPackedWord, delegateVoterPackedSlot, solcAddrMask, initState,
        u256_add_comm] using rd1002₀⟩
  have rd1005 := evm_run rd1002 with [push2 ⟨256⟩, swap1]
  have rd1006 := RD.div rd1005 (by native_decide) (by norm_num)
  have rd1008 := evm_run rd1006 with [and, iszero]
  have hzero :
      UInt256.isZero
          (UInt256.land (UInt256.div (delegateVoterPackedWord σ I w) ⟨256⟩) solcAddrMask) =
        ⟨1⟩ := by
    change UInt256.isZero (delegateVoterDelegateWord σ I w) = ⟨1⟩
    rw [hdelegate]
    decide
  have rd1008' := rd1008
  rw [hzero] at rd1008'
  exact ⟨_, _, evm_run rd1008' with [push2 ⟨1134⟩, jumpiT (by decide) (by jump_dest)]⟩

set_option maxHeartbeats 4000000 in
theorem ballotDelegateX_loopContinueFrom972Current {σ σ₀ A I} {g : Sat256}
    {sel old w : UInt256}
    (hcanon : w.toNat < EVM.addressModulus)
    (hnext : delegateVoterDelegateWord σ I w ≠ ⟨0⟩)
    (hnotSender : delegateVoterDelegateWord σ I w ≠ delegateSourceWord I)
    (hreach : ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨972⟩
      [delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I old) (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨972⟩
      [delegateSenderSlot I, delegateVoterDelegateWord σ I w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, rd972⟩ := hreach
  have rd987 := evm_run rd972 with [
    jumpdest, push1 ⟨1⟩, push1 ⟨1⟩, push1 ⟨160⟩, shl, sub, dup3, dup2, and,
    push0, swap1, dup2 ]
  have rd995 := evm_run rd987 with [
    raw mstore 0 (delegateLoopKeyMem w (delegateSourceWord I))
      (UInt256.ofNat 3) (by decide) mem_cost (by
        exact delegateCurrentLoopMem_writeKey_leftMask I old w hcanon)
      (by decide) (by evm_ov),
    push1 ⟨1⟩, push1 ⟨32⟩, dup2, swap1,
    raw mstore 0 (delegateCurrentLoopMem I w)
      (UInt256.ofNat 3) (by decide) mem_cost (by
        unfold delegateCurrentLoopMem delegateLoopHashMem
        rfl)
      (by decide) (by evm_ov),
    push1 ⟨64⟩, swap1, swap2,
    raw keccak256 0 (delegateVoterSlot w) (UInt256.ofNat 3)
      (by decide) mem_cost
      (by
        unfold delegateCurrentLoopMem
        exact delegateLoopVoterKeccakSlot w (delegateSourceWord I) hcanon)
      (by decide) (by evm_ov),
    add ]
  obtain ⟨_, _, rd1002₀⟩ := rd995.sload (by decide) (by evm_ov)
  obtain ⟨_, _, rd1002⟩ : ∃ k C, RD ballotBytecode I g
      (initState σ σ₀ g A I) ⟨1002⟩
      [delegateVoterPackedWord σ I w, solcAddrMask, delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty σ k C := by
    exact ⟨_, _, by
      unfold delegateCurrentLoopMem
      simpa [delegateVoterPackedWord, delegateVoterPackedSlot, solcAddrMask, initState,
        u256_add_comm] using rd1002₀⟩
  have rd1005 := evm_run rd1002 with [push2 ⟨256⟩, swap1]
  have rd1006 := RD.div rd1005 (by native_decide) (by norm_num)
  have rd1008 := evm_run rd1006 with [and, iszero]
  have hnonzero :
      UInt256.isZero
          (UInt256.land (UInt256.div (delegateVoterPackedWord σ I w) ⟨256⟩) solcAddrMask) =
        ⟨0⟩ := by
    change UInt256.isZero (delegateVoterDelegateWord σ I w) = ⟨0⟩
    exact isZero_eq_zero_of_ne hnext
  have rd1008' := rd1008
  rw [hnonzero] at rd1008'
  have rd1013 := evm_run rd1008' with [push2 ⟨1134⟩, jumpiNT (by decide)]
  have rd1041 := evm_run rd1013 with [
    push1 ⟨1⟩, push1 ⟨1⟩, push1 ⟨160⟩, shl, sub, swap2, dup3, and,
    push0, swap1, dup2,
    raw mstore 0 (delegateCurrentLoopMem I w)
      (UInt256.ofNat 3) (by decide) mem_cost (by
        change (UInt256.toByteArray (UInt256.land solcAddrMask w)).write 0
            (delegateCurrentLoopMem I w) 0 32 = delegateCurrentLoopMem I w
        rw [u256_land_comm solcAddrMask w]
        rw [solcAddrMask_clean hcanon]
        unfold delegateCurrentLoopMem
        exact delegateLoopHashMem_writeKey w (delegateSourceWord I))
      (by decide) (by evm_ov),
    push1 ⟨1⟩, push1 ⟨32⟩, dup2, swap1,
    raw mstore 0 (delegateCurrentLoopMem I w)
      (UInt256.ofNat 3) (by decide) mem_cost (by
        unfold delegateCurrentLoopMem
        exact delegateLoopHashMem_writeBase w (delegateSourceWord I))
      (by decide) (by evm_ov),
    push1 ⟨64⟩, swap1, swap2,
    raw keccak256 0 (delegateVoterSlot w) (UInt256.ofNat 3)
      (by decide) mem_cost
      (by
        unfold delegateCurrentLoopMem
        exact delegateLoopVoterKeccakSlot w (delegateSourceWord I) hcanon)
      (by decide) (by evm_ov),
    add ]
  obtain ⟨_, _, rd1042₀⟩ := rd1041.sload (by decide) (by evm_ov)
  obtain ⟨_, _, rd1042⟩ : ∃ k C, RD ballotBytecode I g
      (initState σ σ₀ g A I) ⟨1042⟩
      [delegateVoterPackedWord σ I w, delegateSenderSlot I, solcAddrMask, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty σ k C := by
    exact ⟨_, _, by
      unfold delegateCurrentLoopMem
      simpa [delegateVoterPackedWord, delegateVoterPackedSlot, initState, u256_add_comm]
        using rd1042₀⟩
  have rd1045 := evm_run rd1042 with [push2 ⟨256⟩, swap1]
  have rd1046 := RD.div rd1045 (by native_decide) (by norm_num)
  have rd1054 := evm_run rd1046 with [swap1, swap2, and, swap1, caller, dup3, sub]
  have hdiff :
      UInt256.sub
          (UInt256.land solcAddrMask (UInt256.div (delegateVoterPackedWord σ I w) ⟨256⟩))
          (UInt256.ofNat I.source.val) ≠ ⟨0⟩ := by
    rw [u256_land_comm solcAddrMask (UInt256.div (delegateVoterPackedWord σ I w) ⟨256⟩)]
    change UInt256.sub (delegateVoterDelegateWord σ I w) (delegateSourceWord I) ≠ ⟨0⟩
    exact u256_sub_ne_zero_of_ne hnotSender
  have rd972next := evm_run rd1054 with [
    push2 ⟨1129⟩, jumpiT hdiff (by jump_dest),
    jumpdest, push2 ⟨972⟩, jump (by jump_dest) ]
  exact ⟨_, _, by
    simpa [delegateVoterDelegateWord,
      u256_land_comm solcAddrMask (UInt256.div (delegateVoterPackedWord σ I w) ⟨256⟩)]
      using rd972next⟩

set_option maxHeartbeats 4000000 in
theorem ballotDelegateX_loopSenderRevertTailFrom972Current {σ σ₀ A I}
    {g : Sat256} {sel old w : UInt256}
    (hcanon : w.toNat < EVM.addressModulus)
    (hnext : delegateVoterDelegateWord σ I w ≠ ⟨0⟩)
    (hcycle : delegateVoterDelegateWord σ I w = delegateSourceWord I)
    (hreach : ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨972⟩
      [delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I old) (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ R k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨1058⟩ R
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty σ k C ∧
      R.length + 4 ≤ 1024 := by
  obtain ⟨_, _, rd972⟩ := hreach
  have rd987 := evm_run rd972 with [
    jumpdest, push1 ⟨1⟩, push1 ⟨1⟩, push1 ⟨160⟩, shl, sub, dup3, dup2, and,
    push0, swap1, dup2 ]
  have rd995 := evm_run rd987 with [
    raw mstore 0 (delegateLoopKeyMem w (delegateSourceWord I))
      (UInt256.ofNat 3) (by decide) mem_cost (by
        exact delegateCurrentLoopMem_writeKey_leftMask I old w hcanon)
      (by decide) (by evm_ov),
    push1 ⟨1⟩, push1 ⟨32⟩, dup2, swap1,
    raw mstore 0 (delegateCurrentLoopMem I w)
      (UInt256.ofNat 3) (by decide) mem_cost (by
        unfold delegateCurrentLoopMem delegateLoopHashMem
        rfl)
      (by decide) (by evm_ov),
    push1 ⟨64⟩, swap1, swap2,
    raw keccak256 0 (delegateVoterSlot w) (UInt256.ofNat 3)
      (by decide) mem_cost
      (by
        unfold delegateCurrentLoopMem
        exact delegateLoopVoterKeccakSlot w (delegateSourceWord I) hcanon)
      (by decide) (by evm_ov),
    add ]
  obtain ⟨_, _, rd1002₀⟩ := rd995.sload (by decide) (by evm_ov)
  obtain ⟨_, _, rd1002⟩ : ∃ k C, RD ballotBytecode I g
      (initState σ σ₀ g A I) ⟨1002⟩
      [delegateVoterPackedWord σ I w, solcAddrMask, delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty σ k C := by
    exact ⟨_, _, by
      unfold delegateCurrentLoopMem
      simpa [delegateVoterPackedWord, delegateVoterPackedSlot, solcAddrMask, initState,
        u256_add_comm] using rd1002₀⟩
  have rd1005 := evm_run rd1002 with [push2 ⟨256⟩, swap1]
  have rd1006 := RD.div rd1005 (by native_decide) (by norm_num)
  have rd1008 := evm_run rd1006 with [and, iszero]
  have hnonzero :
      UInt256.isZero
          (UInt256.land (UInt256.div (delegateVoterPackedWord σ I w) ⟨256⟩) solcAddrMask) =
        ⟨0⟩ := by
    change UInt256.isZero (delegateVoterDelegateWord σ I w) = ⟨0⟩
    exact isZero_eq_zero_of_ne hnext
  have rd1008' := rd1008
  rw [hnonzero] at rd1008'
  have rd1013 := evm_run rd1008' with [push2 ⟨1134⟩, jumpiNT (by decide)]
  have rd1041 := evm_run rd1013 with [
    push1 ⟨1⟩, push1 ⟨1⟩, push1 ⟨160⟩, shl, sub, swap2, dup3, and,
    push0, swap1, dup2,
    raw mstore 0 (delegateCurrentLoopMem I w)
      (UInt256.ofNat 3) (by decide) mem_cost (by
        change (UInt256.toByteArray (UInt256.land solcAddrMask w)).write 0
            (delegateCurrentLoopMem I w) 0 32 = delegateCurrentLoopMem I w
        rw [u256_land_comm solcAddrMask w]
        rw [solcAddrMask_clean hcanon]
        unfold delegateCurrentLoopMem
        exact delegateLoopHashMem_writeKey w (delegateSourceWord I))
      (by decide) (by evm_ov),
    push1 ⟨1⟩, push1 ⟨32⟩, dup2, swap1,
    raw mstore 0 (delegateCurrentLoopMem I w)
      (UInt256.ofNat 3) (by decide) mem_cost (by
        unfold delegateCurrentLoopMem
        exact delegateLoopHashMem_writeBase w (delegateSourceWord I))
      (by decide) (by evm_ov),
    push1 ⟨64⟩, swap1, swap2,
    raw keccak256 0 (delegateVoterSlot w) (UInt256.ofNat 3)
      (by decide) mem_cost
      (by
        unfold delegateCurrentLoopMem
        exact delegateLoopVoterKeccakSlot w (delegateSourceWord I) hcanon)
      (by decide) (by evm_ov),
    add ]
  obtain ⟨_, _, rd1042₀⟩ := rd1041.sload (by decide) (by evm_ov)
  obtain ⟨_, _, rd1042⟩ : ∃ k C, RD ballotBytecode I g
      (initState σ σ₀ g A I) ⟨1042⟩
      [delegateVoterPackedWord σ I w, delegateSenderSlot I, solcAddrMask, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty σ k C := by
    exact ⟨_, _, by
      unfold delegateCurrentLoopMem
      simpa [delegateVoterPackedWord, delegateVoterPackedSlot, initState, u256_add_comm]
        using rd1042₀⟩
  have rd1045 := evm_run rd1042 with [push2 ⟨256⟩, swap1]
  have rd1046 := RD.div rd1045 (by native_decide) (by norm_num)
  have rd1054 := evm_run rd1046 with [swap1, swap2, and, swap1, caller, dup3, sub]
  have hdiff :
      UInt256.sub
          (UInt256.land solcAddrMask (UInt256.div (delegateVoterPackedWord σ I w) ⟨256⟩))
          (UInt256.ofNat I.source.val) = ⟨0⟩ := by
    rw [u256_land_comm solcAddrMask (UInt256.div (delegateVoterPackedWord σ I w) ⟨256⟩)]
    change UInt256.sub (delegateVoterDelegateWord σ I w) (delegateSourceWord I) = ⟨0⟩
    rw [hcycle]
    exact u256_sub_self (delegateSourceWord I)
  have rd1054' := rd1054
  rw [hdiff] at rd1054'
  have rd1058 := evm_run rd1054' with [push2 ⟨1129⟩, jumpiNT (by decide)]
  exact ⟨_, _, _, rd1058, by simp⟩

theorem ballotDelegateX_loopSenderRevertFrom972Current {σ σ₀ A I}
    {g : Sat256} {sel old w : UInt256}
    (hcanon : w.toNat < EVM.addressModulus)
    (hnext : delegateVoterDelegateWord σ I w ≠ ⟨0⟩)
    (hcycle : delegateVoterDelegateWord σ I w = delegateSourceWord I)
    (hreach : ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨972⟩
      [delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I old) (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev ballotBytecode g (initState σ σ₀ g A I) := by
  obtain ⟨R, k, C, rd1058, hov⟩ :=
    ballotDelegateX_loopSenderRevertTailFrom972Current
      (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g) (sel := sel)
      (old := old) (w := w) hcanon hnext hcycle hreach
  exact ballotDelegateX_loopFoundRevert1058 (sel := sel) (w := w) rd1058 hov

theorem ballotDelegateX_tailAfterSenderPackedStoreFrom1134 {σ σ₀ A I}
    {g : Sat256} {sel w : UInt256}
    (hcanon : w.toNat < EVM.addressModulus)
    (hdelegateWeight : delegateVoterWeightWord σ I w ≠ ⟨0⟩)
    (hreach : ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨1134⟩
      [delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty σ k C) :
    (I.perm = true ∧ ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨1211⟩
      [⟨1⟩, delegateVoterSlot w, delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty
      (delegateTailAfterSenderMap σ I w) k C)
    ∨ (I.perm = false ∧ RDstatic ballotBytecode g (initState σ σ₀ g A I)) := by
  obtain ⟨_, _, rd1174⟩ :=
    ballotDelegateX_tailAfterDelegateWeightFrom1134
      (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g) (sel := sel) (w := w)
      hcanon hdelegateWeight hreach
  have rd1181 := evm_run rd1174 with [jumpdest, push1 ⟨1⟩, dup3, dup2, add, dup1]
  obtain ⟨_, _, rd1182₀⟩ := rd1181.sload (by decide) (by evm_ov)
  obtain ⟨_, _, rd1182⟩ : ∃ k C, RD ballotBytecode I g
      (initState σ σ₀ g A I) ⟨1182⟩
      [delegateSenderPackedWord σ I, delegateSenderPackedSlot I, ⟨1⟩,
        delegateVoterSlot w, delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty σ k C := by
    exact ⟨_, _, by
      simpa [delegateSenderPackedWord, delegateSenderPackedSlot, initState, u256_add_comm]
        using rd1182₀⟩
  have rd1205 := evm_run rd1182 with [
    push1 ⟨1⟩, push1 ⟨1⟩, push1 ⟨168⟩, shl, sub, not, and,
    push2 ⟨256⟩, push1 ⟨1⟩, push1 ⟨1⟩, push1 ⟨160⟩, shl, sub, dup8, and, mul ]
  have rd1207 := RD.or rd1205 (by decide) (by evm_ov)
  have rd1208 := evm_run rd1207 with [dup3]
  have rd1209 := RD.or rd1208 (by decide) (by evm_ov)
  have rd1210 := evm_run rd1209 with [swap1]
  by_cases hp : I.perm = true
  swap
  · have hpf : I.perm = false := by simpa using hp
    exact Or.inr ⟨hpf, rd1210.sstoreStatic hpf (by decide) (by evm_ov)⟩
  obtain ⟨_, _, rd1211⟩ := rd1210.sstore hp (by decide) (by evm_ov)
  refine Or.inl ⟨hp, ?_⟩
  exact ⟨_, _, by
    simpa [delegateTailAfterSenderMap, delegateTailSenderPackedStoreWord,
      delegateSenderPackedWord, delegateSenderPackedSlot, initState] using rd1211⟩

theorem ballotDelegateX_tailDelegateNotVotedBranchFrom1211 {σ σ₀ A I}
    {g : Sat256} {sel w : UInt256}
    (hdelegateNotVoted :
      delegateVoterVotedByte (delegateTailAfterSenderMap σ I w) I w = ⟨0⟩)
    (hreach : ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨1211⟩
      [⟨1⟩, delegateVoterSlot w, delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty
      (delegateTailAfterSenderMap σ I w) k C) :
    ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨1285⟩
      [delegateVoterSlot w, delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty
      (delegateTailAfterSenderMap σ I w) k C := by
  obtain ⟨_, _, rd1211⟩ := hreach
  have rd1213 := evm_run rd1211 with [dup2, add]
  obtain ⟨_, _, rd1214₀⟩ := rd1213.sload (by decide) (by evm_ov)
  obtain ⟨_, _, rd1214⟩ : ∃ k C, RD ballotBytecode I g
      (initState σ σ₀ g A I) ⟨1214⟩
      [delegateVoterPackedWord (delegateTailAfterSenderMap σ I w) I w,
        delegateVoterSlot w, delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty
      (delegateTailAfterSenderMap σ I w) k C := by
    exact ⟨_, _, by
      simpa [delegateVoterPackedWord, delegateVoterPackedSlot] using rd1214₀⟩
  have rd1218 := evm_run rd1214 with [push1 ⟨255⟩, and, iszero]
  have hzero :
      UInt256.isZero
          (UInt256.land ⟨255⟩ (delegateVoterPackedWord (delegateTailAfterSenderMap σ I w) I w)) =
        ⟨1⟩ := by
    change UInt256.isZero (delegateVoterVotedByte (delegateTailAfterSenderMap σ I w) I w) =
      ⟨1⟩
    rw [hdelegateNotVoted]
    decide
  have rd1218' := rd1218
  rw [hzero] at rd1218'
  exact ⟨_, _, evm_run rd1218' with [push2 ⟨1285⟩, jumpiT (by decide) (by jump_dest)]⟩

theorem ballotDelegateX_tailDelegateVotedBranchFrom1211 {σ σ₀ A I}
    {g : Sat256} {sel w : UInt256}
    (hdelegateVoted :
      delegateVoterVotedByte (delegateTailAfterSenderMap σ I w) I w ≠ ⟨0⟩)
    (hreach : ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨1211⟩
      [⟨1⟩, delegateVoterSlot w, delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty
      (delegateTailAfterSenderMap σ I w) k C) :
    ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨1222⟩
      [delegateVoterSlot w, delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty
      (delegateTailAfterSenderMap σ I w) k C := by
  obtain ⟨_, _, rd1211⟩ := hreach
  have rd1213 := evm_run rd1211 with [dup2, add]
  obtain ⟨_, _, rd1214₀⟩ := rd1213.sload (by decide) (by evm_ov)
  obtain ⟨_, _, rd1214⟩ : ∃ k C, RD ballotBytecode I g
      (initState σ σ₀ g A I) ⟨1214⟩
      [delegateVoterPackedWord (delegateTailAfterSenderMap σ I w) I w,
        delegateVoterSlot w, delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty
      (delegateTailAfterSenderMap σ I w) k C := by
    exact ⟨_, _, by
      simpa [delegateVoterPackedWord, delegateVoterPackedSlot] using rd1214₀⟩
  have rd1218 := evm_run rd1214 with [push1 ⟨255⟩, and, iszero]
  have hzero :
      UInt256.isZero
          (UInt256.land ⟨255⟩ (delegateVoterPackedWord (delegateTailAfterSenderMap σ I w) I w)) =
        ⟨0⟩ := by
    change UInt256.isZero (delegateVoterVotedByte (delegateTailAfterSenderMap σ I w) I w) =
      ⟨0⟩
    exact isZero_eq_zero_of_ne hdelegateVoted
  have rd1218' := rd1218
  rw [hzero] at rd1218'
  exact ⟨_, _, evm_run rd1218' with [push2 ⟨1285⟩, jumpiNT (by decide)]⟩

theorem ballotDelegateX_tailNotVotedToCheckedAddFrom1211 {σ σ₀ A I}
    {g : Sat256} {sel w : UInt256}
    (hdelegateNotVoted :
      delegateVoterVotedByte (delegateTailAfterSenderMap σ I w) I w = ⟨0⟩)
    (hreach : ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨1211⟩
      [⟨1⟩, delegateVoterSlot w, delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty
      (delegateTailAfterSenderMap σ I w) k C) :
    ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨1835⟩
      [delegateVoterWeightWord (delegateTailAfterSenderMap σ I w) I w,
        delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I, ⟨1304⟩, ⟨0⟩,
        delegateVoterSlot w, delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I,
        delegateVoterSlot w, delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty
      (delegateTailAfterSenderMap σ I w) k C := by
  obtain ⟨_, _, rd1285⟩ := ballotDelegateX_tailDelegateNotVotedBranchFrom1211
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
    (g := g) (sel := sel) (w := w) hdelegateNotVoted hreach
  have rd1287 := evm_run rd1285 with [jumpdest, dup2]
  obtain ⟨_, _, rd1288₀⟩ := rd1287.sload (by decide) (by evm_ov)
  obtain ⟨_, _, rd1288⟩ : ∃ k C, RD ballotBytecode I g
      (initState σ σ₀ g A I) ⟨1288⟩
      [delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I,
        delegateVoterSlot w, delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty
      (delegateTailAfterSenderMap σ I w) k C := by
    exact ⟨_, _, by simpa [delegateSenderWeightWord, initState] using rd1288₀⟩
  have rd1289 := evm_run rd1288 with [dup2]
  obtain ⟨_, _, rd1290₀⟩ := rd1289.sload (by decide) (by evm_ov)
  obtain ⟨_, _, rd1290⟩ : ∃ k C, RD ballotBytecode I g
      (initState σ σ₀ g A I) ⟨1290⟩
      [delegateVoterWeightWord (delegateTailAfterSenderMap σ I w) I w,
        delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I,
        delegateVoterSlot w, delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty
      (delegateTailAfterSenderMap σ I w) k C := by
    exact ⟨_, _, by simpa [delegateVoterWeightWord, initState] using rd1290₀⟩
  exact ⟨_, _, evm_run rd1290 with [
    dup3, swap1, push0, swap1, push2 ⟨1304⟩, swap1, dup5, swap1, push2 ⟨1835⟩,
    jump (by jump_dest) ]⟩

theorem ballotDelegateX_tailNotVotedAfterCheckedAddFrom1211 {σ σ₀ A I}
    {g : Sat256} {sel w : UInt256}
    (hdelegateNotVoted :
      delegateVoterVotedByte (delegateTailAfterSenderMap σ I w) I w = ⟨0⟩)
    (hfit :
      (delegateVoterWeightWord (delegateTailAfterSenderMap σ I w) I w).toNat +
          (delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I).toNat <
        UInt256.size)
    (hreach : ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨1211⟩
      [⟨1⟩, delegateVoterSlot w, delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty
      (delegateTailAfterSenderMap σ I w) k C) :
    ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨1304⟩
      [delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I +
          delegateVoterWeightWord (delegateTailAfterSenderMap σ I w) I w,
        ⟨0⟩, delegateVoterSlot w,
        delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I,
        delegateVoterSlot w, delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty
      (delegateTailAfterSenderMap σ I w) k C := by
  obtain ⟨_, _, rd1835⟩ := ballotDelegateX_tailNotVotedToCheckedAddFrom1211
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
    (g := g) (sel := sel) (w := w) hdelegateNotVoted hreach
  let target := delegateVoterWeightWord (delegateTailAfterSenderMap σ I w) I w
  let addend := delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I
  have rd1842 := evm_run rd1835 with [jumpdest, dup1, dup3, add, dup1, dup3, gt, iszero]
  have hsumNat : (addend + target).toNat = addend.toNat + target.toNat := by
    rw [uadd_toNat]
    exact Nat.mod_eq_of_lt (by simpa [target, addend, Nat.add_comm] using hfit)
  have hgt : UInt256.gt target (addend + target) = ⟨0⟩ :=
    Reasoning.Theory.ugt_zero (by rw [hsumNat]; omega)
  have rd1842' := rd1842
  rw [show delegateVoterWeightWord (delegateTailAfterSenderMap σ I w) I w = target from rfl,
      show delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I = addend from rfl,
      hgt, show UInt256.isZero (⟨0⟩ : UInt256) = ⟨1⟩ from by decide] at rd1842'
  have rd1866 := evm_run rd1842' with [push2 ⟨1866⟩, jumpiT (by decide) (by jump_dest)]
  have rd1304 := evm_run rd1866 with [jumpdest, swap3, swap2, pop, pop, jump (by jump_dest)]
  exact ⟨_, _, by simpa [target, addend] using rd1304⟩

theorem ballotDelegateX_tailNotVotedSuccessFrom1211 {σ σ₀ A I}
    {g : Sat256} {sel w : UInt256}
    (hperm : I.perm = true)
    (hdelegateNotVoted :
      delegateVoterVotedByte (delegateTailAfterSenderMap σ I w) I w = ⟨0⟩)
    (hfit :
      (delegateVoterWeightWord (delegateTailAfterSenderMap σ I w) I w).toNat +
          (delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I).toNat <
        UInt256.size)
    (hreach : ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨1211⟩
      [⟨1⟩, delegateVoterSlot w, delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty
      (delegateTailAfterSenderMap σ I w) k C) :
    RDret ballotBytecode g (initState σ σ₀ g A I)
      (delegateTailFalseSuccessMap σ I w) ByteArray.empty := by
  obtain ⟨_, _, rd1304⟩ := ballotDelegateX_tailNotVotedAfterCheckedAddFrom1211
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
    (g := g) (sel := sel) (w := w) hdelegateNotVoted hfit hreach
  have rd1307 := evm_run rd1304 with [jumpdest, swap1, swap2]
  obtain ⟨_, _, rd1308⟩ := rd1307.sstore hperm (by decide) (by evm_ov)
  have rd156 := evm_run rd1308 with [
    pop, pop, jumpdest, pop, pop, pop, jump (by jump_dest), jumpdest ]
  have hsum :
      delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I +
          delegateVoterWeightWord (delegateTailAfterSenderMap σ I w) I w =
        delegateTailUpdatedVoterWeight σ I w := by
    unfold delegateTailUpdatedVoterWeight
    exact u256_add_comm _ _
  exact by
    simpa [delegateTailFalseSuccessMap, hsum] using
      rd156.stop (by decide) (by evm_ov)

theorem ballotDelegateX_tailNotVotedOverflowFrom1211 {σ σ₀ A I}
    {g : Sat256} {sel w : UInt256}
    (hdelegateNotVoted :
      delegateVoterVotedByte (delegateTailAfterSenderMap σ I w) I w = ⟨0⟩)
    (hover : UInt256.size ≤
      (delegateVoterWeightWord (delegateTailAfterSenderMap σ I w) I w).toNat +
        (delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I).toNat)
    (hreach : ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨1211⟩
      [⟨1⟩, delegateVoterSlot w, delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty
      (delegateTailAfterSenderMap σ I w) k C) :
    RDrev ballotBytecode g (initState σ σ₀ g A I) := by
  obtain ⟨_, _, rd1835⟩ := ballotDelegateX_tailNotVotedToCheckedAddFrom1211
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
    (g := g) (sel := sel) (w := w) hdelegateNotVoted hreach
  let target := delegateVoterWeightWord (delegateTailAfterSenderMap σ I w) I w
  let addend := delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I
  have rd1842 := evm_run rd1835 with [jumpdest, dup1, dup3, add, dup1, dup3, gt, iszero]
  have hgt : UInt256.gt target (addend + target) = ⟨1⟩ := by
    exact u256_gt_add_right_of_overflow target addend (by simpa [target, addend] using hover)
  have rd1842' := rd1842
  rw [show delegateVoterWeightWord (delegateTailAfterSenderMap σ I w) I w = target from rfl,
      show delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I = addend from rfl,
      hgt, show UInt256.isZero (⟨1⟩ : UInt256) = ⟨0⟩ from by decide] at rd1842'
  have rd1847 := evm_run rd1842' with [push2 ⟨1866⟩, jumpiNT (by decide)]
  exact RD.ballotPanic11Revert1847 rd1847
    (by simp only [List.length_cons, List.length_nil]; omega)

theorem ballotDelegateX_tailVotedBoundsCheckFrom1211 {σ σ₀ A I}
    {g : Sat256} {sel w : UInt256}
    (hdelegateVoted :
      delegateVoterVotedByte (delegateTailAfterSenderMap σ I w) I w ≠ ⟨0⟩)
    (hreach : ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨1211⟩
      [⟨1⟩, delegateVoterSlot w, delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty
      (delegateTailAfterSenderMap σ I w) k C) :
    ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨1234⟩
      [UInt256.lt (delegateVoterVoteWord (delegateTailAfterSenderMap σ I w) I w)
          (delegateTailProposalsLengthWord σ I w),
        delegateVoterVoteWord (delegateTailAfterSenderMap σ I w) I w, ⟨2⟩,
        delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I,
        delegateVoterSlot w, delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty
      (delegateTailAfterSenderMap σ I w) k C := by
  obtain ⟨_, _, rd1222⟩ := ballotDelegateX_tailDelegateVotedBranchFrom1211
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
    (g := g) (sel := sel) (w := w) hdelegateVoted hreach
  have rd1223 := evm_run rd1222 with [dup2]
  obtain ⟨_, _, rd1224₀⟩ := rd1223.sload (by decide) (by evm_ov)
  obtain ⟨_, _, rd1224⟩ : ∃ k C, RD ballotBytecode I g
      (initState σ σ₀ g A I) ⟨1224⟩
      [delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I,
        delegateVoterSlot w, delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty
      (delegateTailAfterSenderMap σ I w) k C := by
    exact ⟨_, _, by simpa [delegateSenderWeightWord, initState] using rd1224₀⟩
  have rd1229 := evm_run rd1224 with [push1 ⟨2⟩, dup3, dup2, add]
  obtain ⟨_, _, rd1230₀⟩ := rd1229.sload (by decide) (by evm_ov)
  obtain ⟨_, _, rd1230⟩ : ∃ k C, RD ballotBytecode I g
      (initState σ σ₀ g A I) ⟨1230⟩
      [delegateVoterVoteWord (delegateTailAfterSenderMap σ I w) I w, ⟨2⟩,
        delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I,
        delegateVoterSlot w, delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty
      (delegateTailAfterSenderMap σ I w) k C := by
    exact ⟨_, _, by
      simpa [delegateVoterVoteWord, delegateVoterVoteSlot, initState, u256_add_comm]
        using rd1230₀⟩
  have rd1231 := evm_run rd1230 with [dup2]
  obtain ⟨_, _, rd1232₀⟩ := rd1231.sload (by decide) (by evm_ov)
  obtain ⟨_, _, rd1232⟩ : ∃ k C, RD ballotBytecode I g
      (initState σ σ₀ g A I) ⟨1232⟩
      [delegateTailProposalsLengthWord σ I w,
        delegateVoterVoteWord (delegateTailAfterSenderMap σ I w) I w, ⟨2⟩,
        delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I,
        delegateVoterSlot w, delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty
      (delegateTailAfterSenderMap σ I w) k C := by
    exact ⟨_, _, by simpa [delegateTailProposalsLengthWord, initState] using rd1232₀⟩
  exact ⟨_, _, evm_run rd1232 with [dup2, lt]⟩

theorem ballotDelegateX_tailVotedOobFrom1211 {σ σ₀ A I}
    {g : Sat256} {sel w : UInt256}
    (hdelegateVoted :
      delegateVoterVotedByte (delegateTailAfterSenderMap σ I w) I w ≠ ⟨0⟩)
    (hbound : ¬
      (delegateVoterVoteWord (delegateTailAfterSenderMap σ I w) I w).toNat <
        (delegateTailProposalsLengthWord σ I w).toNat)
    (hreach : ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨1211⟩
      [⟨1⟩, delegateVoterSlot w, delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty
      (delegateTailAfterSenderMap σ I w) k C) :
    RDrev ballotBytecode g (initState σ σ₀ g A I) := by
  obtain ⟨_, _, rd1234⟩ := ballotDelegateX_tailVotedBoundsCheckFrom1211
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
    (g := g) (sel := sel) (w := w) hdelegateVoted hreach
  have hlt :
      UInt256.lt (delegateVoterVoteWord (delegateTailAfterSenderMap σ I w) I w)
        (delegateTailProposalsLengthWord σ I w) = ⟨0⟩ :=
    ult_zero (Nat.le_of_not_gt hbound)
  have rd1234' := rd1234
  rw [hlt] at rd1234'
  have rd1815 := evm_run rd1234' with [
    push2 ⟨1245⟩, jumpiNT (by decide), push2 ⟨1245⟩, push2 ⟨1815⟩,
    jump (by jump_dest) ]
  exact RD.ballotPanic32Revert1815 rd1815
    (by simp only [List.length_cons, List.length_nil]; omega)

theorem ballotDelegateX_tailVotedToCheckedAddFrom1211 {σ σ₀ A I}
    {g : Sat256} {sel w : UInt256}
    (hdelegateVoted :
      delegateVoterVotedByte (delegateTailAfterSenderMap σ I w) I w ≠ ⟨0⟩)
    (hbound :
      (delegateVoterVoteWord (delegateTailAfterSenderMap σ I w) I w).toNat <
        (delegateTailProposalsLengthWord σ I w).toNat)
    (hreach : ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨1211⟩
      [⟨1⟩, delegateVoterSlot w, delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty
      (delegateTailAfterSenderMap σ I w) k C) :
    ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨1835⟩
      [delegateTailProposalCountWord σ I w,
        delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I, ⟨1274⟩, ⟨0⟩,
        delegateTailProposalCountSlot σ I w,
        delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I,
        delegateVoterSlot w, delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateProposalBaseMem w (delegateSourceWord I)) (UInt256.ofNat 3)
      ByteArray.empty (delegateTailAfterSenderMap σ I w) k C := by
  obtain ⟨_, _, rd1234⟩ := ballotDelegateX_tailVotedBoundsCheckFrom1211
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
    (g := g) (sel := sel) (w := w) hdelegateVoted hreach
  have hlt :
      UInt256.lt (delegateVoterVoteWord (delegateTailAfterSenderMap σ I w) I w)
        (delegateTailProposalsLengthWord σ I w) = ⟨1⟩ :=
    ult_one hbound
  have rd1234' := rd1234
  rw [hlt] at rd1234'
  have rd1245 := evm_run rd1234' with [push2 ⟨1245⟩, jumpiT (by decide) (by jump_dest)]
  have hbase := delegateProposalsDataBaseKeccak w (delegateSourceWord I)
  have rd1261 := evm_run rd1245 with [
    jumpdest, swap1, push0,
    raw mstore 0 (delegateProposalBaseMem w (delegateSourceWord I))
      (UInt256.ofNat 3) (by decide) mem_cost (by rfl) (by decide) (by evm_ov),
    push1 ⟨32⟩, push0,
    raw keccak256 0 proposalsDataBase (UInt256.ofNat 3) (by decide)
      mem_cost hbase (by decide) (by evm_ov),
    swap1, push1 ⟨2⟩, mul, add, push1 ⟨1⟩, add ]
  have rd1264 := evm_run rd1261 with [push0, dup3, dup3]
  obtain ⟨_, _, rd1265₀⟩ := rd1264.sload (by decide) (by evm_ov)
  obtain ⟨_, _, rd1265⟩ : ∃ k C, RD ballotBytecode I g
      (initState σ σ₀ g A I) ⟨1265⟩
      [delegateTailProposalCountWord σ I w,
        delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I, ⟨0⟩,
        delegateTailProposalCountSlot σ I w,
        delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I,
        delegateVoterSlot w, delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateProposalBaseMem w (delegateSourceWord I)) (UInt256.ofNat 3)
      ByteArray.empty (delegateTailAfterSenderMap σ I w) k C := by
    exact ⟨_, _, by
      simpa [delegateTailProposalCountWord, delegateTailProposalCountSlot, initState]
        using rd1265₀⟩
  exact ⟨_, _, evm_run rd1265 with [
    push2 ⟨1274⟩, swap2, swap1, push2 ⟨1835⟩, jump (by jump_dest) ]⟩

theorem ballotDelegateX_tailVotedAfterCheckedAddFrom1211 {σ σ₀ A I}
    {g : Sat256} {sel w : UInt256}
    (hdelegateVoted :
      delegateVoterVotedByte (delegateTailAfterSenderMap σ I w) I w ≠ ⟨0⟩)
    (hbound :
      (delegateVoterVoteWord (delegateTailAfterSenderMap σ I w) I w).toNat <
        (delegateTailProposalsLengthWord σ I w).toNat)
    (hfit :
      (delegateTailProposalCountWord σ I w).toNat +
          (delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I).toNat <
        UInt256.size)
    (hreach : ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨1211⟩
      [⟨1⟩, delegateVoterSlot w, delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty
      (delegateTailAfterSenderMap σ I w) k C) :
    ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨1274⟩
      [delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I +
          delegateTailProposalCountWord σ I w,
        ⟨0⟩, delegateTailProposalCountSlot σ I w,
        delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I,
        delegateVoterSlot w, delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateProposalBaseMem w (delegateSourceWord I)) (UInt256.ofNat 3)
      ByteArray.empty (delegateTailAfterSenderMap σ I w) k C := by
  obtain ⟨_, _, rd1835⟩ := ballotDelegateX_tailVotedToCheckedAddFrom1211
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
    (g := g) (sel := sel) (w := w) hdelegateVoted hbound hreach
  let target := delegateTailProposalCountWord σ I w
  let addend := delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I
  have rd1842 := evm_run rd1835 with [jumpdest, dup1, dup3, add, dup1, dup3, gt, iszero]
  have hsumNat : (addend + target).toNat = addend.toNat + target.toNat := by
    rw [uadd_toNat]
    exact Nat.mod_eq_of_lt (by simpa [target, addend, Nat.add_comm] using hfit)
  have hgt : UInt256.gt target (addend + target) = ⟨0⟩ :=
    Reasoning.Theory.ugt_zero (by rw [hsumNat]; omega)
  have rd1842' := rd1842
  rw [show delegateTailProposalCountWord σ I w = target from rfl,
      show delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I = addend from rfl,
      hgt, show UInt256.isZero (⟨0⟩ : UInt256) = ⟨1⟩ from by decide] at rd1842'
  have rd1866 := evm_run rd1842' with [push2 ⟨1866⟩, jumpiT (by decide) (by jump_dest)]
  have rd1274 := evm_run rd1866 with [jumpdest, swap3, swap2, pop, pop, jump (by jump_dest)]
  exact ⟨_, _, by simpa [target, addend] using rd1274⟩

theorem ballotDelegateX_tailVotedSuccessFrom1211 {σ σ₀ A I}
    {g : Sat256} {sel w : UInt256}
    (hperm : I.perm = true)
    (hdelegateVoted :
      delegateVoterVotedByte (delegateTailAfterSenderMap σ I w) I w ≠ ⟨0⟩)
    (hbound :
      (delegateVoterVoteWord (delegateTailAfterSenderMap σ I w) I w).toNat <
        (delegateTailProposalsLengthWord σ I w).toNat)
    (hfit :
      (delegateTailProposalCountWord σ I w).toNat +
          (delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I).toNat <
        UInt256.size)
    (hreach : ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨1211⟩
      [⟨1⟩, delegateVoterSlot w, delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty
      (delegateTailAfterSenderMap σ I w) k C) :
    RDret ballotBytecode g (initState σ σ₀ g A I)
      (delegateTailTrueSuccessMap σ I w) ByteArray.empty := by
  obtain ⟨_, _, rd1274⟩ := ballotDelegateX_tailVotedAfterCheckedAddFrom1211
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
    (g := g) (sel := sel) (w := w) hdelegateVoted hbound hfit hreach
  have rd1277 := evm_run rd1274 with [jumpdest, swap1, swap2]
  obtain ⟨_, _, rd1278⟩ := rd1277.sstore hperm (by decide) (by evm_ov)
  have rd156 := evm_run rd1278 with [
    pop, push2 ⟨1310⟩, swap1, pop, jump (by jump_dest), jumpdest, pop, pop, pop,
    jump (by jump_dest), jumpdest ]
  have hsum :
      delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I +
          delegateTailProposalCountWord σ I w =
        delegateTailUpdatedProposalCount σ I w := by
    unfold delegateTailUpdatedProposalCount
    exact u256_add_comm _ _
  exact by
    simpa [delegateTailTrueSuccessMap, hsum] using rd156.stop (by decide) (by evm_ov)

theorem ballotDelegateX_tailVotedOverflowFrom1211 {σ σ₀ A I}
    {g : Sat256} {sel w : UInt256}
    (hdelegateVoted :
      delegateVoterVotedByte (delegateTailAfterSenderMap σ I w) I w ≠ ⟨0⟩)
    (hbound :
      (delegateVoterVoteWord (delegateTailAfterSenderMap σ I w) I w).toNat <
        (delegateTailProposalsLengthWord σ I w).toNat)
    (hover : UInt256.size ≤
      (delegateTailProposalCountWord σ I w).toNat +
        (delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I).toNat)
    (hreach : ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨1211⟩
      [⟨1⟩, delegateVoterSlot w, delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty
      (delegateTailAfterSenderMap σ I w) k C) :
    RDrev ballotBytecode g (initState σ σ₀ g A I) := by
  obtain ⟨_, _, rd1835⟩ := ballotDelegateX_tailVotedToCheckedAddFrom1211
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
    (g := g) (sel := sel) (w := w) hdelegateVoted hbound hreach
  let target := delegateTailProposalCountWord σ I w
  let addend := delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I
  have rd1842 := evm_run rd1835 with [jumpdest, dup1, dup3, add, dup1, dup3, gt, iszero]
  have hgt : UInt256.gt target (addend + target) = ⟨1⟩ := by
    exact u256_gt_add_right_of_overflow target addend (by simpa [target, addend] using hover)
  have rd1842' := rd1842
  rw [show delegateTailProposalCountWord σ I w = target from rfl,
      show delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I = addend from rfl,
      hgt, show UInt256.isZero (⟨1⟩ : UInt256) = ⟨0⟩ from by decide] at rd1842'
  have rd1847 := evm_run rd1842' with [push2 ⟨1866⟩, jumpiNT (by decide)]
  exact RD.ballotPanic11Revert1847 rd1847
    (by simp only [List.length_cons, List.length_nil]; omega)

theorem delegateTailSenderWeightWord_afterSenderMap (σ : AccountMap) (I : ExecutionEnv)
    (w : UInt256) :
    delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I =
      delegateSenderWeightWord σ I := by
  unfold delegateSenderWeightWord delegateTailAfterSenderMap
  exact sstoreAccountMap_storage_getD_ne σ I.codeOwner (delegateSenderSlot I)
    (delegateSenderPackedSlot I) (delegateTailSenderPackedStoreWord σ I w)
    (delegateSenderSlot_ne_packedSlot I)

theorem delegateTailUpdatedVoterWeight_ne_zero (σ : AccountMap) (I : ExecutionEnv)
    (w : UInt256)
    (hweight : delegateSenderWeightWord σ I ≠ ⟨0⟩)
    (hfit :
      (delegateVoterWeightWord (delegateTailAfterSenderMap σ I w) I w).toNat +
          (delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I).toNat <
        UInt256.size) :
    delegateTailUpdatedVoterWeight σ I w ≠ ⟨0⟩ := by
  unfold delegateTailUpdatedVoterWeight
  apply u256_add_ne_zero_of_right_ne_zero
  · simpa [delegateTailSenderWeightWord_afterSenderMap] using hweight
  · exact hfit

theorem delegateTailUpdatedProposalCount_ne_zero (σ : AccountMap) (I : ExecutionEnv)
    (w : UInt256)
    (hweight : delegateSenderWeightWord σ I ≠ ⟨0⟩)
    (hfit :
      (delegateTailProposalCountWord σ I w).toNat +
          (delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I).toNat <
        UInt256.size) :
    delegateTailUpdatedProposalCount σ I w ≠ ⟨0⟩ := by
  unfold delegateTailUpdatedProposalCount
  apply u256_add_ne_zero_of_right_ne_zero
  · simpa [delegateTailSenderWeightWord_afterSenderMap] using hweight
  · exact hfit

theorem ballotDelegateTailNotVotedSuccessEquiv
    {σ σ₀ A I}
    {g : UInt256} {sel w : UInt256}
    (hcode : I.code = ballotBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩) (hperm : I.perm = true)
    (hsel : ((⟨#[0x5c, 0x19, 0xa9, 0x5c]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hsz36 : 36 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanonInit : (delegateToWord I).toNat < EVM.addressModulus)
    (hcanonTail : w.toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByte σ I = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hwhile :
      ExecStmt ballotConfig { contract := ballotContract, locals := delegateWithSenderStore I }
        (initState σ σ₀ (Sat256.ofUInt256 g) A I)
        (.while (.binary .ne (.storage (voterF (.var "to") "delegate")) zeroAddr)
          [ .assign .localVar { base := "to" } (.storage (voterF (.var "to") "delegate")),
            .require (.binary .ne (.var "to") sender) ])
        (.ok { contract := ballotContract, locals := delegateCurrentWithSenderStore I w }
          (initState σ σ₀ (Sat256.ofUInt256 g) A I)))
    (hdelegateWeight : delegateVoterWeightWord σ I w ≠ ⟨0⟩)
    (hdelegateNotVoted :
      delegateVoterVotedByte (delegateTailAfterSenderMap σ I w) I w = ⟨0⟩)
    (hfit :
      (delegateVoterWeightWord (delegateTailAfterSenderMap σ I w) I w).toNat +
          (delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I).toNat <
        UInt256.size)
    (hreach : ∃ k C, RD ballotBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨1134⟩
      [delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor ballotConfig ballotContract
      σ σ₀ g A I := by
  obtain ⟨acc, hacc⟩ := Option.ne_none_iff_exists'.1 hexists
  have hex := codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hd := ballotDispatch_delegate (cd := I.calldata) hsel
  have hdec := ballotDecode_delegate_ok (I := I) hsz36 hbig hcanonInit
  have htail : delegateTailAfterSenderMap σ I w = delegateTailAfterSenderMap σ I w := rfl
  have hweightStele : delegateSenderWeightWord σ I ≠ ⟨0⟩ := by
    exact hweight
  have hvotedStele : delegateSenderVotedByte σ I = ⟨0⟩ := by
    exact hvoted
  have hdelegateWeightStele : delegateVoterWeightWord σ I w ≠ ⟨0⟩ := by
    exact hdelegateWeight
  have hdelegateNotVotedStele :
      delegateVoterVotedByte (delegateTailAfterSenderMap σ I w) I w = ⟨0⟩ := by
    exact hdelegateNotVoted
  have hfitStele :
      (delegateVoterWeightWord (delegateTailAfterSenderMap σ I w) I w).toNat +
          (delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I).toNat <
        UInt256.size := by
    exact hfit
  have hbody := ballotDelegateBodyReturns_tailNotVoted hex acc.storage I w
    (by simp only [initState]; exact hwv)
    (by simp [initState])
    hcanonInit
    hcanonTail
    (by rw [delegateSenderWeightAt_of_get? hacc]; exact hweight)
    (by rw [delegateSenderVotedByteAt_of_get? hacc]; exact hvoted)
    hnotself
    (by rw [setStorage_initState_self hacc]; exact hwhile)
    (by rw [delegateTailVoterWeightAt_of_get? hacc]; exact hdelegateWeight)
    (by rw [delegateTailVoterVotedByteAt_afterSender hacc]; exact hdelegateNotVoted)
    (by rw [delegateTailVoterWeightAt_afterSender hacc, delegateTailSenderWeightAt_afterSender hacc]; exact hfit)
    (by simp only [initState]; exact hperm)
  rw [setStorage_initState_self hacc] at hbody
  have hreach1211 := permSplit_true hperm <| ballotDelegateX_tailAfterSenderPackedStoreFrom1134
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
    (g := Sat256.ofUInt256 g) (sel := sel) (w := w) hcanonTail hdelegateWeight hreach
  exact (ballotDelegateX_tailNotVotedSuccessFrom1211
      (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := Sat256.ofUInt256 g)
      (sel := sel) (w := w) hperm hdelegateNotVoted hfit hreach1211)
    |>.reEquivExecutionGen hcode hd hdec hbody
      (by rw [setStorage_initState_accountMap hacc, delegateTailFalseSuccessMap_eq hacc])
      (returnEquiv.fallthrough rfl rfl (by native_decide))

theorem ballotDelegateTailNotVotedOverflowEquiv
    {σ σ₀ A I}
    {g : UInt256} {sel w : UInt256}
    (hcode : I.code = ballotBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩) (hperm : I.perm = true)
    (hsel : ((⟨#[0x5c, 0x19, 0xa9, 0x5c]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hsz36 : 36 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanonInit : (delegateToWord I).toNat < EVM.addressModulus)
    (hcanonTail : w.toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByte σ I = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hwhile :
      ExecStmt ballotConfig { contract := ballotContract, locals := delegateWithSenderStore I }
        (initState σ σ₀ (Sat256.ofUInt256 g) A I)
        (.while (.binary .ne (.storage (voterF (.var "to") "delegate")) zeroAddr)
          [ .assign .localVar { base := "to" } (.storage (voterF (.var "to") "delegate")),
            .require (.binary .ne (.var "to") sender) ])
        (.ok { contract := ballotContract, locals := delegateCurrentWithSenderStore I w }
          (initState σ σ₀ (Sat256.ofUInt256 g) A I)))
    (hdelegateWeight : delegateVoterWeightWord σ I w ≠ ⟨0⟩)
    (hdelegateNotVoted :
      delegateVoterVotedByte (delegateTailAfterSenderMap σ I w) I w = ⟨0⟩)
    (hover : UInt256.size ≤
      (delegateVoterWeightWord (delegateTailAfterSenderMap σ I w) I w).toNat +
        (delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I).toNat)
    (hreach : ∃ k C, RD ballotBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨1134⟩
      [delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor ballotConfig ballotContract
      σ σ₀ g A I := by
  obtain ⟨acc, hacc⟩ := Option.ne_none_iff_exists'.1 hexists
  have hex := codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hd := ballotDispatch_delegate (cd := I.calldata) hsel
  have hdec := ballotDecode_delegate_ok (I := I) hsz36 hbig hcanonInit
  have htail : delegateTailAfterSenderMap σ I w = delegateTailAfterSenderMap σ I w := rfl
  have hweightStele : delegateSenderWeightWord σ I ≠ ⟨0⟩ := by
    exact hweight
  have hvotedStele : delegateSenderVotedByte σ I = ⟨0⟩ := by
    exact hvoted
  have hdelegateWeightStele : delegateVoterWeightWord σ I w ≠ ⟨0⟩ := by
    exact hdelegateWeight
  have hdelegateNotVotedStele :
      delegateVoterVotedByte (delegateTailAfterSenderMap σ I w) I w = ⟨0⟩ := by
    exact hdelegateNotVoted
  have hoverStele : UInt256.size ≤
      (delegateVoterWeightWord (delegateTailAfterSenderMap σ I w) I w).toNat +
        (delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I).toNat := by
    exact hover
  have hbody := ballotDelegateBodyReverts_tailNotVotedOverflow hex acc.storage I w
    (by simp only [initState]; exact hwv)
    (by simp [initState])
    hcanonInit
    hcanonTail
    (by rw [delegateSenderWeightAt_of_get? hacc]; exact hweight)
    (by rw [delegateSenderVotedByteAt_of_get? hacc]; exact hvoted)
    hnotself
    (by rw [setStorage_initState_self hacc]; exact hwhile)
    (by rw [delegateTailVoterWeightAt_of_get? hacc]; exact hdelegateWeight)
    (by rw [delegateTailVoterVotedByteAt_afterSender hacc]; exact hdelegateNotVoted)
    (by rw [delegateTailVoterWeightAt_afterSender hacc, delegateTailSenderWeightAt_afterSender hacc]; exact hover)
    (by simp only [initState]; exact hperm)
  rw [setStorage_initState_self hacc] at hbody
  have hreach1211 := permSplit_true hperm <| ballotDelegateX_tailAfterSenderPackedStoreFrom1134
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
    (g := Sat256.ofUInt256 g) (sel := sel) (w := w) hcanonTail hdelegateWeight hreach
  exact (ballotDelegateX_tailNotVotedOverflowFrom1211
      (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := Sat256.ofUInt256 g)
      (sel := sel) (w := w) hdelegateNotVoted hover hreach1211)
    |>.reEquivExecutionRevert hcode hd hdec hbody

theorem ballotDelegateTailVotedSuccessEquiv
    {σ σ₀ A I}
    {g : UInt256} {sel w : UInt256}
    (hcode : I.code = ballotBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩) (hperm : I.perm = true)
    (hsel : ((⟨#[0x5c, 0x19, 0xa9, 0x5c]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hsz36 : 36 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanonInit : (delegateToWord I).toNat < EVM.addressModulus)
    (hcanonTail : w.toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByte σ I = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hwhile :
      ExecStmt ballotConfig { contract := ballotContract, locals := delegateWithSenderStore I }
        (initState σ σ₀ (Sat256.ofUInt256 g) A I)
        (.while (.binary .ne (.storage (voterF (.var "to") "delegate")) zeroAddr)
          [ .assign .localVar { base := "to" } (.storage (voterF (.var "to") "delegate")),
            .require (.binary .ne (.var "to") sender) ])
        (.ok { contract := ballotContract, locals := delegateCurrentWithSenderStore I w }
          (initState σ σ₀ (Sat256.ofUInt256 g) A I)))
    (hdelegateWeight : delegateVoterWeightWord σ I w ≠ ⟨0⟩)
    (hdelegateVoted :
      delegateVoterVotedByte (delegateTailAfterSenderMap σ I w) I w ≠ ⟨0⟩)
    (hbound :
      (delegateVoterVoteWord (delegateTailAfterSenderMap σ I w) I w).toNat <
        (delegateTailProposalsLengthWord σ I w).toNat)
    (hfit :
      (delegateTailProposalCountWord σ I w).toNat +
          (delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I).toNat <
        UInt256.size)
    (hreach : ∃ k C, RD ballotBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨1134⟩
      [delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor ballotConfig ballotContract
      σ σ₀ g A I := by
  obtain ⟨acc, hacc⟩ := Option.ne_none_iff_exists'.1 hexists
  have hex := codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hd := ballotDispatch_delegate (cd := I.calldata) hsel
  have hdec := ballotDecode_delegate_ok (I := I) hsz36 hbig hcanonInit
  have htail : delegateTailAfterSenderMap σ I w = delegateTailAfterSenderMap σ I w := rfl
  have hweightStele : delegateSenderWeightWord σ I ≠ ⟨0⟩ := by
    exact hweight
  have hvotedStele : delegateSenderVotedByte σ I = ⟨0⟩ := by
    exact hvoted
  have hdelegateWeightStele : delegateVoterWeightWord σ I w ≠ ⟨0⟩ := by
    exact hdelegateWeight
  have hdelegateVotedStele :
      delegateVoterVotedByte (delegateTailAfterSenderMap σ I w) I w ≠ ⟨0⟩ := by
    exact hdelegateVoted
  have hboundStele :
      (delegateVoterVoteWord (delegateTailAfterSenderMap σ I w) I w).toNat <
        (delegateTailProposalsLengthWord σ I w).toNat := hbound
  have hfitStele :
      (delegateTailProposalCountWord σ I w).toNat +
          (delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I).toNat <
        UInt256.size := hfit
  have hbody := ballotDelegateBodyReturns_tailVoted hex acc.storage I w
    (by simp only [initState]; exact hwv)
    (by simp [initState])
    hcanonInit
    hcanonTail
    (by rw [delegateSenderWeightAt_of_get? hacc]; exact hweight)
    (by rw [delegateSenderVotedByteAt_of_get? hacc]; exact hvoted)
    hnotself
    (by rw [setStorage_initState_self hacc]; exact hwhile)
    (by rw [delegateTailVoterWeightAt_of_get? hacc]; exact hdelegateWeight)
    (by rw [delegateTailVoterVotedByteAt_afterSender hacc]; exact hdelegateVoted)
    (by rw [delegateTailVoterVoteAt_afterSender hacc, delegateTailProposalsLengthAt_afterSender hacc]; exact hbound)
    (by rw [delegateTailProposalCountAt_of_get? hacc, delegateTailSenderWeightAt_afterSender hacc]; exact hfit)
    (by simp only [initState]; exact hperm)
  rw [setStorage_initState_self hacc] at hbody
  have hreach1211 := permSplit_true hperm <| ballotDelegateX_tailAfterSenderPackedStoreFrom1134
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
    (g := Sat256.ofUInt256 g) (sel := sel) (w := w) hcanonTail hdelegateWeight hreach
  exact (ballotDelegateX_tailVotedSuccessFrom1211
      (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := Sat256.ofUInt256 g)
      (sel := sel) (w := w) hperm hdelegateVoted hbound hfit hreach1211)
    |>.reEquivExecutionGen hcode hd hdec hbody
      (by rw [setStorage_initState_accountMap hacc, delegateTailTrueSuccessMap_eq hacc])
      (returnEquiv.fallthrough rfl rfl (by native_decide))

theorem ballotDelegateTailVotedOobEquiv
    {σ σ₀ A I}
    {g : UInt256} {sel w : UInt256}
    (hcode : I.code = ballotBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩) (hperm : I.perm = true)
    (hsel : ((⟨#[0x5c, 0x19, 0xa9, 0x5c]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hsz36 : 36 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanonInit : (delegateToWord I).toNat < EVM.addressModulus)
    (hcanonTail : w.toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByte σ I = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hwhile :
      ExecStmt ballotConfig { contract := ballotContract, locals := delegateWithSenderStore I }
        (initState σ σ₀ (Sat256.ofUInt256 g) A I)
        (.while (.binary .ne (.storage (voterF (.var "to") "delegate")) zeroAddr)
          [ .assign .localVar { base := "to" } (.storage (voterF (.var "to") "delegate")),
            .require (.binary .ne (.var "to") sender) ])
        (.ok { contract := ballotContract, locals := delegateCurrentWithSenderStore I w }
          (initState σ σ₀ (Sat256.ofUInt256 g) A I)))
    (hdelegateWeight : delegateVoterWeightWord σ I w ≠ ⟨0⟩)
    (hdelegateVoted :
      delegateVoterVotedByte (delegateTailAfterSenderMap σ I w) I w ≠ ⟨0⟩)
    (hbound : ¬
      (delegateVoterVoteWord (delegateTailAfterSenderMap σ I w) I w).toNat <
        (delegateTailProposalsLengthWord σ I w).toNat)
    (hreach : ∃ k C, RD ballotBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨1134⟩
      [delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor ballotConfig ballotContract
      σ σ₀ g A I := by
  obtain ⟨acc, hacc⟩ := Option.ne_none_iff_exists'.1 hexists
  have hex := codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hd := ballotDispatch_delegate (cd := I.calldata) hsel
  have hdec := ballotDecode_delegate_ok (I := I) hsz36 hbig hcanonInit
  have htail : delegateTailAfterSenderMap σ I w = delegateTailAfterSenderMap σ I w := rfl
  have hweightStele : delegateSenderWeightWord σ I ≠ ⟨0⟩ := by
    exact hweight
  have hvotedStele : delegateSenderVotedByte σ I = ⟨0⟩ := by
    exact hvoted
  have hdelegateWeightStele : delegateVoterWeightWord σ I w ≠ ⟨0⟩ := by
    exact hdelegateWeight
  have hdelegateVotedStele :
      delegateVoterVotedByte (delegateTailAfterSenderMap σ I w) I w ≠ ⟨0⟩ := by
    exact hdelegateVoted
  have hboundStele : ¬
      (delegateVoterVoteWord (delegateTailAfterSenderMap σ I w) I w).toNat <
        (delegateTailProposalsLengthWord σ I w).toNat := hbound
  have hbody := ballotDelegateBodyReverts_tailVotedOob hex acc.storage I w
    (by simp only [initState]; exact hwv)
    (by simp [initState])
    hcanonInit
    hcanonTail
    (by rw [delegateSenderWeightAt_of_get? hacc]; exact hweight)
    (by rw [delegateSenderVotedByteAt_of_get? hacc]; exact hvoted)
    hnotself
    (by rw [setStorage_initState_self hacc]; exact hwhile)
    (by rw [delegateTailVoterWeightAt_of_get? hacc]; exact hdelegateWeight)
    (by rw [delegateTailVoterVotedByteAt_afterSender hacc]; exact hdelegateVoted)
    (by rw [delegateTailVoterVoteAt_afterSender hacc, delegateTailProposalsLengthAt_afterSender hacc]; exact hbound)
    (by simp only [initState]; exact hperm)
  rw [setStorage_initState_self hacc] at hbody
  have hreach1211 := permSplit_true hperm <| ballotDelegateX_tailAfterSenderPackedStoreFrom1134
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
    (g := Sat256.ofUInt256 g) (sel := sel) (w := w) hcanonTail hdelegateWeight hreach
  exact (ballotDelegateX_tailVotedOobFrom1211
      (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := Sat256.ofUInt256 g)
      (sel := sel) (w := w) hdelegateVoted hbound hreach1211)
    |>.reEquivExecutionRevert hcode hd hdec hbody

theorem ballotDelegateTailVotedOverflowEquiv
    {σ σ₀ A I}
    {g : UInt256} {sel w : UInt256}
    (hcode : I.code = ballotBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩) (hperm : I.perm = true)
    (hsel : ((⟨#[0x5c, 0x19, 0xa9, 0x5c]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hsz36 : 36 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanonInit : (delegateToWord I).toNat < EVM.addressModulus)
    (hcanonTail : w.toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByte σ I = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hwhile :
      ExecStmt ballotConfig { contract := ballotContract, locals := delegateWithSenderStore I }
        (initState σ σ₀ (Sat256.ofUInt256 g) A I)
        (.while (.binary .ne (.storage (voterF (.var "to") "delegate")) zeroAddr)
          [ .assign .localVar { base := "to" } (.storage (voterF (.var "to") "delegate")),
            .require (.binary .ne (.var "to") sender) ])
        (.ok { contract := ballotContract, locals := delegateCurrentWithSenderStore I w }
          (initState σ σ₀ (Sat256.ofUInt256 g) A I)))
    (hdelegateWeight : delegateVoterWeightWord σ I w ≠ ⟨0⟩)
    (hdelegateVoted :
      delegateVoterVotedByte (delegateTailAfterSenderMap σ I w) I w ≠ ⟨0⟩)
    (hbound :
      (delegateVoterVoteWord (delegateTailAfterSenderMap σ I w) I w).toNat <
        (delegateTailProposalsLengthWord σ I w).toNat)
    (hover : UInt256.size ≤
      (delegateTailProposalCountWord σ I w).toNat +
        (delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I).toNat)
    (hreach : ∃ k C, RD ballotBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨1134⟩
      [delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor ballotConfig ballotContract
      σ σ₀ g A I := by
  obtain ⟨acc, hacc⟩ := Option.ne_none_iff_exists'.1 hexists
  have hex := codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hd := ballotDispatch_delegate (cd := I.calldata) hsel
  have hdec := ballotDecode_delegate_ok (I := I) hsz36 hbig hcanonInit
  have htail : delegateTailAfterSenderMap σ I w = delegateTailAfterSenderMap σ I w := rfl
  have hweightStele : delegateSenderWeightWord σ I ≠ ⟨0⟩ := by
    exact hweight
  have hvotedStele : delegateSenderVotedByte σ I = ⟨0⟩ := by
    exact hvoted
  have hdelegateWeightStele : delegateVoterWeightWord σ I w ≠ ⟨0⟩ := by
    exact hdelegateWeight
  have hdelegateVotedStele :
      delegateVoterVotedByte (delegateTailAfterSenderMap σ I w) I w ≠ ⟨0⟩ := by
    exact hdelegateVoted
  have hboundStele :
      (delegateVoterVoteWord (delegateTailAfterSenderMap σ I w) I w).toNat <
        (delegateTailProposalsLengthWord σ I w).toNat := hbound
  have hoverStele : UInt256.size ≤
      (delegateTailProposalCountWord σ I w).toNat +
        (delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I).toNat := hover
  have hbody := ballotDelegateBodyReverts_tailVotedOverflow hex acc.storage I w
    (by simp only [initState]; exact hwv)
    (by simp [initState])
    hcanonInit
    hcanonTail
    (by rw [delegateSenderWeightAt_of_get? hacc]; exact hweight)
    (by rw [delegateSenderVotedByteAt_of_get? hacc]; exact hvoted)
    hnotself
    (by rw [setStorage_initState_self hacc]; exact hwhile)
    (by rw [delegateTailVoterWeightAt_of_get? hacc]; exact hdelegateWeight)
    (by rw [delegateTailVoterVotedByteAt_afterSender hacc]; exact hdelegateVoted)
    (by rw [delegateTailVoterVoteAt_afterSender hacc, delegateTailProposalsLengthAt_afterSender hacc]; exact hbound)
    (by rw [delegateTailProposalCountAt_of_get? hacc, delegateTailSenderWeightAt_afterSender hacc]; exact hover)
    (by simp only [initState]; exact hperm)
  rw [setStorage_initState_self hacc] at hbody
  have hreach1211 := permSplit_true hperm <| ballotDelegateX_tailAfterSenderPackedStoreFrom1134
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
    (g := Sat256.ofUInt256 g) (sel := sel) (w := w) hcanonTail hdelegateWeight hreach
  exact (ballotDelegateX_tailVotedOverflowFrom1211
      (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := Sat256.ofUInt256 g)
      (sel := sel) (w := w) hdelegateVoted hbound hover hreach1211)
    |>.reEquivExecutionRevert hcode hd hdec hbody

end Ballot
