import Examples.Ballot.DelegateChain

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000
set_option maxHeartbeats 1000000

namespace Ballot

/-! ## Source-side delegate tail over arbitrary loop locals -/

abbrev delegateTailGeneralStore (I : ExecutionEnv) (w : UInt256) (L : Store) : Store :=
  L.insert "delegate_" (.storageRef (delegateCurrentVoterRef w) voterStructTy)

theorem delegateTailGeneralStore_to (I : ExecutionEnv) (w : UInt256) (L : Store)
    (hL : delegateLoopLocals I w L) :
    (delegateTailGeneralStore I w L).get? "to" = some (delegateCurrentToValue w) := by
  rw [delegateTailGeneralStore, store_get_ne L
    (.storageRef (delegateCurrentVoterRef w) voterStructTy) (by decide)]
  exact hL.1

theorem delegateTailGeneralStore_sender (I : ExecutionEnv) (w : UInt256) (L : Store)
    (hL : delegateLoopLocals I w L) :
    (delegateTailGeneralStore I w L).get? "sender" =
      some (.storageRef (delegateSenderRef I) voterStructTy) := by
  rw [delegateTailGeneralStore, store_get_ne L
    (.storageRef (delegateCurrentVoterRef w) voterStructTy) (by decide)]
  exact hL.2.1

theorem delegateTailGeneralStore_delegate (I : ExecutionEnv) (w : UInt256) (L : Store) :
    (delegateTailGeneralStore I w L).get? "delegate_" =
      some (.storageRef (delegateCurrentVoterRef w) voterStructTy) := by
  exact store_get_self L "delegate_" (.storageRef (delegateCurrentVoterRef w) voterStructTy)

theorem delegateTailGeneralStore_proposals (I : ExecutionEnv) (w : UInt256) (L : Store)
    (hL : delegateLoopLocals I w L) :
    (delegateTailGeneralStore I w L).get? "proposals" = none := by
  rw [delegateTailGeneralStore, store_get_ne L
    (.storageRef (delegateCurrentVoterRef w) voterStructTy) (by decide)]
  exact hL.2.2.2

theorem evalStorageRef_delegate_tail_voter_general (evm : EVM.State)
    (I : ExecutionEnv) (w : UInt256) (L : Store) (hL : delegateLoopLocals I w L) :
    evalStorageRef ballotConfig { contract := ballotContract, locals := L } evm
      (voterRef (.var "to")) = .ok (delegateCurrentVoterRef w) := by
  simp only [evalStorageRef, evalStorageRefSteps.eq_def, evalStorageRefStep.eq_def, voterRef,
    evalExpr_delegate_loopLocals_to evm I w L hL, delegateCurrentToValue, valueToKey?,
    EvalResult.ofOption, EvalResult.bind, bind, pure, List.nil_append]
  simp [delegateCurrentVoterRef]

theorem resolveStorageRef_delegate_tail_voter_general (evm : EVM.State)
    (I : ExecutionEnv) (w : UInt256) (L : Store) (hL : delegateLoopLocals I w L) :
    resolveStorageRef? ballotConfig { contract := ballotContract, locals := L } evm
      (voterRef (.var "to")) = .ok (delegateCurrentVoterRef w, voterStructTy) := by
  exact resolveStorageRef?_ok
    (hbase := by
      simpa [voterRef, delegateLoopLocals] using hL.2.2.1)
    (her := evalStorageRef_delegate_tail_voter_general evm I w L hL)
    (hty := by
      simp [delegateCurrentVoterRef, storageTypeAt?, storageTypeStep?, ballotContract,
        ballotStorageDecls, voterStructTy])

theorem resolveStorageRef_delegate_tail_delegateField_general (evm : EVM.State)
    (I : ExecutionEnv) (w : UInt256) (L : Store) (field : Ident) (ty : StorageType)
    (hty : storageTypeStep? voterStructTy (.field field) = some ty) :
    resolveStorageRef? ballotConfig
        { contract := ballotContract, locals := delegateTailGeneralStore I w L } evm
        (aliasF "delegate_" field) =
      .ok (delegateCurrentVoterFieldRef w field, ty) := by
  rw [resolveStorageRef?]
  have hget :
      (delegateTailGeneralStore I w L).get? "delegate_" =
        some (.storageRef (delegateCurrentVoterRef w) voterStructTy) :=
    delegateTailGeneralStore_delegate I w L
  change
    (match (delegateTailGeneralStore I w L).get? "delegate_" with
    | some (.storageRef er ty') =>
        evalStorageRefFrom? ballotConfig
          { contract := ballotContract, locals := delegateTailGeneralStore I w L } evm er ty'
          [StorageRefStep.field field]
    | _ =>
        match
          evalStorageRef ballotConfig
            { contract := ballotContract, locals := delegateTailGeneralStore I w L } evm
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

theorem resolveStorageRef_delegate_tail_senderField_afterDelegate_general
    (evm : EVM.State) (I : ExecutionEnv) (w : UInt256) (L : Store)
    (hL : delegateLoopLocals I w L) (field : Ident) (ty : StorageType)
    (hty : storageTypeStep? voterStructTy (.field field) = some ty) :
    resolveStorageRef? ballotConfig
        { contract := ballotContract, locals := delegateTailGeneralStore I w L } evm
        (aliasF "sender" field) = .ok (delegateSenderFieldRef I field, ty) := by
  rw [resolveStorageRef?]
  have hget :
      (delegateTailGeneralStore I w L).get? "sender" =
        some (.storageRef (delegateSenderRef I) voterStructTy) :=
    delegateTailGeneralStore_sender I w L hL
  change
    (match (delegateTailGeneralStore I w L).get? "sender" with
    | some (.storageRef er ty') =>
        evalStorageRefFrom? ballotConfig
          { contract := ballotContract, locals := delegateTailGeneralStore I w L } evm er ty'
          [StorageRefStep.field field]
    | _ =>
        match
          evalStorageRef ballotConfig
            { contract := ballotContract, locals := delegateTailGeneralStore I w L } evm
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

theorem evalExpr_delegate_tail_to_afterDelegate_general (evm : EVM.State)
    (I : ExecutionEnv) (w : UInt256) (L : Store) (hL : delegateLoopLocals I w L) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateTailGeneralStore I w L }
      evm (.var "to") = .ok (delegateCurrentToValue w) := by
  rw [evalExpr?]
  change EvalResult.ofOption EvalError.unboundVariable
      ((delegateTailGeneralStore I w L).get? "to") = .ok (delegateCurrentToValue w)
  rw [delegateTailGeneralStore_to I w L hL]
  rfl

section Stele

variable {evm₀ : EVM.State}

theorem delegateAssignTailVoted_general (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (w : UInt256) (L : Store) (hL : delegateLoopLocals I w L) :
    assignStorageRef? ballotConfig
      { contract := ballotContract, locals := delegateTailGeneralStore I w L }
      (evm₀.setStorage s) .storage (aliasF "sender" "voted") (.bool true) =
        .ok ({ contract := ballotContract, locals := delegateTailGeneralStore I w L },
          evm₀.setStorage (delegateAfterVotedSlots s I)) := by
  rw [assignStorageRef?]
  simp only [resolveStorageRef_delegate_tail_senderField_afterDelegate_general
    (evm₀.setStorage s) I w L hL
    "voted" (.elem .bool) (by rfl), bind, EvalResult.bind, EvalResult.ofOption, pure]
  rw [show ballotConfig.storageBackend = solidityStorageBackend ballotStorageLayout from rfl]
  rw [storage_setStorage hex]
  rw [solidityStorageBackend_write_elem
    (loc := { slot := delegateSenderPackedSlot I, offset := 0, size := 1, hbound := by decide, type := .bool })
    (hloc := by rfl)
    (hstore := storageLocStore_bool_true_offset0' s (delegateSenderPackedSlot I))]
  simp [delegateAfterVotedSlots, delegateSenderVotedStoreAt, delegateSenderPackedAt]

theorem delegateAssignTailDelegate_general (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (w : UInt256) (L : Store) (hL : delegateLoopLocals I w L)
    (hcanon : w.toNat < EVM.addressModulus) :
    assignStorageRef? ballotConfig
      { contract := ballotContract, locals := delegateTailGeneralStore I w L }
      (evm₀.setStorage (delegateAfterVotedSlots s I)) .storage
      (aliasF "sender" "delegate") (delegateCurrentToValue w) =
        .ok ({ contract := ballotContract, locals := delegateTailGeneralStore I w L },
          evm₀.setStorage (delegateTailAfterSenderSlots s I w)) := by
  rw [assignStorageRef?]
  simp only [resolveStorageRef_delegate_tail_senderField_afterDelegate_general
    (evm₀.setStorage (delegateAfterVotedSlots s I)) I w L hL "delegate"
    (.elem .address) (by rfl),
    bind, EvalResult.bind, EvalResult.ofOption, pure]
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

theorem evalExpr_delegate_tail_delegate_weight_general (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (w : UInt256) (L : Store) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateTailGeneralStore I w L }
      (evm₀.setStorage s) (.storage (aliasF "delegate_" "weight")) =
        .ok (.int (Int.ofNat (delegateTailVoterWeightAt s w).toNat)) := by
  have hresolve := resolveStorageRef_delegate_tail_delegateField_general (evm₀.setStorage s) I w L "weight"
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

theorem evalExpr_delegate_tail_delegate_weight_ge_true_general (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (w : UInt256) (L : Store)
    (hweight : delegateTailVoterWeightAt s w ≠ ⟨0⟩) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateTailGeneralStore I w L }
      (evm₀.setStorage s) (.binary .ge (.storage (aliasF "delegate_" "weight")) (.intLit 1)) =
        .ok (.bool true) := by
  have hnat : 1 ≤ (delegateTailVoterWeightAt s w).toNat := by
    have hnz : (delegateTailVoterWeightAt s w).toNat ≠ 0 := by
      intro hz
      apply hweight
      apply u256_inj
      exact hz
    omega
  have hstorage := evalExpr_delegate_tail_delegate_weight_general hex s I w L
  simp [evalExpr?, EvalResult.bind, bind, pure, evalBinaryOp?, hstorage, hnat]

theorem evalExpr_delegate_tail_delegate_weight_ge_false_general (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (w : UInt256) (L : Store)
    (hweight : delegateTailVoterWeightAt s w = ⟨0⟩) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateTailGeneralStore I w L }
      (evm₀.setStorage s) (.binary .ge (.storage (aliasF "delegate_" "weight")) (.intLit 1)) =
        .ok (.bool false) := by
  have hstorage := evalExpr_delegate_tail_delegate_weight_general hex s I w L
  simp [evalExpr?, EvalResult.bind, bind, pure, evalBinaryOp?, hstorage, hweight]

theorem evalExpr_delegate_tail_delegate_voted_false_general (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (w : UInt256) (L : Store)
    (hzero : delegateTailVoterVotedByteAt s w = ⟨0⟩) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateTailGeneralStore I w L }
      (evm₀.setStorage s) (.storage (aliasF "delegate_" "voted")) = .ok (.bool false) := by
  have hresolve := resolveStorageRef_delegate_tail_delegateField_general (evm₀.setStorage s) I w L "voted"
    (.elem .bool) (by rfl)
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

theorem evalExpr_delegate_tail_delegate_voted_true_general (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (w : UInt256) (L : Store)
    (hnz : delegateTailVoterVotedByteAt s w ≠ ⟨0⟩) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateTailGeneralStore I w L }
      (evm₀.setStorage s) (.storage (aliasF "delegate_" "voted")) = .ok (.bool true) := by
  have hresolve := resolveStorageRef_delegate_tail_delegateField_general (evm₀.setStorage s) I w L "voted"
    (.elem .bool) (by rfl)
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

theorem evalExpr_delegate_tail_sender_weight_afterDelegate_general (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (w : UInt256) (L : Store) (hL : delegateLoopLocals I w L) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateTailGeneralStore I w L }
      (evm₀.setStorage s) (.storage (aliasF "sender" "weight")) =
        .ok (.int (Int.ofNat (delegateSenderWeightAt s I).toNat)) := by
  have hresolve := resolveStorageRef_delegate_tail_senderField_afterDelegate_general (evm₀.setStorage s) I w L hL
    "weight" (.elem (.int uint256Int)) (by rfl)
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

theorem evalExpr_delegate_tail_delegate_weight_add_general (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (w : UInt256) (L : Store) (hL : delegateLoopLocals I w L)
    (hfit :
      (delegateTailVoterWeightAt s w).toNat +
          (delegateSenderWeightAt s I).toNat < UInt256.size) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateTailGeneralStore I w L }
      (evm₀.setStorage s)
      (u256 (.binary .add (.storage (aliasF "delegate_" "weight"))
        (.storage (aliasF "sender" "weight")))) =
        .ok (.int (Int.ofNat (UInt256.add (delegateTailVoterWeightAt s w)
          (delegateSenderWeightAt s I)).toNat)) := by
  have hdel := evalExpr_delegate_tail_delegate_weight_general hex s I w L
  have hsender := evalExpr_delegate_tail_sender_weight_afterDelegate_general hex s I w L hL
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
    change ((delegateTailVoterWeightAt s w) + (delegateSenderWeightAt s I)).toNat =
      _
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

theorem evalExpr_delegate_tail_delegate_weight_add_revert_general
    (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv) (w : UInt256) (L : Store)
    (hL : delegateLoopLocals I w L)
    (hover : UInt256.size ≤
      (delegateTailVoterWeightAt s w).toNat +
        (delegateSenderWeightAt s I).toNat) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateTailGeneralStore I w L }
      (evm₀.setStorage s)
      (u256 (.binary .add (.storage (aliasF "delegate_" "weight"))
        (.storage (aliasF "sender" "weight")))) = .revert := by
  have hdel := evalExpr_delegate_tail_delegate_weight_general hex s I w L
  have hsender := evalExpr_delegate_tail_sender_weight_afterDelegate_general hex s I w L hL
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

theorem delegateAssignTailVoterWeight_general (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv)
    (w : UInt256) (L : Store) :
    assignStorageRef? ballotConfig
      { contract := ballotContract, locals := delegateTailGeneralStore I w L }
      (evm₀.setStorage (delegateTailAfterSenderSlots s I w)) .storage (aliasF "delegate_" "weight")
      (.int (Int.ofNat (delegateTailUpdatedVoterWeightAt s I w).toNat)) =
        .ok ({ contract := ballotContract, locals := delegateTailGeneralStore I w L },
          evm₀.setStorage (delegateTailFalseSuccessSlots s I w)) := by
  rw [assignStorageRef?]
  simp only [resolveStorageRef_delegate_tail_delegateField_general
    (evm₀.setStorage (delegateTailAfterSenderSlots s I w)) I w L "weight" (.elem (.int uint256Int)) (by rfl),
    bind, EvalResult.bind, EvalResult.ofOption, pure]
  rw [show ballotConfig.storageBackend = solidityStorageBackend ballotStorageLayout from rfl]
  rw [storage_setStorage hex]
  rw [solidityStorageBackend_write_elem
    (loc := wordLoc (delegateVoterSlot w)) (hloc := by rfl)
    (hstore := storageLocStore_uint256 _ (delegateVoterSlot w) (delegateTailUpdatedVoterWeightAt s I w))]
  simp [delegateTailFalseSuccessSlots]

theorem evalExpr_delegate_tail_delegate_vote_general (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (w : UInt256) (L : Store) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateTailGeneralStore I w L }
      (evm₀.setStorage s) (.storage (aliasF "delegate_" "vote")) =
        .ok (.int (Int.ofNat (delegateTailVoterVoteAt s w).toNat)) := by
  have hresolve := resolveStorageRef_delegate_tail_delegateField_general (evm₀.setStorage s) I w L "vote"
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

theorem evalStorageRef_delegate_tail_proposalCount_general (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (w : UInt256) (L : Store)
    (hbound :
      (delegateTailVoterVoteAt (delegateTailAfterSenderSlots s I w) w).toNat <
        (delegateTailProposalsLengthAt (delegateTailAfterSenderSlots s I w)).toNat) :
    evalStorageRef ballotConfig
      { contract := ballotContract, locals := delegateTailGeneralStore I w L }
      (evm₀.setStorage (delegateTailAfterSenderSlots s I w))
      (proposalF (.storage (aliasF "delegate_" "vote")) "voteCount") =
        .ok (delegateTailProposalCountEvaledRef s I w) := by
  have hvote :=
    evalExpr_delegate_tail_delegate_vote_general hex (delegateTailAfterSenderSlots s I w) I w L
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

theorem evalStorageRef_delegate_tail_proposalCount_revert_general
    (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv) (w : UInt256) (L : Store)
    (hbound :
      ¬ (delegateTailVoterVoteAt (delegateTailAfterSenderSlots s I w) w).toNat <
        (delegateTailProposalsLengthAt (delegateTailAfterSenderSlots s I w)).toNat) :
    evalStorageRef ballotConfig
      { contract := ballotContract, locals := delegateTailGeneralStore I w L }
      (evm₀.setStorage (delegateTailAfterSenderSlots s I w))
      (proposalF (.storage (aliasF "delegate_" "vote")) "voteCount") = .revert := by
  have hvote :=
    evalExpr_delegate_tail_delegate_vote_general hex (delegateTailAfterSenderSlots s I w) I w L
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

theorem evalExpr_delegate_tail_proposal_count_general (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (w : UInt256) (L : Store) (hL : delegateLoopLocals I w L)
    (hbound :
      (delegateTailVoterVoteAt (delegateTailAfterSenderSlots s I w) w).toNat <
        (delegateTailProposalsLengthAt (delegateTailAfterSenderSlots s I w)).toNat) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateTailGeneralStore I w L }
      (evm₀.setStorage (delegateTailAfterSenderSlots s I w))
      (.storage (proposalF (.storage (aliasF "delegate_" "vote")) "voteCount")) =
        .ok (.int (Int.ofNat (delegateTailProposalCountAt s I w).toNat)) := by
  have hbase :
      (delegateTailGeneralStore I w L).get?
          (proposalF (.storage (aliasF "delegate_" "vote")) "voteCount").base = none := by
    simpa [proposalF] using delegateTailGeneralStore_proposals I w L hL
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
        .int (Int.ofNat (delegateTailProposalCountAt s I w).toNat) := by
    rw [storage_setStorage hex]
    exact storageLocLoad_uint256 (delegateTailAfterSenderSlots s I w)
      (delegateTailProposalCountSlotAt s I w)
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .int uint256Int) (hbase := hbase)
    (her := evalStorageRef_delegate_tail_proposalCount_general hex s I w L hbound)
    (hty := hty) (hloc := hloc)]
  rw [hload]

theorem evalExpr_delegate_tail_proposal_count_add_general (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (w : UInt256) (L : Store) (hL : delegateLoopLocals I w L)
    (hbound :
      (delegateTailVoterVoteAt (delegateTailAfterSenderSlots s I w) w).toNat <
        (delegateTailProposalsLengthAt (delegateTailAfterSenderSlots s I w)).toNat)
    (hfit :
      (delegateTailProposalCountAt s I w).toNat +
          (delegateSenderWeightAt (delegateTailAfterSenderSlots s I w) I).toNat <
        UInt256.size) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateTailGeneralStore I w L }
      (evm₀.setStorage (delegateTailAfterSenderSlots s I w))
      (u256 (.binary .add
        (.storage (proposalF (.storage (aliasF "delegate_" "vote")) "voteCount"))
        (.storage (aliasF "sender" "weight")))) =
        .ok (.int (Int.ofNat (UInt256.add
          (delegateTailProposalCountAt s I w)
          (delegateSenderWeightAt (delegateTailAfterSenderSlots s I w) I)).toNat)) := by
  have hcount := evalExpr_delegate_tail_proposal_count_general hex s I w L hL hbound
  have hweight :=
    evalExpr_delegate_tail_sender_weight_afterDelegate_general hex (delegateTailAfterSenderSlots s I w) I w L hL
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

theorem evalExpr_delegate_tail_proposal_count_add_revert_general
    (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv) (w : UInt256) (L : Store)
    (hL : delegateLoopLocals I w L)
    (hbound :
      (delegateTailVoterVoteAt (delegateTailAfterSenderSlots s I w) w).toNat <
        (delegateTailProposalsLengthAt (delegateTailAfterSenderSlots s I w)).toNat)
    (hover : UInt256.size ≤
      (delegateTailProposalCountAt s I w).toNat +
        (delegateSenderWeightAt (delegateTailAfterSenderSlots s I w) I).toNat) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateTailGeneralStore I w L }
      (evm₀.setStorage (delegateTailAfterSenderSlots s I w))
      (u256 (.binary .add
        (.storage (proposalF (.storage (aliasF "delegate_" "vote")) "voteCount"))
        (.storage (aliasF "sender" "weight")))) = .revert := by
  have hcount := evalExpr_delegate_tail_proposal_count_general hex s I w L hL hbound
  have hweight :=
    evalExpr_delegate_tail_sender_weight_afterDelegate_general hex (delegateTailAfterSenderSlots s I w) I w L hL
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

theorem evalExpr_delegate_tail_proposal_count_add_oob_revert_general
    (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv) (w : UInt256) (L : Store)
    (hL : delegateLoopLocals I w L)
    (hbound :
      ¬ (delegateTailVoterVoteAt (delegateTailAfterSenderSlots s I w) w).toNat <
        (delegateTailProposalsLengthAt (delegateTailAfterSenderSlots s I w)).toNat) :
    evalExpr? ballotConfig { contract := ballotContract, locals := delegateTailGeneralStore I w L }
      (evm₀.setStorage (delegateTailAfterSenderSlots s I w))
      (u256 (.binary .add
        (.storage (proposalF (.storage (aliasF "delegate_" "vote")) "voteCount"))
        (.storage (aliasF "sender" "weight")))) = .revert := by
  have hrevert := evalStorageRef_delegate_tail_proposalCount_revert_general hex s I w L hbound
  have hbase :
      (delegateTailGeneralStore I w L).get?
          (proposalF (.storage (aliasF "delegate_" "vote")) "voteCount").base = none := by
    simpa [proposalF] using delegateTailGeneralStore_proposals I w L hL
  rw [u256, evalExpr?]
  simp only [evalExpr?, hbase, resolveStorageRef?, hrevert, EvalResult.bind, bind]

theorem delegateAssignTailProposalCount_general (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (w : UInt256) (L : Store) (hL : delegateLoopLocals I w L)
    (hbound :
      (delegateTailVoterVoteAt (delegateTailAfterSenderSlots s I w) w).toNat <
        (delegateTailProposalsLengthAt (delegateTailAfterSenderSlots s I w)).toNat)
    (_hfit :
      (delegateTailProposalCountAt s I w).toNat +
          (delegateSenderWeightAt (delegateTailAfterSenderSlots s I w) I).toNat <
        UInt256.size) :
    assignStorageRef? ballotConfig
      { contract := ballotContract, locals := delegateTailGeneralStore I w L }
      (evm₀.setStorage (delegateTailAfterSenderSlots s I w)) .storage
      (proposalF (.storage (aliasF "delegate_" "vote")) "voteCount")
      (.int (Int.ofNat (delegateTailUpdatedProposalCountAt s I w).toNat)) =
        .ok ({ contract := ballotContract, locals := delegateTailGeneralStore I w L },
          evm₀.setStorage (delegateTailTrueSuccessSlots s I w)) := by
  apply assignStorageRef_storage_scalar (hbackend := rfl) (hleaf := Or.inl ⟨_, rfl⟩) (er := delegateTailProposalCountEvaledRef s I w)
      (loc := wordLoc (delegateTailProposalCountSlotAt s I w))
      (ty := .elem (.int uint256Int))
      (hbase := by
        simpa [proposalF] using delegateTailGeneralStore_proposals I w L hL)
      (her := evalStorageRef_delegate_tail_proposalCount_general hex s I w L hbound)
      (hty := by simp [storageTypeAt?, delegateTailProposalCountEvaledRef, ballotContract,
        ballotStorageDecls, proposalStructTy, uint256St, storageTypeStep?])
      (hloc := by
        simp [delegateTailProposalCountEvaledRef,
          delegateTailProposalCountSlotAt_spec, u256_add_comm])
  exact storageLocStore_threaded hex (storageLocStore_uint256 _ _ _)

theorem ballotDelegateBodyReverts_tailDelegateWeight_general (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (w : UInt256) (L : Store)
    (hL : delegateLoopLocals I w L)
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
        (.ok { contract := ballotContract, locals := L } (evm₀.setStorage s)))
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
    (ExecStmt.letStorage (resolveStorageRef_delegate_tail_voter_general (evm₀.setStorage s) I w L hL)) ?_
  exact ExecBlock.consRevert
    (ExecStmt.requireFalse
      (evalExpr_delegate_tail_delegate_weight_ge_false_general hex s I w L hdelegateWeight))

theorem ballotDelegateBodyReturns_tailNotVoted_general (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (w : UInt256) (L : Store)
    (hL : delegateLoopLocals I w L)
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
        (.ok { contract := ballotContract, locals := L } (evm₀.setStorage s)))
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
      (.returned { contract := ballotContract, locals := delegateTailGeneralStore I w L }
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
  refine ExecBlock.consNormal
    (ExecStmt.letStorage (resolveStorageRef_delegate_tail_voter_general (evm₀.setStorage s) I w L hL)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue
      (evalExpr_delegate_tail_delegate_weight_ge_true_general hex s I w L hdelegateWeight)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa using hperm))
      (by simp [evalExpr?, pure]) (delegateAssignTailVoted_general hex s I w L hL)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa using hperm))
      (evalExpr_delegate_tail_to_afterDelegate_general (evm₀.setStorage (delegateAfterVotedSlots s I)) I w L hL)
      (delegateAssignTailDelegate_general hex s I w L hL hcanonTail)) ?_
  refine ExecBlock.consNormal ?_ ExecBlock.nil
  refine ExecStmt.iteFalse
    (evalExpr_delegate_tail_delegate_voted_false_general hex (delegateTailAfterSenderSlots s I w) I w L hdelegateNotVoted) ?_
  exact ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa using hperm))
      (evalExpr_delegate_tail_delegate_weight_add_general hex (delegateTailAfterSenderSlots s I w) I w L hL hfit)
      (delegateAssignTailVoterWeight_general hex s I w L)) ExecBlock.nil

/-- Static mode (after the delegation chain): the body halts at `sender.voted = true`. -/
theorem ballotDelegateBodyStatic_tail_general (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (w : UInt256) (L : Store)
    (hL : delegateLoopLocals I w L)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (hsrc : evm₀.executionEnv.source = I.source)
    (hcanonInit : (delegateToWord I).toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightAt s I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByteAt s I = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hwhile :
      ExecStmt ballotConfig { contract := ballotContract, locals := delegateWithSenderStore I  }
      (evm₀.setStorage s)
        (.while (.binary .ne (.storage (voterF (.var "to") "delegate")) zeroAddr)
          [ .assign .localVar { base := "to" } (.storage (voterF (.var "to") "delegate")),
            .require (.binary .ne (.var "to") sender) ])
        (.ok { contract := ballotContract, locals := L } (evm₀.setStorage s)))
    (hdelegateWeight : delegateTailVoterWeightAt s w ≠ ⟨0⟩)
    (hperm : evm₀.executionEnv.perm = false) :
    ExecTransitionBody ballotConfig ballotContract (evm₀.setStorage s)
      (delegateStore I)
      delegateTransition.body .staticViolation := by
  refine ExecFuncBody.execBlockStatic ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true (by simpa using hwv))) ?_
  refine ExecBlock.consNormal (ExecStmt.letStorage (resolveStorageRef_delegate_sender (evm₀.setStorage s) I (by simpa using hsrc))) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_sender_weight_zero_false hex s I hweight)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_sender_not_voted_true hex s I hvoted)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_delegate_to_ne_sender_true (evm₀.setStorage s) I (by simpa using hsrc) hcanonInit hnotself)) ?_
  refine ExecBlock.consNormal hwhile ?_
  refine ExecBlock.consNormal
    (ExecStmt.letStorage (resolveStorageRef_delegate_tail_voter_general (evm₀.setStorage s) I w L hL)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue
      (evalExpr_delegate_tail_delegate_weight_ge_true_general hex s I w L hdelegateWeight)) ?_
  exact ExecBlock.consStatic
    (ExecStmt.assignStatic (by simp [evalExpr?, pure]) (delegateAssignTailVoted_general hex s I w L hL)
      (by simpa using hperm))

theorem ballotDelegateBodyReverts_tailNotVotedOverflow_general
    (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv) (w : UInt256) (L : Store)
    (hL : delegateLoopLocals I w L)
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
        (.ok { contract := ballotContract, locals := L } (evm₀.setStorage s)))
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
  refine ExecBlock.consNormal
    (ExecStmt.letStorage (resolveStorageRef_delegate_tail_voter_general (evm₀.setStorage s) I w L hL)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue
      (evalExpr_delegate_tail_delegate_weight_ge_true_general hex s I w L hdelegateWeight)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa using hperm))
      (by simp [evalExpr?, pure]) (delegateAssignTailVoted_general hex s I w L hL)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa using hperm))
      (evalExpr_delegate_tail_to_afterDelegate_general (evm₀.setStorage (delegateAfterVotedSlots s I)) I w L hL)
      (delegateAssignTailDelegate_general hex s I w L hL hcanonTail)) ?_
  refine ExecBlock.consRevert ?_
  refine ExecStmt.iteFalse
    (evalExpr_delegate_tail_delegate_voted_false_general hex (delegateTailAfterSenderSlots s I w) I w L hdelegateNotVoted) ?_
  exact ExecBlock.consRevert (ExecStmt.assignExprRevert
    (evalExpr_delegate_tail_delegate_weight_add_revert_general hex (delegateTailAfterSenderSlots s I w) I w L hL hover))

theorem ballotDelegateBodyReturns_tailVoted_general (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (w : UInt256) (L : Store)
    (hL : delegateLoopLocals I w L)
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
        (.ok { contract := ballotContract, locals := L } (evm₀.setStorage s)))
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
      (.returned { contract := ballotContract, locals := delegateTailGeneralStore I w L }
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
  refine ExecBlock.consNormal
    (ExecStmt.letStorage (resolveStorageRef_delegate_tail_voter_general (evm₀.setStorage s) I w L hL)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue
      (evalExpr_delegate_tail_delegate_weight_ge_true_general hex s I w L hdelegateWeight)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa using hperm))
      (by simp [evalExpr?, pure]) (delegateAssignTailVoted_general hex s I w L hL)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa using hperm))
      (evalExpr_delegate_tail_to_afterDelegate_general (evm₀.setStorage (delegateAfterVotedSlots s I)) I w L hL)
      (delegateAssignTailDelegate_general hex s I w L hL hcanonTail)) ?_
  refine ExecBlock.consNormal ?_ ExecBlock.nil
  refine ExecStmt.iteTrue
    (evalExpr_delegate_tail_delegate_voted_true_general hex (delegateTailAfterSenderSlots s I w) I w L hdelegateVoted) ?_
  exact ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa using hperm))
      (evalExpr_delegate_tail_proposal_count_add_general hex s I w L hL hbound hfit)
      (delegateAssignTailProposalCount_general hex s I w L hL hbound hfit)) ExecBlock.nil

theorem ballotDelegateBodyReverts_tailVotedOob_general (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (w : UInt256) (L : Store)
    (hL : delegateLoopLocals I w L)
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
        (.ok { contract := ballotContract, locals := L } (evm₀.setStorage s)))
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
  refine ExecBlock.consNormal
    (ExecStmt.letStorage (resolveStorageRef_delegate_tail_voter_general (evm₀.setStorage s) I w L hL)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue
      (evalExpr_delegate_tail_delegate_weight_ge_true_general hex s I w L hdelegateWeight)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa using hperm))
      (by simp [evalExpr?, pure]) (delegateAssignTailVoted_general hex s I w L hL)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa using hperm))
      (evalExpr_delegate_tail_to_afterDelegate_general (evm₀.setStorage (delegateAfterVotedSlots s I)) I w L hL)
      (delegateAssignTailDelegate_general hex s I w L hL hcanonTail)) ?_
  refine ExecBlock.consRevert ?_
  refine ExecStmt.iteTrue
    (evalExpr_delegate_tail_delegate_voted_true_general hex (delegateTailAfterSenderSlots s I w) I w L hdelegateVoted) ?_
  exact ExecBlock.consRevert (ExecStmt.assignExprRevert
    (evalExpr_delegate_tail_proposal_count_add_oob_revert_general hex s I w L hL hbound))

theorem ballotDelegateBodyReverts_tailVotedOverflow_general (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (w : UInt256) (L : Store)
    (hL : delegateLoopLocals I w L)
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
        (.ok { contract := ballotContract, locals := L } (evm₀.setStorage s)))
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
  refine ExecBlock.consNormal
    (ExecStmt.letStorage (resolveStorageRef_delegate_tail_voter_general (evm₀.setStorage s) I w L hL)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue
      (evalExpr_delegate_tail_delegate_weight_ge_true_general hex s I w L hdelegateWeight)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa using hperm))
      (by simp [evalExpr?, pure]) (delegateAssignTailVoted_general hex s I w L hL)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa using hperm))
      (evalExpr_delegate_tail_to_afterDelegate_general (evm₀.setStorage (delegateAfterVotedSlots s I)) I w L hL)
      (delegateAssignTailDelegate_general hex s I w L hL hcanonTail)) ?_
  refine ExecBlock.consRevert ?_
  refine ExecStmt.iteTrue
    (evalExpr_delegate_tail_delegate_voted_true_general hex (delegateTailAfterSenderSlots s I w) I w L hdelegateVoted) ?_
  exact ExecBlock.consRevert (ExecStmt.assignExprRevert
    (evalExpr_delegate_tail_proposal_count_add_revert_general hex s I w L hL hbound hover))



end Stele

end Ballot
