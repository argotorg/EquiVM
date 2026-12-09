import Reasoning.Storage
import Reasoning.WordArithmetic
import Examples.Ballot.Common
import Examples.Ballot.Proposals
import Reasoning.SteleBody
import Mathlib.Data.Nat.Bitwise

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000
set_option maxHeartbeats 1000000

namespace Ballot

/-! ## `vote(uint256)` -/

abbrev voteProposalWord (I : ExecutionEnv) : UInt256 := calldataWord I.calldata 4

abbrev voteProposalValue (I : ExecutionEnv) : Value :=
  .int (Int.ofNat (voteProposalWord I).toNat)

abbrev voteStore (I : ExecutionEnv) : Store :=
  (∅ : Store).insert "proposal" (voteProposalValue I)

abbrev voteSourceWord (I : ExecutionEnv) : UInt256 :=
  UInt256.ofNat I.source.val

def voteSenderSlot (I : ExecutionEnv) : UInt256 :=
  voterBase (.address I.source)

def voteSenderPackedSlot (I : ExecutionEnv) : UInt256 :=
  voteSenderSlot I + ⟨1⟩

def voteSenderVoteSlot (I : ExecutionEnv) : UInt256 :=
  voteSenderSlot I + ⟨2⟩

def voteProposalCountSlot (I : ExecutionEnv) : UInt256 :=
  UInt256.mul (voteProposalWord I) ⟨2⟩ + proposalsDataBase + ⟨1⟩

def voteSenderWeightWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD (voteSenderSlot I) ⟨0⟩)

def voteSenderPackedWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD (voteSenderPackedSlot I) ⟨0⟩)

def voteSenderVotedByte (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.land (voteSenderPackedWord σ I) ⟨255⟩

def voteProposalsLengthWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨2⟩ ⟨0⟩)

def voteProposalCountWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD (voteProposalCountSlot I) ⟨0⟩)

def voteSenderVotedStoreWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.lor (UInt256.land (voteSenderPackedWord σ I) (UInt256.lnot ⟨255⟩)) ⟨1⟩

def voteProposalsLengthAt (s : SlotMap) : UInt256 :=
  s.load ⟨2⟩

def voteSenderWeightAt (s : SlotMap) (I : ExecutionEnv) : UInt256 :=
  s.load (voteSenderSlot I)

def voteSenderPackedAt (s : SlotMap) (I : ExecutionEnv) : UInt256 :=
  s.load (voteSenderPackedSlot I)

def voteSenderVotedByteAt (s : SlotMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.land (voteSenderPackedAt s I) ⟨255⟩

def voteProposalCountAt (s : SlotMap) (I : ExecutionEnv) : UInt256 :=
  s.load (voteProposalCountSlot I)

def voteSenderVotedStoreAt (s : SlotMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.lor (UInt256.land (voteSenderPackedAt s I) (UInt256.lnot ⟨255⟩)) ⟨1⟩

/-- The storage map after `sender.voted = true`. -/
def voteAfterVotedSlots (s : SlotMap) (I : ExecutionEnv) : SlotMap :=
  s.store (voteSenderPackedSlot I) (voteSenderVotedStoreAt s I)

/-- The storage map after `sender.vote = proposal`. -/
def voteAfterVoteSlots (s : SlotMap) (I : ExecutionEnv) : SlotMap :=
  (voteAfterVotedSlots s I).store (voteSenderVoteSlot I) (voteProposalWord I)

def voteUpdatedProposalCountAt (s : SlotMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.add (voteProposalCountAt (voteAfterVoteSlots s I) I)
    (voteSenderWeightAt (voteAfterVoteSlots s I) I)

/-- The storage map after `proposals[proposal].voteCount += sender.weight`. -/
def voteFinalSlots (s : SlotMap) (I : ExecutionEnv) : SlotMap :=
  (voteAfterVoteSlots s I).store (voteProposalCountSlot I)
    (voteUpdatedProposalCountAt s I)

def voteAfterVotedMap (σ : AccountMap) (I : ExecutionEnv) : AccountMap :=
  sstoreAccountMap I.codeOwner σ (voteSenderPackedSlot I) (voteSenderVotedStoreWord σ I)

def voteAfterVoteMap (σ : AccountMap) (I : ExecutionEnv) : AccountMap :=
  sstoreAccountMap I.codeOwner (voteAfterVotedMap σ I) (voteSenderVoteSlot I) (voteProposalWord I)

def voteUpdatedProposalCount (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.add (voteProposalCountWord (voteAfterVoteMap σ I) I)
    (voteSenderWeightWord (voteAfterVoteMap σ I) I)

def voteSuccessMap (σ : AccountMap) (I : ExecutionEnv) : AccountMap :=
  sstoreAccountMap I.codeOwner (voteAfterVoteMap σ I) (voteProposalCountSlot I)
    (voteUpdatedProposalCount σ I)

def voteSenderEvaledRef (I : ExecutionEnv) (field : Ident) : EvaledStorageRef :=
  { base := "voters", steps := [.mindex (.address I.source), .field field] }

def voteSenderBaseEvaledRef (I : ExecutionEnv) : EvaledStorageRef :=
  { base := "voters", steps := [.mindex (.address I.source)] }

def voteProposalCountEvaledRef (I : ExecutionEnv) : EvaledStorageRef :=
  { base := "proposals",
    steps := [.aindex (.int (Int.ofNat (voteProposalWord I).toNat)), .field "voteCount"] }

abbrev voteAliasStore (I : ExecutionEnv) : Store :=
  (voteStore I).insert "sender" (.storageRef (voteSenderBaseEvaledRef I) voterStructTy)

theorem voteSourceWord_toNat (I : ExecutionEnv) :
    (voteSourceWord I).toNat = I.source.val := by
  unfold voteSourceWord
  exact ulit_toNat' _ (lt_of_lt_of_le I.source.isLt
    (show AccountAddress.size ≤ UInt256.size from by decide))

theorem voteSenderSlot_eq_hash (I : ExecutionEnv) :
    voteSenderSlot I =
      uInt256OfByteArray (KEC (UInt256.toByteArray (voteSourceWord I) ++
        UInt256.toByteArray (⟨1⟩ : UInt256))) := by
  unfold voteSenderSlot voterBase mapSlot
  rw [show keyValueToWord (.address I.source) = voteSourceWord I by
    simpa [voteSourceWord] using keyValueToWord_address I.source]

theorem voteProposalCountSlot_spec (I : ExecutionEnv) :
    voteProposalCountSlot I =
      proposalElemSlot (.int (Int.ofNat (voteProposalWord I).toNat)) + ⟨1⟩ := by
  unfold voteProposalCountSlot proposalElemSlot
  rw [keyValueToWord_uint256, u256_mul_two_ofNat]
  rw [u256_add_comm (UInt256.ofNat ((voteProposalWord I).toNat * 2)) proposalsDataBase]

theorem ballotDecode_vote_ok {I : ExecutionEnv}
    (hsz36 : 36 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4) :
    decodeCalldata (voteTransition.params.map Param.name)
      (transitionSignature voteTransition).paramTypes I.calldata = some (voteStore I) := by
  show decodeCalldata ["proposal"] [uint256] I.calldata = some (voteStore I)
  simpa [voteStore, voteProposalValue, voteProposalWord, uint256, calldataWord]
    using decodeCalldata_uint256_ok (cd := I.calldata) (x := "proposal") hsz36 hbig

theorem ballotDecode_vote_none_short {I : ExecutionEnv} (hshort : I.calldata.size < 36) :
    decodeCalldata (voteTransition.params.map Param.name)
      (transitionSignature voteTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["proposal"] [uint256] I.calldata = none
  simpa [uint256] using decodeCalldata_uint256_none_short (cd := I.calldata)
    (x := "proposal") hshort

theorem ballotDecode_vote_none_huge {I : ExecutionEnv}
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size) :
    decodeCalldata (voteTransition.params.map Param.name)
      (transitionSignature voteTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["proposal"] [uint256] I.calldata = none
  simpa [uint256] using decodeCalldata_uint256_none_huge (cd := I.calldata)
    (x := "proposal") hbig

/-! ### Local storage/source helpers -/


theorem evalStorageRef_vote_sender (evm : EVM.State) (I : ExecutionEnv)
    (hsource : evm.executionEnv.source = I.source) :
    evalStorageRef ballotConfig { contract := ballotContract, locals := voteStore I } evm
      (voterRef sender) = .ok (voteSenderBaseEvaledRef I) := by
  simp only [evalStorageRef, evalStorageRefSteps, evalStorageRefStep, voterRef, sender,
    evalExpr?, envValue, valueToKey?, EvalResult.bind, EvalResult.ofOption, bind, pure]
  rw [hsource]
  rfl

theorem resolveStorageRef_vote_sender (evm : EVM.State) (I : ExecutionEnv)
    (hsource : evm.executionEnv.source = I.source) :
    resolveStorageRef? ballotConfig { contract := ballotContract, locals := voteStore I } evm
      (voterRef sender) = .ok (voteSenderBaseEvaledRef I, voterStructTy) := by
  unfold resolveStorageRef?
  rw [show (voteStore I).get? (voterRef sender).base = none by simp [voteStore, voterRef]]
  rw [evalStorageRef_vote_sender evm I hsource]
  simp [storageTypeAt?, voteSenderBaseEvaledRef, ballotContract, ballotStorageDecls, voterStructTy,
    storageTypeStep?, EvalResult.ofOption, EvalResult.bind, bind, pure]

theorem resolveStorageRef_vote_senderField (evm : EVM.State) (I : ExecutionEnv)
    (field : Ident) (ty : StorageType)
    (hty : storageTypeStep? voterStructTy (.field field) = some ty) :
    resolveStorageRef? ballotConfig { contract := ballotContract, locals := voteAliasStore I } evm
      (aliasF "sender" field) = .ok (voteSenderEvaledRef I field, ty) := by
  simp [resolveStorageRef?, evalStorageRefFrom?, evalStorageRefStep, aliasF, voteAliasStore,
    voteSenderBaseEvaledRef, voteSenderEvaledRef, EvalResult.bind, EvalResult.ofOption, bind,
    pure, hty]

theorem resolveStorageRef_vote_senderWeight (evm : EVM.State) (I : ExecutionEnv) :
    resolveStorageRef? ballotConfig { contract := ballotContract, locals := voteAliasStore I } evm
      (aliasF "sender" "weight") =
        .ok (voteSenderEvaledRef I "weight", .elem (.int uint256Int)) := by
  exact resolveStorageRef_vote_senderField evm I "weight" (.elem (.int uint256Int))
    (by simp [storageTypeStep?, voterStructTy, uint256St])

theorem resolveStorageRef_vote_senderVoted (evm : EVM.State) (I : ExecutionEnv) :
    resolveStorageRef? ballotConfig { contract := ballotContract, locals := voteAliasStore I } evm
      (aliasF "sender" "voted") =
        .ok (voteSenderEvaledRef I "voted", .elem .bool) := by
  exact resolveStorageRef_vote_senderField evm I "voted" (.elem .bool)
    (by simp [storageTypeStep?, voterStructTy, boolSt])

theorem resolveStorageRef_vote_senderVote (evm : EVM.State) (I : ExecutionEnv) :
    resolveStorageRef? ballotConfig { contract := ballotContract, locals := voteAliasStore I } evm
      (aliasF "sender" "vote") =
        .ok (voteSenderEvaledRef I "vote", .elem (.int uint256Int)) := by
  exact resolveStorageRef_vote_senderField evm I "vote" (.elem (.int uint256Int))
    (by simp [storageTypeStep?, voterStructTy, uint256St])

theorem evalExpr_vote_proposal (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? ballotConfig { contract := ballotContract, locals := voteAliasStore I } evm
      (.var "proposal") = .ok (voteProposalValue I) := by
  have hproposalGet : (voteAliasStore I).get? "proposal" = some (voteProposalValue I) := by
    unfold voteAliasStore
    rw [store_get_ne]
    · exact store_get_self ∅ "proposal" (voteProposalValue I)
    · decide
  rw [evalExpr?]
  change EvalResult.ofOption EvalError.unboundVariable
      ((voteAliasStore I).get? "proposal") = .ok (voteProposalValue I)
  rw [hproposalGet]
  rfl

section Stele

variable {evm₀ : EVM.State}

theorem evalExpr_vote_sender_weight (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) :
    evalExpr? ballotConfig { contract := ballotContract, locals := voteAliasStore I }
      (evm₀.setStorage s) (.storage (aliasF "sender" "weight")) =
        .ok (.int (Int.ofNat (voteSenderWeightAt s I).toNat)) := by
  have hresolve := resolveStorageRef_vote_senderWeight (evm₀.setStorage s) I
  have hread :
      ballotConfig.storageBackend.read (voteSenderEvaledRef I "weight")
        (.elem (.int uint256Int)) (evm₀.setStorage s).storage =
        .ok (.int (Int.ofNat (voteSenderWeightAt s I).toNat)) := by
    rw [readStorage?_elem (hbackend := rfl) (hloc := by rfl)]
    change EvalResult.ok (storageLocLoad (evm₀.setStorage s).storage
      (uint256Loc (voteSenderSlot I))) = _
    rw [storage_setStorage hex, storageLocLoad_uint256]
    rfl
  rw [evalExpr?]
  simp only [hresolve, hread, bind, EvalResult.bind]

theorem evalExpr_vote_sender_weight_ne_zero_true (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (hweight : voteSenderWeightAt s I ≠ ⟨0⟩) :
    evalExpr? ballotConfig { contract := ballotContract, locals := voteAliasStore I }
      (evm₀.setStorage s)
      (.binary .ne (.storage (aliasF "sender" "weight")) (.intLit 0)) = .ok (.bool true) := by
  have hstorage := evalExpr_vote_sender_weight hex s I
  have hnat : (voteSenderWeightAt s I).toNat ≠ 0 := by
    intro hz
    apply hweight
    apply u256_inj
    exact hz
  simp [EvalResult.bind, bind, pure, hstorage, evalExpr?, evalBinaryOp?, hnat]

theorem evalExpr_vote_sender_weight_ne_zero_false (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (hweight : voteSenderWeightAt s I = ⟨0⟩) :
    evalExpr? ballotConfig { contract := ballotContract, locals := voteAliasStore I }
      (evm₀.setStorage s)
      (.binary .ne (.storage (aliasF "sender" "weight")) (.intLit 0)) = .ok (.bool false) := by
  have hstorage := evalExpr_vote_sender_weight hex s I
  simp [EvalResult.bind, bind, pure, hstorage, evalExpr?, evalBinaryOp?, hweight]

theorem evalExpr_vote_sender_voted_false (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (hvoted : voteSenderVotedByteAt s I = ⟨0⟩) :
    evalExpr? ballotConfig { contract := ballotContract, locals := voteAliasStore I }
      (evm₀.setStorage s) (.storage (aliasF "sender" "voted")) =
        .ok (.bool false) := by
  have hresolve := resolveStorageRef_vote_senderVoted (evm₀.setStorage s) I
  have hread :
      ballotConfig.storageBackend.read (voteSenderEvaledRef I "voted") (.elem .bool)
        (evm₀.setStorage s).storage = .ok (.bool false) := by
    rw [show ballotConfig.storageBackend = solidityStorageBackend ballotStorageLayout from rfl,
      solidityStorageBackend_read_elem (hloc := by rfl)]
    change EvalResult.ok (storageLocLoad (evm₀.setStorage s).storage
        { slot := voteSenderPackedSlot I, offset := 0, size := 1, hbound := _, type := .bool }) =
      EvalResult.ok (Value.bool false)
    rw [storage_setStorage hex, storageLocLoad_bool_offset0_false' s (voteSenderPackedSlot I)
      hvoted]
  rw [evalExpr?]
  simp only [hresolve, hread, bind, EvalResult.bind]

theorem evalExpr_vote_sender_voted_true (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (hvoted : voteSenderVotedByteAt s I ≠ ⟨0⟩) :
    evalExpr? ballotConfig { contract := ballotContract, locals := voteAliasStore I }
      (evm₀.setStorage s) (.storage (aliasF "sender" "voted")) =
        .ok (.bool true) := by
  have hresolve := resolveStorageRef_vote_senderVoted (evm₀.setStorage s) I
  have hread :
      ballotConfig.storageBackend.read (voteSenderEvaledRef I "voted") (.elem .bool)
        (evm₀.setStorage s).storage = .ok (.bool true) := by
    rw [show ballotConfig.storageBackend = solidityStorageBackend ballotStorageLayout from rfl,
      solidityStorageBackend_read_elem (hloc := by rfl)]
    change EvalResult.ok (storageLocLoad (evm₀.setStorage s).storage
        { slot := voteSenderPackedSlot I, offset := 0, size := 1, hbound := _, type := .bool }) =
      EvalResult.ok (Value.bool true)
    rw [storage_setStorage hex, storageLocLoad_bool_offset0_true' s (voteSenderPackedSlot I)
      hvoted]
  rw [evalExpr?]
  simp only [hresolve, hread, bind, EvalResult.bind]

theorem evalExpr_vote_sender_not_voted_true (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (hvoted : voteSenderVotedByteAt s I = ⟨0⟩) :
    evalExpr? ballotConfig { contract := ballotContract, locals := voteAliasStore I }
      (evm₀.setStorage s) (.unary .not (.storage (aliasF "sender" "voted"))) =
        .ok (.bool true) := by
  have hstorage := evalExpr_vote_sender_voted_false hex s I hvoted
  simp [evalExpr?, EvalResult.bind, EvalResult.ofOption, bind, hstorage, evalUnaryOp?]

theorem evalExpr_vote_sender_not_voted_false (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (hvoted : voteSenderVotedByteAt s I ≠ ⟨0⟩) :
    evalExpr? ballotConfig { contract := ballotContract, locals := voteAliasStore I }
      (evm₀.setStorage s) (.unary .not (.storage (aliasF "sender" "voted"))) =
        .ok (.bool false) := by
  have hstorage := evalExpr_vote_sender_voted_true hex s I hvoted
  simp [evalExpr?, EvalResult.bind, EvalResult.ofOption, bind, hstorage, evalUnaryOp?]

theorem voteArrayIndexInBounds_ok (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv)
    (hbound : (voteProposalWord I).toNat < (voteProposalsLengthAt s).toNat) :
    arrayIndexInBounds? ballotConfig.storageBackend
      (evm₀.setStorage s).storage ballotContract.storage "proposals" []
      (.int (Int.ofNat (voteProposalWord I).toNat)) = .ok () := by
  have hboundStorage :
      (voteProposalWord I).toNat <
        UInt256.toNat ((evm₀.setStorage s).storage.load ⟨2⟩) := by
    rw [storage_setStorage hex]
    exact hbound
  simp [arrayIndexInBounds?, storageTypeAt?, ballotContract, ballotStorageDecls]
  rw [ballotProposalsLength]
  simp only [if_pos hboundStorage]

theorem voteArrayIndexInBounds_revert (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (hbound : ¬ (voteProposalWord I).toNat < (voteProposalsLengthAt s).toNat) :
    arrayIndexInBounds? ballotConfig.storageBackend
      (evm₀.setStorage s).storage ballotContract.storage "proposals" []
      (.int (Int.ofNat (voteProposalWord I).toNat)) = .revert := by
  have hboundStorage :
      ¬ (voteProposalWord I).toNat <
        UInt256.toNat ((evm₀.setStorage s).storage.load ⟨2⟩) := by
    rw [storage_setStorage hex]
    exact hbound
  simp [arrayIndexInBounds?, storageTypeAt?, ballotContract, ballotStorageDecls]
  rw [ballotProposalsLength]
  simp only [if_neg hboundStorage]

theorem evalStorageRef_vote_proposalCount (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (hbound : (voteProposalWord I).toNat < (voteProposalsLengthAt s).toNat) :
    evalStorageRef ballotConfig { contract := ballotContract, locals := voteAliasStore I }
      (evm₀.setStorage s)
      (proposalF (.var "proposal") "voteCount") = .ok (voteProposalCountEvaledRef I) := by
  have hproposal := evalExpr_vote_proposal (evm₀.setStorage s) I
  have hboundsOk := voteArrayIndexInBounds_ok hex s I hbound
  simp only [proposalF, evalStorageRef, evalStorageRefSteps.eq_def, evalStorageRefStep.eq_def,
    hproposal, voteProposalValue, valueToKey?, EvalResult.ofOption, EvalResult.bind, bind, pure,
    List.nil_append]
  rw [hboundsOk]
  simp [voteProposalCountEvaledRef]

theorem evalStorageRef_vote_proposalCount_revert (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (hbound : ¬ (voteProposalWord I).toNat < (voteProposalsLengthAt s).toNat) :
    evalStorageRef ballotConfig { contract := ballotContract, locals := voteAliasStore I }
      (evm₀.setStorage s)
      (proposalF (.var "proposal") "voteCount") = .revert := by
  have hproposal := evalExpr_vote_proposal (evm₀.setStorage s) I
  have hboundsRevert := voteArrayIndexInBounds_revert hex s I hbound
  simp only [proposalF, evalStorageRef, evalStorageRefSteps.eq_def, evalStorageRefStep.eq_def,
    hproposal, voteProposalValue, valueToKey?, EvalResult.ofOption, EvalResult.bind, bind, pure,
    List.nil_append]
  rw [hboundsRevert]

theorem evalExpr_vote_proposal_count (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (hbound : (voteProposalWord I).toNat < (voteProposalsLengthAt s).toNat) :
    evalExpr? ballotConfig { contract := ballotContract, locals := voteAliasStore I }
      (evm₀.setStorage s) (.storage (proposalF (.var "proposal") "voteCount")) =
        .ok (.int (Int.ofNat (voteProposalCountAt s I).toNat)) := by
  have hbase : (voteAliasStore I).get? (proposalF (.var "proposal") "voteCount").base = none := by
    simp [voteAliasStore, voteStore, proposalF]
  have hty :
      storageTypeAt? ballotContract.storage (voteProposalCountEvaledRef I) =
        some (.elem (.int uint256Int)) := by
    simp [voteProposalCountEvaledRef, storageTypeAt?, storageTypeStep?, ballotContract,
      ballotStorageDecls, proposalStructTy, uint256St]
  have hloc :
      ballotConfig.storageBackend.locate? (voteProposalCountEvaledRef I) =
        some (.leaf (wordLoc (voteProposalCountSlot I))) := by
    simp [voteProposalCountEvaledRef, ballotConfig,
      voteProposalCountSlot_spec, u256_add_comm]
  have hload :
      storageLocLoad (evm₀.setStorage s).storage
          (wordLoc (voteProposalCountSlot I)) =
        .int (Int.ofNat (voteProposalCountAt s I).toNat) := by
    rw [storage_setStorage hex]
    exact storageLocLoad_uint256 s (voteProposalCountSlot I)
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .int uint256Int) (hbase := hbase)
    (her := evalStorageRef_vote_proposalCount hex s I hbound) (hty := hty) (hloc := hloc)]
  simpa using congrArg EvalResult.ok hload

theorem evalExpr_vote_proposal_count_add (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (hbound : (voteProposalWord I).toNat < (voteProposalsLengthAt s).toNat)
    (hfit : (voteProposalCountAt s I).toNat + (voteSenderWeightAt s I).toNat <
      UInt256.size) :
    evalExpr? ballotConfig { contract := ballotContract, locals := voteAliasStore I }
      (evm₀.setStorage s)
      (u256 (.binary .add (.storage (proposalF (.var "proposal") "voteCount"))
        (.storage (aliasF "sender" "weight")))) =
        .ok (.int (Int.ofNat (UInt256.add (voteProposalCountAt s I)
          (voteSenderWeightAt s I)).toNat)) := by
  have hcount := evalExpr_vote_proposal_count hex s I hbound
  have hweight := evalExpr_vote_sender_weight hex s I
  have hlt : ¬ Int.ofNat ((voteProposalCountAt s I).toNat +
      (voteSenderWeightAt s I).toNat) ≥ (2 : Int) ^ 256 := by
    exact not_le.mpr (Int.ofNat_lt.mpr (by simpa [UInt256.size] using hfit))
  have hnonneg : ¬ Int.ofNat ((voteProposalCountAt s I).toNat +
      (voteSenderWeightAt s I).toNat) < 0 := by
    exact not_lt.mpr (Int.natCast_nonneg _)
  have hadd :
      Int.ofNat ((voteProposalCountAt s I).toNat) +
        Int.ofNat ((voteSenderWeightAt s I).toNat) =
          Int.ofNat ((voteProposalCountAt s I).toNat +
            (voteSenderWeightAt s I).toNat) := by
    exact (Int.natCast_add _ _).symm
  have hword :
      (UInt256.add (voteProposalCountAt s I) (voteSenderWeightAt s I)).toNat =
        (voteProposalCountAt s I).toNat + (voteSenderWeightAt s I).toNat := by
    change ((voteProposalCountAt s I) + (voteSenderWeightAt s I)).toNat =
      (voteProposalCountAt s I).toNat + (voteSenderWeightAt s I).toNat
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

theorem evalExpr_vote_proposal_count_add_revert (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (hbound : (voteProposalWord I).toNat < (voteProposalsLengthAt s).toNat)
    (hover : UInt256.size ≤
      (voteProposalCountAt s I).toNat + (voteSenderWeightAt s I).toNat) :
    evalExpr? ballotConfig { contract := ballotContract, locals := voteAliasStore I }
      (evm₀.setStorage s)
      (u256 (.binary .add (.storage (proposalF (.var "proposal") "voteCount"))
        (.storage (aliasF "sender" "weight")))) = .revert := by
  have hcount := evalExpr_vote_proposal_count hex s I hbound
  have hweight := evalExpr_vote_sender_weight hex s I
  have hge : Int.ofNat ((voteProposalCountAt s I).toNat +
      (voteSenderWeightAt s I).toNat) ≥ (2 : Int) ^ 256 := by
    rw [UInt256.size] at hover
    exact Int.ofNat_le.mpr hover
  have hnonneg : ¬ Int.ofNat ((voteProposalCountAt s I).toNat +
      (voteSenderWeightAt s I).toNat) < 0 := by
    exact not_lt.mpr (Int.natCast_nonneg _)
  have hadd :
      Int.ofNat ((voteProposalCountAt s I).toNat) +
        Int.ofNat ((voteSenderWeightAt s I).toNat) =
          Int.ofNat ((voteProposalCountAt s I).toNat +
            (voteSenderWeightAt s I).toNat) := by
    exact (Int.natCast_add _ _).symm
  simp [u256, evalExpr?, EvalResult.bind, bind, hcount, hweight, evalBinaryOp?, uint256Int,
    hadd]
  intro _
  exact_mod_cast hover

theorem voteAssignVoted (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv) :
    assignStorageRef? ballotConfig { contract := ballotContract, locals := voteAliasStore I }
      (evm₀.setStorage s) .storage (aliasF "sender" "voted") (.bool true) =
        .ok ({ contract := ballotContract, locals := voteAliasStore I },
          evm₀.setStorage (voteAfterVotedSlots s I)) := by
  rw [assignStorageRef?]
  simp only [resolveStorageRef_vote_senderVoted (evm₀.setStorage s) I, bind,
    EvalResult.bind, EvalResult.ofOption, pure]
  rw [show ballotConfig.storageBackend = solidityStorageBackend ballotStorageLayout from rfl]
  rw [storage_setStorage hex]
  rw [solidityStorageBackend_write_elem
    (loc := { slot := voteSenderPackedSlot I, offset := 0, size := 1, hbound := by decide, type := .bool })
    (hloc := by rfl)
    (hstore := storageLocStore_bool_true_offset0' s (voteSenderPackedSlot I))]
  simp [voteAfterVotedSlots, voteSenderVotedStoreAt, voteSenderPackedAt]

theorem voteAssignVote (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv) :
    assignStorageRef? ballotConfig { contract := ballotContract, locals := voteAliasStore I }
      (evm₀.setStorage (voteAfterVotedSlots s I)) .storage (aliasF "sender" "vote")
      (voteProposalValue I) =
        .ok ({ contract := ballotContract, locals := voteAliasStore I },
          evm₀.setStorage (voteAfterVoteSlots s I)) := by
  rw [assignStorageRef?]
  simp only [resolveStorageRef_vote_senderVote
    (evm₀.setStorage (voteAfterVotedSlots s I)) I,
    bind, EvalResult.bind, EvalResult.ofOption, pure]
  rw [show ballotConfig.storageBackend = solidityStorageBackend ballotStorageLayout from rfl]
  rw [storage_setStorage hex]
  rw [solidityStorageBackend_write_elem (loc := wordLoc (voteSenderVoteSlot I))
    (hloc := by rfl)
    (hstore := storageLocStore_uint256 _ (voteSenderVoteSlot I) (voteProposalWord I))]
  simp [voteAfterVoteSlots, voteProposalValue]

theorem voteAssignProposalCount (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv)
    (hbound : (voteProposalWord I).toNat < (voteProposalsLengthAt s).toNat) :
    assignStorageRef? ballotConfig { contract := ballotContract, locals := voteAliasStore I }
      (evm₀.setStorage s) .storage (proposalF (.var "proposal") "voteCount")
      (.int (Int.ofNat (UInt256.add (voteProposalCountAt s I)
        (voteSenderWeightAt s I)).toNat)) =
        .ok ({ contract := ballotContract, locals := voteAliasStore I },
          evm₀.setStorage (s.store (voteProposalCountSlot I)
            (UInt256.add (voteProposalCountAt s I) (voteSenderWeightAt s I)))) := by
  apply assignStorageRef_storage_scalar (hbackend := rfl) (hleaf := Or.inl ⟨_, rfl⟩)
      (er := voteProposalCountEvaledRef I)
      (loc := wordLoc (voteProposalCountSlot I)) (ty := .elem (.int uint256Int))
      (hbase := by simp [voteAliasStore, voteStore, proposalF])
      (her := evalStorageRef_vote_proposalCount hex s I hbound)
      (hty := by simp [storageTypeAt?, voteProposalCountEvaledRef, ballotContract,
        ballotStorageDecls, proposalStructTy, uint256St, storageTypeStep?])
      (hloc := by
        simp [voteProposalCountEvaledRef,
          voteProposalCountSlot_spec, u256_add_comm])
  exact storageLocStore_threaded hex (storageLocStore_uint256 s _ _)

theorem evalExpr_vote_proposal_count_add_oob_revert (hex : CodeOwnerExists evm₀)
    (s : SlotMap) (I : ExecutionEnv)
    (hbound : ¬ (voteProposalWord I).toNat < (voteProposalsLengthAt s).toNat) :
    evalExpr? ballotConfig { contract := ballotContract, locals := voteAliasStore I }
      (evm₀.setStorage s)
      (u256 (.binary .add (.storage (proposalF (.var "proposal") "voteCount"))
        (.storage (aliasF "sender" "weight")))) = .revert := by
  have hrevert := evalStorageRef_vote_proposalCount_revert hex s I hbound
  have hbase : (voteAliasStore I).get? (proposalF (.var "proposal") "voteCount").base = none := by
    simp [voteAliasStore, voteStore, proposalF]
  rw [u256, evalExpr?]
  simp only [evalExpr?, hbase, resolveStorageRef?, hrevert, EvalResult.bind, bind]

theorem ballotVoteBodyReturns (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (hsource : evm₀.executionEnv.source = I.source)
    (hweight : voteSenderWeightAt s I ≠ ⟨0⟩)
    (hvoted : voteSenderVotedByteAt s I = ⟨0⟩)
    (hbound : (voteProposalWord I).toNat < (voteProposalsLengthAt (voteAfterVoteSlots s I)).toNat)
    (hfit :
      (voteProposalCountAt (voteAfterVoteSlots s I) I).toNat +
          (voteSenderWeightAt (voteAfterVoteSlots s I) I).toNat <
        UInt256.size)
    (hperm : evm₀.executionEnv.perm = true) :
    ExecTransitionBody ballotConfig ballotContract (evm₀.setStorage s) (voteStore I)
      voteTransition.body
      (.returned { contract := ballotContract, locals := voteAliasStore I }
        (evm₀.setStorage (voteFinalSlots s I)) none) := by
  refine ExecFuncBody.execBlockOK ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalCallvalueEq_true (by simpa using hwv))) ?_
  refine ExecBlock.consNormal
    (ExecStmt.letStorage (resolveStorageRef_vote_sender _ I (by simpa using hsource))) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_vote_sender_weight_ne_zero_true hex s I hweight)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_vote_sender_not_voted_true hex s I hvoted)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa using hperm))
      (by simp [evalExpr?, pure]) (voteAssignVoted hex s I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa using hperm))
      (evalExpr_vote_proposal _ I)
      (voteAssignVote hex s I)) ?_
  refine ExecBlock.consNormal ?_ ExecBlock.nil
  apply ExecStmt.assign
    (hperm := Or.inr (by simpa using hperm))
  · exact evalExpr_vote_proposal_count_add hex (voteAfterVoteSlots s I) I hbound hfit
  · exact voteAssignProposalCount hex (voteAfterVoteSlots s I) I hbound

theorem ballotVoteBodyReverts_weight (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (hsource : evm₀.executionEnv.source = I.source)
    (hweight : voteSenderWeightAt s I = ⟨0⟩) :
    ExecTransitionBody ballotConfig ballotContract (evm₀.setStorage s) (voteStore I)
      voteTransition.body .reverted := by
  exact ExecFuncBody.execBlockRevert <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true (by simpa using hwv))) <|
      ExecBlock.consNormal
        (ExecStmt.letStorage (resolveStorageRef_vote_sender _ I (by simpa using hsource))) <|
        ExecBlock.consRevert (ExecStmt.requireFalse
          (evalExpr_vote_sender_weight_ne_zero_false hex s I hweight))

theorem ballotVoteBodyReverts_voted (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (hsource : evm₀.executionEnv.source = I.source)
    (hweight : voteSenderWeightAt s I ≠ ⟨0⟩)
    (hvoted : voteSenderVotedByteAt s I ≠ ⟨0⟩) :
    ExecTransitionBody ballotConfig ballotContract (evm₀.setStorage s) (voteStore I)
      voteTransition.body .reverted := by
  exact ExecFuncBody.execBlockRevert <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true (by simpa using hwv))) <|
      ExecBlock.consNormal
        (ExecStmt.letStorage (resolveStorageRef_vote_sender _ I (by simpa using hsource))) <|
        ExecBlock.consNormal
          (ExecStmt.requireTrue (evalExpr_vote_sender_weight_ne_zero_true hex s I hweight)) <|
          ExecBlock.consRevert (ExecStmt.requireFalse
            (evalExpr_vote_sender_not_voted_false hex s I hvoted))

/-- Static mode: the body halts at its first storage write (`sender.voted = true`). -/
theorem ballotVoteBodyStatic (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (hsource : evm₀.executionEnv.source = I.source)
    (hweight : voteSenderWeightAt s I ≠ ⟨0⟩)
    (hvoted : voteSenderVotedByteAt s I = ⟨0⟩)
    (hperm : evm₀.executionEnv.perm = false) :
    ExecTransitionBody ballotConfig ballotContract (evm₀.setStorage s) (voteStore I)
      voteTransition.body .staticViolation := by
  refine ExecFuncBody.execBlockStatic ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalCallvalueEq_true (by simpa using hwv))) ?_
  refine ExecBlock.consNormal
    (ExecStmt.letStorage (resolveStorageRef_vote_sender _ I (by simpa using hsource))) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_vote_sender_weight_ne_zero_true hex s I hweight)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_vote_sender_not_voted_true hex s I hvoted)) ?_
  exact ExecBlock.consStatic
    (ExecStmt.assignStatic (by simp [evalExpr?, pure]) (voteAssignVoted hex s I)
      (by simpa using hperm))

theorem ballotVoteBodyReverts_oob (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (hsource : evm₀.executionEnv.source = I.source)
    (hweight : voteSenderWeightAt s I ≠ ⟨0⟩)
    (hvoted : voteSenderVotedByteAt s I = ⟨0⟩)
    (hbound :
      ¬ (voteProposalWord I).toNat < (voteProposalsLengthAt (voteAfterVoteSlots s I)).toNat)
    (hperm : evm₀.executionEnv.perm = true) :
    ExecTransitionBody ballotConfig ballotContract (evm₀.setStorage s) (voteStore I)
      voteTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalCallvalueEq_true (by simpa using hwv))) ?_
  refine ExecBlock.consNormal
    (ExecStmt.letStorage (resolveStorageRef_vote_sender _ I (by simpa using hsource))) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_vote_sender_weight_ne_zero_true hex s I hweight)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_vote_sender_not_voted_true hex s I hvoted)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa using hperm))
      (by simp [evalExpr?, pure]) (voteAssignVoted hex s I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa using hperm))
      (evalExpr_vote_proposal _ I)
      (voteAssignVote hex s I)) ?_
  exact ExecBlock.consRevert (ExecStmt.assignExprRevert
    (evalExpr_vote_proposal_count_add_oob_revert hex (voteAfterVoteSlots s I) I hbound))

theorem ballotVoteBodyReverts_overflow (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (hsource : evm₀.executionEnv.source = I.source)
    (hweight : voteSenderWeightAt s I ≠ ⟨0⟩)
    (hvoted : voteSenderVotedByteAt s I = ⟨0⟩)
    (hbound : (voteProposalWord I).toNat < (voteProposalsLengthAt (voteAfterVoteSlots s I)).toNat)
    (hover :
      UInt256.size ≤
        (voteProposalCountAt (voteAfterVoteSlots s I) I).toNat +
          (voteSenderWeightAt (voteAfterVoteSlots s I) I).toNat)
    (hperm : evm₀.executionEnv.perm = true) :
    ExecTransitionBody ballotConfig ballotContract (evm₀.setStorage s) (voteStore I)
      voteTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalCallvalueEq_true (by simpa using hwv))) ?_
  refine ExecBlock.consNormal
    (ExecStmt.letStorage (resolveStorageRef_vote_sender _ I (by simpa using hsource))) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_vote_sender_weight_ne_zero_true hex s I hweight)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_vote_sender_not_voted_true hex s I hvoted)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa using hperm))
      (by simp [evalExpr?, pure]) (voteAssignVoted hex s I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa using hperm))
      (evalExpr_vote_proposal _ I)
      (voteAssignVote hex s I)) ?_
  exact ExecBlock.consRevert (ExecStmt.assignExprRevert
    (evalExpr_vote_proposal_count_add_revert hex (voteAfterVoteSlots s I) I hbound hover))

end Stele

/-! ## EVM scratch memory -/

def voteKeyMem (I : ExecutionEnv) : ByteArray :=
  (UInt256.toByteArray (voteSourceWord I)).write 0 solcFreePtrMem 0 32

def voteHashMem (I : ExecutionEnv) : ByteArray :=
  (UInt256.toByteArray (⟨1⟩ : UInt256)).write 0 (voteKeyMem I) 32 32

def voteProposalBaseMem (I : ExecutionEnv) : ByteArray :=
  (UInt256.toByteArray (⟨2⟩ : UInt256)).write 0 (voteHashMem I) 0 32

theorem voteKeyMem_size (I : ExecutionEnv) : (voteKeyMem I).size = 96 := by
  unfold voteKeyMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by rw [solcFreePtrMem_size]; omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
    ByteArray.size_extract, ByteArray.size_extract, solcFreePtrMem_size, toByteArray_size]
  omega

theorem voteHashMem_size (I : ExecutionEnv) : (voteHashMem I).size = 96 := by
  unfold voteHashMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by rw [voteKeyMem_size]; omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
    ByteArray.size_extract, ByteArray.size_extract, voteKeyMem_size, toByteArray_size]
  omega

theorem voteProposalBaseMem_size (I : ExecutionEnv) : (voteProposalBaseMem I).size = 96 := by
  unfold voteProposalBaseMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by rw [voteHashMem_size]; omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
    ByteArray.size_extract, ByteArray.size_extract, voteHashMem_size, toByteArray_size]
  omega

theorem voteKeyMem_read0 (I : ExecutionEnv) :
    (voteKeyMem I).readWithPadding 0 32 = UInt256.toByteArray (voteSourceWord I) := by
  unfold voteKeyMem
  rw [write32_read_back _ _ _ (by rw [toByteArray_size]) (by omega),
    show (UInt256.toByteArray (voteSourceWord I)).extract 0 32 =
      UInt256.toByteArray (voteSourceWord I) from by
        apply ByteArray.ext
        rw [ByteArray.data_extract]
        exact Array.extract_eq_self_of_le (by
          change (UInt256.toByteArray (voteSourceWord I)).size ≤ 32
          rw [toByteArray_size])]

theorem voteKeyMem_read64 (I : ExecutionEnv) :
    (voteKeyMem I).readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩ := by
  unfold voteKeyMem
  rw [write32_read_above _ _ 0 64 (by rw [toByteArray_size])
      (by rw [solcFreePtrMem_size]; omega) (by omega)
      (by rw [solcFreePtrMem_size]),
    solcFreePtrMem_read64]

theorem voteHashMem_read0 (I : ExecutionEnv) :
    (voteHashMem I).readWithPadding 0 32 = UInt256.toByteArray (voteSourceWord I) := by
  unfold voteHashMem
  rw [write32_read_below _ _ 32 0 (by rw [toByteArray_size])
      (by rw [voteKeyMem_size]; omega) (by omega),
    voteKeyMem_read0]

theorem voteHashMem_read32 (I : ExecutionEnv) :
    (voteHashMem I).readWithPadding 32 32 = UInt256.toByteArray (⟨1⟩ : UInt256) := by
  unfold voteHashMem
  rw [write32_read_back _ _ _ (by rw [toByteArray_size]) (by rw [voteKeyMem_size]; omega),
    show (UInt256.toByteArray (⟨1⟩ : UInt256)).extract 0 32 =
      UInt256.toByteArray (⟨1⟩ : UInt256) from by
        apply ByteArray.ext
        rw [ByteArray.data_extract]
        exact Array.extract_eq_self_of_le (by
          change (UInt256.toByteArray (⟨1⟩ : UInt256)).size ≤ 32
          rw [toByteArray_size])]

theorem voteHashMem_read64 (I : ExecutionEnv) :
    (voteHashMem I).readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩ := by
  unfold voteHashMem
  rw [write32_read_above _ _ 32 64 (by rw [toByteArray_size])
      (by rw [voteKeyMem_size]; omega) (by omega)
      (by rw [voteKeyMem_size]),
    voteKeyMem_read64]

theorem voteHashMem_mload64 (I : ExecutionEnv) :
    (if (⟨64⟩ : UInt256).toNat ≥ (voteHashMem I).size then ⟨0⟩
     else UInt256.ofNat
       (fromByteArrayBigEndian ((voteHashMem I).readWithPadding (⟨64⟩ : UInt256).toNat 32)))
      = ⟨128⟩ :=
  mloadFreePtrValue (by rw [voteHashMem_size]; decide)
    (voteHashMem_read64 I)

theorem voteProposalBaseMem_read0 (I : ExecutionEnv) :
    (voteProposalBaseMem I).readWithPadding 0 32 =
      UInt256.toByteArray (⟨2⟩ : UInt256) := by
  unfold voteProposalBaseMem
  rw [write32_read_back _ _ _ (by rw [toByteArray_size]) (by rw [voteHashMem_size]; omega),
    show (UInt256.toByteArray (⟨2⟩ : UInt256)).extract 0 32 =
      UInt256.toByteArray (⟨2⟩ : UInt256) from by
        apply ByteArray.ext
        rw [ByteArray.data_extract]
        exact Array.extract_eq_self_of_le (by
          change (UInt256.toByteArray (⟨2⟩ : UInt256)).size ≤ 32
          rw [toByteArray_size])]

theorem voteProposalsDataBaseKeccak (I : ExecutionEnv) :
    UInt256.ofNat (fromByteArrayBigEndian
        (KEC ((voteProposalBaseMem I).readWithPadding 0 32))) = proposalsDataBase := by
  rw [voteProposalBaseMem_read0]
  unfold proposalsDataBase
  exact keccakSlot_eq _

theorem voteHashMem_read0_64 (I : ExecutionEnv) :
    (voteHashMem I).readWithPadding 0 64 =
      UInt256.toByteArray (voteSourceWord I) ++ UInt256.toByteArray (⟨1⟩ : UInt256) := by
  rw [readWithPadding_eq_extract' _ 0 64 (by norm_num) (by norm_num)
      (by rw [voteHashMem_size]; omega)]
  unfold voteHashMem
  rw [write32_eq _ _ 32 (by rw [toByteArray_size]) (by rw [voteKeyMem_size]; omega)]
  have hsourceFull :
      (UInt256.toByteArray (voteSourceWord I)).extract 0 32 =
        UInt256.toByteArray (voteSourceWord I) := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray (voteSourceWord I)).size ≤ 32
      rw [toByteArray_size])
  have hbaseFull :
      (UInt256.toByteArray (⟨1⟩ : UInt256)).extract 0 32 =
        UInt256.toByteArray (⟨1⟩ : UInt256) := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray (⟨1⟩ : UInt256)).size ≤ 32
      rw [toByteArray_size])
  have hkey0 :
      (voteKeyMem I).extract 0 32 = UInt256.toByteArray (voteSourceWord I) := by
    have hread := voteKeyMem_read0 I
    rw [readWithPadding_eq_extract _ 0 (by rw [voteKeyMem_size]; omega)] at hread
    exact hread
  have hempty : (voteKeyMem I).extract 0 0 = ByteArray.empty := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_empty_of_le (by omega)
  rw [hbaseFull]
  rw [ByteArray.append_assoc]
  rw [extract_append_span ((voteKeyMem I).extract 0 32)
      (UInt256.toByteArray (⟨1⟩ : UInt256) ++
        (voteKeyMem I).extract (32 + 32) (voteKeyMem I).size) 0 64
      (by omega) (by rw [ByteArray.size_extract, voteKeyMem_size]; omega)]
  rw [show ((voteKeyMem I).extract 0 32).size = 32 by
      rw [ByteArray.size_extract, voteKeyMem_size]; omega]
  rw [show 64 - 32 = 32 from rfl]
  rw [hkey0, hsourceFull]
  rw [extract_append_left _ _ 0 32 (by rw [toByteArray_size])]
  rw [hbaseFull]

theorem voteSenderKeccakSlot (I : ExecutionEnv) :
    UInt256.ofNat (fromByteArrayBigEndian
        (KEC ((voteHashMem I).readWithPadding 0 64))) = voteSenderSlot I := by
  rw [voteHashMem_read0_64, keccakSlot_eq, ← voteSenderSlot_eq_hash I]

def voteErrorSelector : UInt256 :=
  ⟨3963877391197344453575983046348115674221700746820753546331534351508065746944⟩

def voteWeightStringRaw : UInt256 :=
  ⟨0x486173206e6f20726967687420746f20766f7465⟩

def voteWeightStringWord : UInt256 :=
  UInt256.shiftLeft voteWeightStringRaw ⟨96⟩

def voteVotedStringRaw : UInt256 :=
  ⟨0x20b63932b0b23c903b37ba32b217⟩

def voteVotedStringWord : UInt256 :=
  UInt256.shiftLeft voteVotedStringRaw ⟨145⟩

def voteErrorMem0 (I : ExecutionEnv) : ByteArray :=
  (UInt256.toByteArray voteErrorSelector).write 0 (voteHashMem I) 128 32

def voteErrorMem1 (I : ExecutionEnv) : ByteArray :=
  (UInt256.toByteArray (⟨32⟩ : UInt256)).write 0 (voteErrorMem0 I) 132 32

def voteWeightErrorMem2 (I : ExecutionEnv) : ByteArray :=
  (UInt256.toByteArray (⟨20⟩ : UInt256)).write 0 (voteErrorMem1 I) 164 32

def voteWeightErrorMem3 (I : ExecutionEnv) : ByteArray :=
  (UInt256.toByteArray voteWeightStringWord).write 0 (voteWeightErrorMem2 I) 196 32

def voteVotedErrorMem2 (I : ExecutionEnv) : ByteArray :=
  (UInt256.toByteArray (⟨14⟩ : UInt256)).write 0 (voteErrorMem1 I) 164 32

def voteVotedErrorMem3 (I : ExecutionEnv) : ByteArray :=
  (UInt256.toByteArray voteVotedStringWord).write 0 (voteVotedErrorMem2 I) 196 32

theorem voteErrorMem0_size (I : ExecutionEnv) : (voteErrorMem0 I).size = 160 := by
  unfold voteErrorMem0
  rw [toByteArray_write_eq _ _ _ (by rw [voteHashMem_size]; omega)
      (by rw [voteHashMem_size]; exact lt_usize _ (by norm_num)),
    ByteArray.size_append, ByteArray.size_append, voteHashMem_size, ByteArray_zeroes_size,
    show 128 - 96 = 32 from by norm_num,
    toByteArray_size]

theorem voteErrorMem1_size (I : ExecutionEnv) : (voteErrorMem1 I).size = 164 := by
  unfold voteErrorMem1
  rw [write32_eq _ _ 132 (by rw [toByteArray_size])
      (by rw [voteErrorMem0_size]; omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
    ByteArray.size_extract, ByteArray.size_extract, voteErrorMem0_size, toByteArray_size]
  omega

theorem voteWeightErrorMem2_size (I : ExecutionEnv) :
    (voteWeightErrorMem2 I).size = 196 := by
  unfold voteWeightErrorMem2
  rw [write32_eq _ _ 164 (by rw [toByteArray_size]) (by rw [voteErrorMem1_size]),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
    ByteArray.size_extract, ByteArray.size_extract, voteErrorMem1_size, toByteArray_size]
  omega

theorem voteWeightErrorMem3_size (I : ExecutionEnv) :
    (voteWeightErrorMem3 I).size = 228 := by
  unfold voteWeightErrorMem3
  rw [write32_eq _ _ 196 (by rw [toByteArray_size])
      (by rw [voteWeightErrorMem2_size]),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
    ByteArray.size_extract, ByteArray.size_extract, voteWeightErrorMem2_size, toByteArray_size]
  omega

theorem voteVotedErrorMem2_size (I : ExecutionEnv) :
    (voteVotedErrorMem2 I).size = 196 := by
  unfold voteVotedErrorMem2
  rw [write32_eq _ _ 164 (by rw [toByteArray_size]) (by rw [voteErrorMem1_size]),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
    ByteArray.size_extract, ByteArray.size_extract, voteErrorMem1_size, toByteArray_size]
  omega

theorem voteVotedErrorMem3_size (I : ExecutionEnv) :
    (voteVotedErrorMem3 I).size = 228 := by
  unfold voteVotedErrorMem3
  rw [write32_eq _ _ 196 (by rw [toByteArray_size])
      (by rw [voteVotedErrorMem2_size]),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
    ByteArray.size_extract, ByteArray.size_extract, voteVotedErrorMem2_size, toByteArray_size]
  omega

theorem voteErrorMem0_read64 (I : ExecutionEnv) :
    (voteErrorMem0 I).readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩ := by
  unfold voteErrorMem0
  rw [toByteArray_write_eq _ _ _ (by rw [voteHashMem_size]; omega)
      (by rw [voteHashMem_size]; exact lt_usize _ (by norm_num))]
  rw [readWithPadding_eq_extract _ 64 (by
      rw [ByteArray.size_append, ByteArray.size_append, voteHashMem_size, ByteArray_zeroes_size,
        show 128 - 96 = 32 from by norm_num,
        toByteArray_size]
      norm_num)]
  rw [extract_append_left _ _ _ _ (by
    rw [ByteArray.size_append, voteHashMem_size, ByteArray_zeroes_size,
      show 128 - 96 = 32 from by norm_num]
    omega)]
  rw [extract_append_left _ _ _ _ (by rw [voteHashMem_size])]
  rw [← readWithPadding_eq_extract _ 64 (by rw [voteHashMem_size])]
  exact voteHashMem_read64 I

theorem voteErrorMem1_read64 (I : ExecutionEnv) :
    (voteErrorMem1 I).readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩ := by
  unfold voteErrorMem1
  rw [write32_read_below _ _ 132 64 (by rw [toByteArray_size])
      (by rw [voteErrorMem0_size]; omega) (by omega),
    voteErrorMem0_read64]

theorem voteWeightErrorMem2_read64 (I : ExecutionEnv) :
    (voteWeightErrorMem2 I).readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩ := by
  unfold voteWeightErrorMem2
  rw [write32_read_below _ _ 164 64 (by rw [toByteArray_size])
      (by rw [voteErrorMem1_size]) (by omega),
    voteErrorMem1_read64]

theorem voteWeightErrorMem3_read64 (I : ExecutionEnv) :
    (voteWeightErrorMem3 I).readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩ := by
  unfold voteWeightErrorMem3
  rw [write32_read_below _ _ 196 64 (by rw [toByteArray_size])
      (by rw [voteWeightErrorMem2_size]) (by omega),
    voteWeightErrorMem2_read64]

theorem voteVotedErrorMem2_read64 (I : ExecutionEnv) :
    (voteVotedErrorMem2 I).readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩ := by
  unfold voteVotedErrorMem2
  rw [write32_read_below _ _ 164 64 (by rw [toByteArray_size])
      (by rw [voteErrorMem1_size]) (by omega),
    voteErrorMem1_read64]

theorem voteVotedErrorMem3_read64 (I : ExecutionEnv) :
    (voteVotedErrorMem3 I).readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩ := by
  unfold voteVotedErrorMem3
  rw [write32_read_below _ _ 196 64 (by rw [toByteArray_size])
      (by rw [voteVotedErrorMem2_size]) (by omega),
    voteVotedErrorMem2_read64]

theorem voteWeightErrorMem3_mload64 (I : ExecutionEnv) :
    (if (⟨64⟩ : UInt256).toNat ≥ (voteWeightErrorMem3 I).size then ⟨0⟩
     else UInt256.ofNat
       (fromByteArrayBigEndian
        ((voteWeightErrorMem3 I).readWithPadding (⟨64⟩ : UInt256).toNat 32)))
      = ⟨128⟩ :=
  mloadFreePtrValue (by rw [voteWeightErrorMem3_size]; decide)
    (voteWeightErrorMem3_read64 I)

theorem voteVotedErrorMem3_mload64 (I : ExecutionEnv) :
    (if (⟨64⟩ : UInt256).toNat ≥ (voteVotedErrorMem3 I).size then ⟨0⟩
     else UInt256.ofNat
       (fromByteArrayBigEndian
        ((voteVotedErrorMem3 I).readWithPadding (⟨64⟩ : UInt256).toNat 32)))
      = ⟨128⟩ :=
  mloadFreePtrValue (by rw [voteVotedErrorMem3_size]; decide)
    (voteVotedErrorMem3_read64 I)

theorem voteProposalCountSlot_evm (I : ExecutionEnv) :
    (⟨1⟩ : UInt256) + (UInt256.mul ⟨2⟩ (voteProposalWord I) + proposalsDataBase) =
      voteProposalCountSlot I := by
  unfold voteProposalCountSlot
  rw [u256_mul_comm ⟨2⟩ (voteProposalWord I)]
  exact u256_add_comm _ _

end Ballot

namespace Reasoning.Theory

open Stele ABI Ethereum Ethereum.EVM

end Reasoning.Theory

namespace Reasoning.Reach

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory

end Reasoning.Reach

namespace Ballot

/-! ## EVM trace: ABI decoder bridge -/

theorem ballotVoteX_toDecoder {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hreach : ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨137⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨1747⟩
      [⟨4⟩, UInt256.ofNat I.calldata.size, ⟨151⟩, ⟨156⟩, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, rd137⟩ := hreach
  exact ⟨_, _, evm_run rd137 with [
    jumpdest, push2 ⟨156⟩, push2 ⟨151⟩, calldatasize, push1 ⟨4⟩, push2 ⟨1747⟩,
    jump (by jump_dest) ]⟩

theorem ballotVoteX_decoded {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hreach : ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨137⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨425⟩
      [voteProposalWord I, ⟨156⟩, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  have hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨32⟩ = ⟨0⟩ :=
    solcDecodeLenCheckOk_4_32 hsz36 hszhi hsize
  obtain ⟨_, _, rd1747⟩ := ballotVoteX_toDecoder
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g) (sel := sel) hreach
  obtain ⟨_, _, rd151⟩ := RD.ballotDecodeUint256Ok1747 rd1747 hslt (by jump_dest)
    (by simp only [List.length_cons, List.length_nil]; omega)
  exact ⟨_, _, evm_run rd151 with [jumpdest, push2 ⟨425⟩, jump (by jump_dest)]⟩

theorem ballotVoteX_decodeRevert_short {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hshort : I.calldata.size < 36)
    (hreach : ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨137⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev ballotBytecode g (initState σ σ₀ g A I) := by
  have hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨32⟩ = ⟨1⟩ :=
    solcDecodeLenCheckShort_4_32 hsz4 hshort hsize
  obtain ⟨_, _, rd1747⟩ := ballotVoteX_toDecoder
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g) (sel := sel) hreach
  exact RD.ballotDecodeUint256Revert1747 rd1747 hslt
    (by simp only [List.length_cons, List.length_nil]; omega)

theorem ballotVoteX_decodeRevert_huge {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hsize : I.calldata.size < UInt256.size) (hbig : 2 ^ 255 + 4 ≤ I.calldata.size)
    (hreach : ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨137⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev ballotBytecode g (initState σ σ₀ g A I) := by
  have hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨32⟩ = ⟨1⟩ :=
    solcDecodeLenCheckHuge_4_32 hbig hsize
  obtain ⟨_, _, rd1747⟩ := ballotVoteX_toDecoder
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g) (sel := sel) hreach
  exact RD.ballotDecodeUint256Revert1747 rd1747 hslt
    (by simp only [List.length_cons, List.length_nil]; omega)

/-! ## EVM trace: body prefix -/

theorem ballotVoteX_afterWeight {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hweight : voteSenderWeightWord σ I ≠ ⟨0⟩)
    (hreach : ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨137⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨516⟩
      [voteSenderSlot I, voteProposalWord I, ⟨156⟩, sel]
      (voteHashMem I) (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, rd425⟩ := ballotVoteX_decoded
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g) (sel := sel) hsz36 hsize hszhi hreach
  have rd440 := evm_run rd425 with [
    jumpdest, caller, push0, swap1, dup2,
    raw mstore 0 (voteKeyMem I) (UInt256.ofNat 3) (by decide)
      mem_cost (by simp [voteKeyMem, voteSourceWord]) (by decide) (by evm_ov),
    push1 ⟨1⟩, push1 ⟨32⟩,
    raw mstore 0 (voteHashMem I) (UInt256.ofNat 3) (by decide)
      mem_cost (by
        change (UInt256.toByteArray (⟨1⟩ : UInt256)).write 0 (voteKeyMem I) 32 32 =
          voteHashMem I
        rfl) (by decide) (by evm_ov),
    push1 ⟨64⟩, dup2,
    raw keccak256 0 (voteSenderSlot I) (UInt256.ofNat 3) (by decide)
      mem_cost (voteSenderKeccakSlot I) (by decide) (by evm_ov),
    dup1]
  obtain ⟨_, _, rd442₀⟩ := rd440.sload (by decide) (by evm_ov)
  obtain ⟨_, _, rd442⟩ : ∃ k C, RD ballotBytecode I g
      (initState σ σ₀ g A I) ⟨442⟩
      [voteSenderWeightWord σ I, voteSenderSlot I, ⟨0⟩, voteProposalWord I, ⟨156⟩, sel]
      (voteHashMem I) (UInt256.ofNat 3) ByteArray.empty σ k C := by
    exact ⟨_, _, by simpa [voteSenderWeightWord, initState] using rd442₀⟩
  have rd444 := evm_run rd442 with [swap1, swap2, sub]
  exact ⟨_, _, evm_run rd444 with [
    push2 ⟨516⟩, jumpiT (u256_zero_sub_ne_zero hweight) (by jump_dest)]⟩

theorem ballotVoteX_afterNotVoted {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hweight : voteSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : voteSenderVotedByte σ I = ⟨0⟩)
    (hreach : ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨137⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨586⟩
      [voteSenderSlot I, voteProposalWord I, ⟨156⟩, sel]
      (voteHashMem I) (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, rd516⟩ := ballotVoteX_afterWeight
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g) (sel := sel)
    hsz36 hsize hszhi hweight hreach
  have rd521 := evm_run rd516 with [jumpdest, push1 ⟨1⟩, dup2, add]
  obtain ⟨_, _, rd522₀⟩ := rd521.sload (by decide) (by evm_ov)
  obtain ⟨_, _, rd522⟩ : ∃ k C, RD ballotBytecode I g
      (initState σ σ₀ g A I) ⟨522⟩
      [voteSenderPackedWord σ I, voteSenderSlot I, voteProposalWord I, ⟨156⟩, sel]
      (voteHashMem I) (UInt256.ofNat 3) ByteArray.empty σ k C := by
    exact ⟨_, _, by
      simpa [voteSenderPackedWord, voteSenderPackedSlot, initState] using rd522₀⟩
  have rd525 := evm_run rd522 with [push1 ⟨255⟩, and, iszero]
  have hzero : UInt256.isZero (UInt256.land ⟨255⟩ (voteSenderPackedWord σ I)) = ⟨1⟩ := by
    rw [u256_land_comm]
    change UInt256.isZero (voteSenderVotedByte σ I) = ⟨1⟩
    rw [hvoted]
    decide
  have rd525' := rd525
  rw [hzero] at rd525'
  exact ⟨_, _, evm_run rd525' with [push2 ⟨586⟩, jumpiT (by decide) (by jump_dest)]⟩

theorem ballotVoteX_afterSenderStores {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hweight : voteSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : voteSenderVotedByte σ I = ⟨0⟩)
    (hreach : ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨137⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    (I.perm = true ∧ ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨611⟩
      [⟨2⟩, voteSenderSlot I, voteProposalWord I, ⟨156⟩, sel]
      (voteHashMem I) (UInt256.ofNat 3) ByteArray.empty (voteAfterVoteMap σ I) k C)
    ∨ (I.perm = false ∧ RDstatic ballotBytecode g (initState σ σ₀ g A I)) := by
  obtain ⟨_, _, rd586⟩ := ballotVoteX_afterNotVoted
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g) (sel := sel)
    hsz36 hsize hszhi hweight hvoted hreach
  have rd593 := evm_run rd586 with [jumpdest, push1 ⟨1⟩, dup2, dup2, add, dup1]
  obtain ⟨_, _, rd594⟩ := rd593.sload (by decide) (by evm_ov)
  have rd600 := evm_run rd594 with [push1 ⟨255⟩, not, and, swap1, swap2]
  have rd601 := RD.or rd600 (by decide) (by evm_ov)
  have rd602 := evm_run rd601 with [swap1]
  by_cases hp : I.perm = true
  swap
  · have hpf : I.perm = false := by simpa using hp
    exact Or.inr ⟨hpf, rd602.sstoreStatic hpf (by decide) (by evm_ov)⟩
  refine Or.inl ⟨hp, ?_⟩
  obtain ⟨_, _, rd603⟩ := rd602.sstore hp (by decide) (by evm_ov)
  have rd610 := evm_run rd603 with [push1 ⟨2⟩, dup1, dup3, add, dup4, swap1]
  obtain ⟨_, _, rd611⟩ := rd610.sstore hp (by decide) (by evm_ov)
  exact ⟨_, _, by
    simpa [voteAfterVoteMap, voteAfterVotedMap, voteSenderVotedStoreWord,
      voteSenderPackedWord, voteSenderPackedSlot, voteSenderVoteSlot, u256_add_comm,
      u256_land_comm, u256_lor_comm, initState] using rd611⟩

theorem ballotVoteX_afterBounds {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4) (hperm : I.perm = true)
    (hweight : voteSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : voteSenderVotedByte σ I = ⟨0⟩)
    (hbound :
      (voteProposalWord I).toNat < (voteProposalsLengthWord (voteAfterVoteMap σ I) I).toNat)
    (hreach : ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨137⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨633⟩
      [voteProposalWord I, ⟨2⟩, voteSenderWeightWord (voteAfterVoteMap σ I) I,
        voteSenderSlot I, voteProposalWord I, ⟨156⟩, sel]
      (voteHashMem I) (UInt256.ofNat 3) ByteArray.empty (voteAfterVoteMap σ I) k C := by
  obtain ⟨_, _, rd611⟩ := permSplit_true hperm (ballotVoteX_afterSenderStores
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g) (sel := sel)
    hsz36 hsize hszhi hweight hvoted hreach)
  have rd612 := evm_run rd611 with [dup2]
  obtain ⟨_, _, rd613₀⟩ := rd612.sload (by decide) (by evm_ov)
  obtain ⟨_, _, rd613⟩ : ∃ k C, RD ballotBytecode I g
      (initState σ σ₀ g A I) ⟨613⟩
      [voteSenderWeightWord (voteAfterVoteMap σ I) I, ⟨2⟩, voteSenderSlot I,
        voteProposalWord I, ⟨156⟩, sel]
      (voteHashMem I) (UInt256.ofNat 3) ByteArray.empty (voteAfterVoteMap σ I) k C := by
    exact ⟨_, _, by simpa [voteSenderWeightWord, initState] using rd613₀⟩
  have rd614 := evm_run rd613 with [dup2]
  obtain ⟨_, _, rd615₀⟩ := rd614.sload (by decide) (by evm_ov)
  obtain ⟨_, _, rd615⟩ : ∃ k C, RD ballotBytecode I g
      (initState σ σ₀ g A I) ⟨615⟩
      [voteProposalsLengthWord (voteAfterVoteMap σ I) I,
        voteSenderWeightWord (voteAfterVoteMap σ I) I, ⟨2⟩, voteSenderSlot I,
        voteProposalWord I, ⟨156⟩, sel]
      (voteHashMem I) (UInt256.ofNat 3) ByteArray.empty (voteAfterVoteMap σ I) k C := by
    exact ⟨_, _, by simpa [voteProposalsLengthWord, initState] using rd615₀⟩
  have hlt : UInt256.lt (voteProposalWord I) (voteProposalsLengthWord (voteAfterVoteMap σ I) I)
      = ⟨1⟩ :=
    ult_one hbound
  have rd621 := evm_run rd615 with [swap1, swap2, swap1, dup5, swap1, dup2, lt]
  have rd621' := rd621
  rw [hlt] at rd621'
  exact ⟨_, _, evm_run rd621' with [push2 ⟨633⟩, jumpiT (by decide) (by jump_dest)]⟩

theorem ballotVoteX_toCheckedAdd {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4) (hperm : I.perm = true)
    (hweight : voteSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : voteSenderVotedByte σ I = ⟨0⟩)
    (hbound :
      (voteProposalWord I).toNat < (voteProposalsLengthWord (voteAfterVoteMap σ I) I).toNat)
    (hreach : ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨137⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨1835⟩
      [voteProposalCountWord (voteAfterVoteMap σ I) I,
        voteSenderWeightWord (voteAfterVoteMap σ I) I, ⟨662⟩, ⟨0⟩,
        voteProposalCountSlot I, voteSenderWeightWord (voteAfterVoteMap σ I) I,
        voteSenderSlot I, voteProposalWord I, ⟨156⟩, sel]
      (voteProposalBaseMem I) (UInt256.ofNat 3) ByteArray.empty
      (voteAfterVoteMap σ I) k C := by
  obtain ⟨_, _, rd633⟩ := ballotVoteX_afterBounds
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g) (sel := sel)
    hsz36 hsize hszhi hperm hweight hvoted hbound hreach
  have rd652 := evm_run rd633 with [
    jumpdest, swap1, push0,
    raw mstore 0 (voteProposalBaseMem I) (UInt256.ofNat 3) (by decide)
      mem_cost (by simp [voteProposalBaseMem]) (by decide) (by evm_ov),
    push1 ⟨32⟩, push0,
    raw keccak256 0 proposalsDataBase (UInt256.ofNat 3) (by decide)
      mem_cost (voteProposalsDataBaseKeccak I) (by decide) (by evm_ov),
    swap1, push1 ⟨2⟩, mul, add, push1 ⟨1⟩, add, push0, dup3, dup3]
  obtain ⟨_, _, rd653⟩ := rd652.sload (by decide) (by evm_ov)
  have rd1835 := evm_run rd653 with [
    push2 ⟨662⟩, swap2, swap1, push2 ⟨1835⟩, jump (by jump_dest)]
  exact ⟨_, _, by
    simpa [voteProposalCountWord, voteProposalCountSlot_evm, initState] using rd1835⟩

theorem ballotVoteX_afterCheckedAdd {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4) (hperm : I.perm = true)
    (hweight : voteSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : voteSenderVotedByte σ I = ⟨0⟩)
    (hbound :
      (voteProposalWord I).toNat < (voteProposalsLengthWord (voteAfterVoteMap σ I) I).toNat)
    (hfit :
      (voteProposalCountWord (voteAfterVoteMap σ I) I).toNat +
          (voteSenderWeightWord (voteAfterVoteMap σ I) I).toNat <
        UInt256.size)
    (hreach : ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨137⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨662⟩
      [voteSenderWeightWord (voteAfterVoteMap σ I) I +
          voteProposalCountWord (voteAfterVoteMap σ I) I,
        ⟨0⟩, voteProposalCountSlot I, voteSenderWeightWord (voteAfterVoteMap σ I) I,
        voteSenderSlot I, voteProposalWord I, ⟨156⟩, sel]
      (voteProposalBaseMem I) (UInt256.ofNat 3) ByteArray.empty
      (voteAfterVoteMap σ I) k C := by
  obtain ⟨_, _, rd1835⟩ := ballotVoteX_toCheckedAdd
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g) (sel := sel)
    hsz36 hsize hszhi hperm hweight hvoted hbound hreach
  let count := voteProposalCountWord (voteAfterVoteMap σ I) I
  let weight := voteSenderWeightWord (voteAfterVoteMap σ I) I
  have rd1842 := evm_run rd1835 with [jumpdest, dup1, dup3, add, dup1, dup3, gt, iszero]
  have hsumNat : (weight + count).toNat = weight.toNat + count.toNat := by
    rw [uadd_toNat]
    exact Nat.mod_eq_of_lt (by simpa [count, weight, Nat.add_comm] using hfit)
  have hgt : UInt256.gt count (weight + count) = ⟨0⟩ :=
    Reasoning.Theory.ugt_zero (by rw [hsumNat]; omega)
  have rd1842' := rd1842
  rw [show voteProposalCountWord (voteAfterVoteMap σ I) I = count from rfl,
      show voteSenderWeightWord (voteAfterVoteMap σ I) I = weight from rfl, hgt,
      show UInt256.isZero (⟨0⟩ : UInt256) = ⟨1⟩ from by decide] at rd1842'
  have rd1866 := evm_run rd1842' with [push2 ⟨1866⟩, jumpiT (by decide) (by jump_dest)]
  have rd662 := evm_run rd1866 with [jumpdest, swap3, swap2, pop, pop, jump (by jump_dest)]
  exact ⟨_, _, by
    simpa [count, weight] using rd662⟩

theorem ballotVoteX_success {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4) (hperm : I.perm = true)
    (hweight : voteSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : voteSenderVotedByte σ I = ⟨0⟩)
    (hbound :
      (voteProposalWord I).toNat < (voteProposalsLengthWord (voteAfterVoteMap σ I) I).toNat)
    (hfit :
      (voteProposalCountWord (voteAfterVoteMap σ I) I).toNat +
          (voteSenderWeightWord (voteAfterVoteMap σ I) I).toNat <
        UInt256.size)
    (hreach : ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨137⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDret ballotBytecode g (initState σ σ₀ g A I)
      (voteSuccessMap σ I) ByteArray.empty := by
  obtain ⟨_, _, rd662⟩ := ballotVoteX_afterCheckedAdd
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g) (sel := sel)
    hsz36 hsize hszhi hperm hweight hvoted hbound hfit hreach
  have rd665 := evm_run rd662 with [jumpdest, swap1, swap2]
  obtain ⟨_, _, rd666⟩ := rd665.sstore hperm (by decide) (by evm_ov)
  have rd156 := evm_run rd666 with [pop, pop, pop, pop, jump (by jump_dest), jumpdest]
  exact by
    simpa [voteSuccessMap, voteUpdatedProposalCount, u256_add_comm] using
      rd156.stop (by decide) (by evm_ov)

theorem ballotVoteX_weightRevert {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hweight : voteSenderWeightWord σ I = ⟨0⟩)
    (hreach : ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨137⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev ballotBytecode g (initState σ σ₀ g A I) := by
  obtain ⟨_, _, rd425⟩ := ballotVoteX_decoded
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g) (sel := sel) hsz36 hsize hszhi hreach
  have rd440 := evm_run rd425 with [
    jumpdest, caller, push0, swap1, dup2,
    raw mstore 0 (voteKeyMem I) (UInt256.ofNat 3) (by decide)
      mem_cost (by simp [voteKeyMem, voteSourceWord]) (by decide) (by evm_ov),
    push1 ⟨1⟩, push1 ⟨32⟩,
    raw mstore 0 (voteHashMem I) (UInt256.ofNat 3) (by decide)
      mem_cost (by
        change (UInt256.toByteArray (⟨1⟩ : UInt256)).write 0 (voteKeyMem I) 32 32 =
          voteHashMem I
        rfl) (by decide) (by evm_ov),
    push1 ⟨64⟩, dup2,
    raw keccak256 0 (voteSenderSlot I) (UInt256.ofNat 3) (by decide)
      mem_cost (voteSenderKeccakSlot I) (by decide) (by evm_ov),
    dup1]
  obtain ⟨_, _, rd442₀⟩ := rd440.sload (by decide) (by evm_ov)
  obtain ⟨_, _, rd442⟩ : ∃ k C, RD ballotBytecode I g
      (initState σ σ₀ g A I) ⟨442⟩
      [voteSenderWeightWord σ I, voteSenderSlot I, ⟨0⟩, voteProposalWord I, ⟨156⟩, sel]
      (voteHashMem I) (UInt256.ofNat 3) ByteArray.empty σ k C := by
    exact ⟨_, _, by simpa [voteSenderWeightWord, initState] using rd442₀⟩
  have rd444 := evm_run rd442 with [swap1, swap2, sub]
  have hsubzero : UInt256.sub ⟨0⟩ (voteSenderWeightWord σ I) = ⟨0⟩ := by
    rw [hweight]
    decide
  have rd444' := rd444
  rw [hsubzero] at rd444'
  have rd449 := evm_run rd444' with [push2 ⟨516⟩, jumpiNT (by decide)]
  have rd452 := evm_run rd449 with [
    push1 ⟨64⟩,
    raw mload 0 ⟨128⟩ (UInt256.ofNat 3) (by decide)
      mem_cost (voteHashMem_mload64 I) (by decide) (by evm_ov)]
  have rd456 := rd452.pushConst ⟨0x461bcd⟩ (width := 3) (op := .PUSH3)
    (by decide) (by decide) (by evm_ov)
  have rd475 := evm_run rd456 with [
    push1 ⟨229⟩, shl, dup2,
    raw mstore 6 (voteErrorMem0 I) (UInt256.ofNat 5)
      (by decide) mem_cost (by rfl) (by decide) (by evm_ov),
    push1 ⟨32⟩, push1 ⟨4⟩, dup3, add,
    raw mstore 3 (voteErrorMem1 I) (UInt256.ofNat 6)
      (by decide) mem_cost (by rfl) (by decide) (by evm_ov),
    push1 ⟨20⟩, push1 ⟨36⟩, dup3, add,
    raw mstore 3 (voteWeightErrorMem2 I) (UInt256.ofNat 7)
      (by decide) mem_cost (by rfl) (by decide) (by evm_ov)]
  have rd496 := rd475.pushConst voteWeightStringRaw (width := 20) (op := .PUSH20)
    (by decide) (by decide) (by evm_ov)
  exact evm_run rd496 with [
    push1 ⟨96⟩, shl, push1 ⟨68⟩, dup3, add,
    raw mstore 3 (voteWeightErrorMem3 I) (UInt256.ofNat 8)
      (by decide) mem_cost (by rfl) (by decide) (by evm_ov),
    push1 ⟨100⟩, add,
    jumpdest, push1 ⟨64⟩,
    raw mload 0 ⟨128⟩ (UInt256.ofNat 8) (by decide)
      mem_cost (voteWeightErrorMem3_mload64 I) (by decide) (by evm_ov),
    dup1, swap2, sub, swap1,
    raw rev 0 (by decide) mem_cost (by evm_ov)]

theorem ballotVoteX_votedRevert {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hweight : voteSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : voteSenderVotedByte σ I ≠ ⟨0⟩)
    (hreach : ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨137⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev ballotBytecode g (initState σ σ₀ g A I) := by
  obtain ⟨_, _, rd516⟩ := ballotVoteX_afterWeight
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g) (sel := sel)
    hsz36 hsize hszhi hweight hreach
  have rd521 := evm_run rd516 with [jumpdest, push1 ⟨1⟩, dup2, add]
  obtain ⟨_, _, rd522₀⟩ := rd521.sload (by decide) (by evm_ov)
  obtain ⟨_, _, rd522⟩ : ∃ k C, RD ballotBytecode I g
      (initState σ σ₀ g A I) ⟨522⟩
      [voteSenderPackedWord σ I, voteSenderSlot I, voteProposalWord I, ⟨156⟩, sel]
      (voteHashMem I) (UInt256.ofNat 3) ByteArray.empty σ k C := by
    exact ⟨_, _, by
      simpa [voteSenderPackedWord, voteSenderPackedSlot, initState] using rd522₀⟩
  have rd525 := evm_run rd522 with [push1 ⟨255⟩, and, iszero]
  have hzero : UInt256.isZero (UInt256.land ⟨255⟩ (voteSenderPackedWord σ I)) = ⟨0⟩ := by
    rw [u256_land_comm]
    change UInt256.isZero (voteSenderVotedByte σ I) = ⟨0⟩
    exact isZero_eq_zero_of_ne hvoted
  have rd525' := rd525
  rw [hzero] at rd525'
  have rd530 := evm_run rd525' with [push2 ⟨586⟩, jumpiNT (by decide)]
  have rd533 := evm_run rd530 with [
    push1 ⟨64⟩,
    raw mload 0 ⟨128⟩ (UInt256.ofNat 3) (by decide)
      mem_cost (voteHashMem_mload64 I) (by decide) (by evm_ov)]
  have rd537 := rd533.pushConst ⟨0x461bcd⟩ (width := 3) (op := .PUSH3)
    (by decide) (by decide) (by evm_ov)
  have rd556 := evm_run rd537 with [
    push1 ⟨229⟩, shl, dup2,
    raw mstore 6 (voteErrorMem0 I) (UInt256.ofNat 5)
      (by decide) mem_cost (by rfl) (by decide) (by evm_ov),
    push1 ⟨32⟩, push1 ⟨4⟩, dup3, add,
    raw mstore 3 (voteErrorMem1 I) (UInt256.ofNat 6)
      (by decide) mem_cost (by rfl) (by decide) (by evm_ov),
    push1 ⟨14⟩, push1 ⟨36⟩, dup3, add,
    raw mstore 3 (voteVotedErrorMem2 I) (UInt256.ofNat 7)
      (by decide) mem_cost (by rfl) (by decide) (by evm_ov)]
  have rd571 := rd556.pushConst voteVotedStringRaw (width := 14) (op := .PUSH14)
    (by decide) (by decide) (by evm_ov)
  exact evm_run rd571 with [
    push1 ⟨145⟩, shl, push1 ⟨68⟩, dup3, add,
    raw mstore 3 (voteVotedErrorMem3 I) (UInt256.ofNat 8)
      (by decide) mem_cost (by rfl) (by decide) (by evm_ov),
    push1 ⟨100⟩, add, push2 ⟨507⟩, jump (by jump_dest),
    jumpdest, push1 ⟨64⟩,
    raw mload 0 ⟨128⟩ (UInt256.ofNat 8) (by decide)
      mem_cost (voteVotedErrorMem3_mload64 I) (by decide) (by evm_ov),
    dup1, swap2, sub, swap1,
    raw rev 0 (by decide) mem_cost (by evm_ov)]

theorem ballotVoteX_oob {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4) (hperm : I.perm = true)
    (hweight : voteSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : voteSenderVotedByte σ I = ⟨0⟩)
    (hbound :
      ¬ (voteProposalWord I).toNat < (voteProposalsLengthWord (voteAfterVoteMap σ I) I).toNat)
    (hreach : ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨137⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev ballotBytecode g (initState σ σ₀ g A I) := by
  obtain ⟨_, _, rd611⟩ := permSplit_true hperm (ballotVoteX_afterSenderStores
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g) (sel := sel)
    hsz36 hsize hszhi hweight hvoted hreach)
  have rd612 := evm_run rd611 with [dup2]
  obtain ⟨_, _, rd613₀⟩ := rd612.sload (by decide) (by evm_ov)
  obtain ⟨_, _, rd613⟩ : ∃ k C, RD ballotBytecode I g
      (initState σ σ₀ g A I) ⟨613⟩
      [voteSenderWeightWord (voteAfterVoteMap σ I) I, ⟨2⟩, voteSenderSlot I,
        voteProposalWord I, ⟨156⟩, sel]
      (voteHashMem I) (UInt256.ofNat 3) ByteArray.empty (voteAfterVoteMap σ I) k C := by
    exact ⟨_, _, by simpa [voteSenderWeightWord, initState] using rd613₀⟩
  have rd614 := evm_run rd613 with [dup2]
  obtain ⟨_, _, rd615₀⟩ := rd614.sload (by decide) (by evm_ov)
  obtain ⟨_, _, rd615⟩ : ∃ k C, RD ballotBytecode I g
      (initState σ σ₀ g A I) ⟨615⟩
      [voteProposalsLengthWord (voteAfterVoteMap σ I) I,
        voteSenderWeightWord (voteAfterVoteMap σ I) I, ⟨2⟩, voteSenderSlot I,
        voteProposalWord I, ⟨156⟩, sel]
      (voteHashMem I) (UInt256.ofNat 3) ByteArray.empty (voteAfterVoteMap σ I) k C := by
    exact ⟨_, _, by simpa [voteProposalsLengthWord, initState] using rd615₀⟩
  have hlt : UInt256.lt (voteProposalWord I) (voteProposalsLengthWord (voteAfterVoteMap σ I) I)
      = ⟨0⟩ :=
    ult_zero (Nat.le_of_not_gt hbound)
  have rd621 := evm_run rd615 with [swap1, swap2, swap1, dup5, swap1, dup2, lt]
  have rd621' := rd621
  rw [hlt] at rd621'
  have rd1815 := evm_run rd621' with [
    push2 ⟨633⟩, jumpiNT (by decide), push2 ⟨633⟩, push2 ⟨1815⟩, jump (by jump_dest)]
  exact RD.ballotPanic32Revert1815 rd1815
    (by simp only [List.length_cons, List.length_nil]; omega)


theorem ballotVoteX_overflow {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4) (hperm : I.perm = true)
    (hweight : voteSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : voteSenderVotedByte σ I = ⟨0⟩)
    (hbound :
      (voteProposalWord I).toNat < (voteProposalsLengthWord (voteAfterVoteMap σ I) I).toNat)
    (hover : UInt256.size ≤
      (voteProposalCountWord (voteAfterVoteMap σ I) I).toNat +
        (voteSenderWeightWord (voteAfterVoteMap σ I) I).toNat)
    (hreach : ∃ k C, RD ballotBytecode I g (initState σ σ₀ g A I) ⟨137⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev ballotBytecode g (initState σ σ₀ g A I) := by
  obtain ⟨_, _, rd1835⟩ := ballotVoteX_toCheckedAdd
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g) (sel := sel)
    hsz36 hsize hszhi hperm hweight hvoted hbound hreach
  let count := voteProposalCountWord (voteAfterVoteMap σ I) I
  let weight := voteSenderWeightWord (voteAfterVoteMap σ I) I
  have rd1842 := evm_run rd1835 with [jumpdest, dup1, dup3, add, dup1, dup3, gt, iszero]
  have hgt : UInt256.gt count (weight + count) = ⟨1⟩ := by
    exact u256_gt_add_right_of_overflow' count weight (by simpa [count, weight] using hover)
  have rd1842' := rd1842
  rw [show voteProposalCountWord (voteAfterVoteMap σ I) I = count from rfl,
      show voteSenderWeightWord (voteAfterVoteMap σ I) I = weight from rfl, hgt,
      show UInt256.isZero (⟨1⟩ : UInt256) = ⟨0⟩ from by decide] at rd1842'
  have rd1847 := evm_run rd1842' with [push2 ⟨1866⟩, jumpiNT (by decide)]
  exact RD.ballotPanic11Revert1847 rd1847
    (by simp only [List.length_cons, List.length_nil]; omega)


section Boundary

variable {σ : AccountMap} {I : ExecutionEnv} {acc : Account}

theorem voteSenderWeightAt_of_get? (hacc : σ.get? I.codeOwner = some acc) :
    voteSenderWeightAt acc.storage I = voteSenderWeightWord σ I :=
  (solcSlotWord_of_get? hacc _).symm

theorem voteSenderVotedByteAt_of_get? (hacc : σ.get? I.codeOwner = some acc) :
    voteSenderVotedByteAt acc.storage I = voteSenderVotedByte σ I := by
  unfold voteSenderVotedByteAt voteSenderVotedByte voteSenderPackedAt
  rw [show voteSenderPackedWord σ I = SlotMap.load acc.storage (voteSenderPackedSlot I) from
    solcSlotWord_of_get? hacc _]

theorem voteAfterVoteMap_eq (hacc : σ.get? I.codeOwner = some acc) :
    voteAfterVoteMap σ I =
      σ.insert I.codeOwner { acc with storage := voteAfterVoteSlots acc.storage I } := by
  have hword : voteSenderVotedStoreWord σ I = voteSenderVotedStoreAt acc.storage I := by
    unfold voteSenderVotedStoreWord voteSenderVotedStoreAt voteSenderPackedAt
    rw [show voteSenderPackedWord σ I = SlotMap.load acc.storage (voteSenderPackedSlot I) from
      solcSlotWord_of_get? hacc _]
  unfold voteAfterVoteMap voteAfterVotedMap
  rw [hword, sstoreAccountMap_of_get? hacc, sstoreAccountMap_insert_storage]
  rfl

theorem voteProposalsLengthAt_afterVote (hacc : σ.get? I.codeOwner = some acc) :
    voteProposalsLengthAt (voteAfterVoteSlots acc.storage I) =
      voteProposalsLengthWord (voteAfterVoteMap σ I) I := by
  rw [voteAfterVoteMap_eq hacc]
  exact (solcSlotWord_insert_storage σ I acc _ _).symm

theorem voteProposalCountAt_afterVote (hacc : σ.get? I.codeOwner = some acc) :
    voteProposalCountAt (voteAfterVoteSlots acc.storage I) I =
      voteProposalCountWord (voteAfterVoteMap σ I) I := by
  rw [voteAfterVoteMap_eq hacc]
  exact (solcSlotWord_insert_storage σ I acc _ _).symm

theorem voteSenderWeightAt_afterVote (hacc : σ.get? I.codeOwner = some acc) :
    voteSenderWeightAt (voteAfterVoteSlots acc.storage I) I =
      voteSenderWeightWord (voteAfterVoteMap σ I) I := by
  rw [voteAfterVoteMap_eq hacc]
  exact (solcSlotWord_insert_storage σ I acc _ _).symm

theorem voteSuccessMap_eq (hacc : σ.get? I.codeOwner = some acc) :
    voteSuccessMap σ I =
      σ.insert I.codeOwner { acc with storage := voteFinalSlots acc.storage I } := by
  have hword : voteUpdatedProposalCount σ I = voteUpdatedProposalCountAt acc.storage I := by
    unfold voteUpdatedProposalCount voteUpdatedProposalCountAt
    rw [voteProposalCountAt_afterVote hacc, voteSenderWeightAt_afterVote hacc]
  unfold voteSuccessMap
  rw [hword, voteAfterVoteMap_eq hacc, sstoreAccountMap_insert_storage]
  rfl

end Boundary

/-! ## Dispatch/decode glue -/

theorem ballotVoteSelector_size {I : ExecutionEnv}
    (hsel : ((⟨#[0x01, 0x21, 0xb9, 0x3f]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (⟨#[0x01, 0x21, 0xb9, 0x3f]⟩ : ByteArray).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem ballotDispatch_vote {cd : ByteArray}
    (hsel : ((⟨#[0x01, 0x21, 0xb9, 0x3f]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg ballotContract cd = some voteTransition := by
  refine dispatchMsg_eq_some_of_split (pre := []) (post := [proposalsGetter,
      chairpersonGetter, delegateTransition, winningProposalTransition, giveRightToVoteTransition,
      votersGetter, winnerNameTransition])
    rfl rfl ?_ (by rw [selectorOf, ballotVoteSelectorBytes]; exact hsel)
  intro t ht
  cases ht

theorem ballotVoteBodyCore_short
    {σ σ₀ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = ballotBytecode) (hsize : I.calldata.size < UInt256.size)
    (hsel : ((⟨#[0x01, 0x21, 0xb9, 0x3f]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hreach : ∃ k C, RD ballotBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨137⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hshort : I.calldata.size < 36) :
    runtimeRefinementFor ballotConfig ballotContract
      σ σ₀ g A I := by
  have hsz4 := ballotVoteSelector_size hsel
  have hd := ballotDispatch_vote (cd := I.calldata) hsel
  have hdec := ballotDecode_vote_none_short (I := I) hshort
  exact (ballotVoteX_decodeRevert_short (g := Sat256.ofUInt256 g)
      hsz4 hsize hshort hreach)
    |>.reEquivDecodingFailed hcode hd hdec

theorem ballotVoteBodyCore_huge
    {σ σ₀ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = ballotBytecode) (hsize : I.calldata.size < UInt256.size)
    (hsel : ((⟨#[0x01, 0x21, 0xb9, 0x3f]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hreach : ∃ k C, RD ballotBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨137⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hbigge : 2 ^ 255 + 4 ≤ I.calldata.size) :
    runtimeRefinementFor ballotConfig ballotContract
      σ σ₀ g A I := by
  have hd := ballotDispatch_vote (cd := I.calldata) hsel
  have hdec := ballotDecode_vote_none_huge (I := I) hbigge
  exact (ballotVoteX_decodeRevert_huge (g := Sat256.ofUInt256 g)
      hsize hbigge hreach)
    |>.reEquivDecodingFailed hcode hd hdec

theorem ballotVoteBodyCore_weight
    {σ σ₀ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = ballotBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : ((⟨#[0x01, 0x21, 0xb9, 0x3f]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hreach : ∃ k C, RD ballotBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨137⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hsz36 : 36 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hweight : voteSenderWeightWord σ I = ⟨0⟩)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor ballotConfig ballotContract
      σ σ₀ g A I := by
  have hd := ballotDispatch_vote (cd := I.calldata) hsel
  have hdec := ballotDecode_vote_ok (I := I) hsz36 hbig
  obtain ⟨acc, hacc⟩ := Option.ne_none_iff_exists'.1 hexists
  have hex := codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hbody := ballotVoteBodyReverts_weight hex acc.storage I
    (by simp only [initState]; exact hwv)
    (by simp [initState])
    (by
      rw [voteSenderWeightAt_of_get? hacc]
      exact hweight)
  rw [setStorage_initState_self hacc] at hbody
  exact (ballotVoteX_weightRevert (g := Sat256.ofUInt256 g)
      hsz36 hsize hbig hweight hreach)
    |>.reEquivExecutionRevert hcode hd hdec hbody

theorem ballotVoteBodyCore_success
    {σ σ₀ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = ballotBytecode) (hsize : I.calldata.size < UInt256.size)
    (hperm : I.perm = true) (hwv : I.weiValue = ⟨0⟩)
    (hsel : ((⟨#[0x01, 0x21, 0xb9, 0x3f]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hreach : ∃ k C, RD ballotBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨137⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hsz36 : 36 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hweight : voteSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : voteSenderVotedByte σ I = ⟨0⟩)
    (hbound :
      (voteProposalWord I).toNat <
        (voteProposalsLengthWord (voteAfterVoteMap σ I) I).toNat)
    (hfit :
      (voteProposalCountWord (voteAfterVoteMap σ I) I).toNat +
          (voteSenderWeightWord (voteAfterVoteMap σ I) I).toNat <
        UInt256.size)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor ballotConfig ballotContract
      σ σ₀ g A I := by
  have hd := ballotDispatch_vote (cd := I.calldata) hsel
  have hdec := ballotDecode_vote_ok (I := I) hsz36 hbig
  obtain ⟨acc, hacc⟩ := Option.ne_none_iff_exists'.1 hexists
  have hex := codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hbody := ballotVoteBodyReturns hex acc.storage I
    (by simp only [initState]; exact hwv)
    (by simp [initState])
    (by
      rw [voteSenderWeightAt_of_get? hacc]
      exact hweight)
    (by
      rw [voteSenderVotedByteAt_of_get? hacc]
      exact hvoted)
    (by
      rw [voteProposalsLengthAt_afterVote hacc]
      exact hbound)
    (by
      rw [voteProposalCountAt_afterVote hacc, voteSenderWeightAt_afterVote hacc]
      exact hfit)
    (by simp only [initState]; exact hperm)
  rw [setStorage_initState_self hacc] at hbody
  have hacc' : voteSuccessMap σ I =
      ((initState σ σ₀ (Sat256.ofUInt256 g) A I).setStorage
        (voteFinalSlots acc.storage I)).accountMap := by
    rw [setStorage_initState_accountMap hacc, voteSuccessMap_eq hacc]
  exact (ballotVoteX_success (g := Sat256.ofUInt256 g)
      hsz36 hsize hbig hperm hweight hvoted hbound hfit hreach)
    |>.reEquivExecutionGen hcode hd hdec hbody hacc'
      (returnEquiv.fallthrough rfl rfl (by native_decide))

theorem ballotVoteBodyCore_overflow
    {σ σ₀ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = ballotBytecode) (hsize : I.calldata.size < UInt256.size)
    (hperm : I.perm = true) (hwv : I.weiValue = ⟨0⟩)
    (hsel : ((⟨#[0x01, 0x21, 0xb9, 0x3f]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hreach : ∃ k C, RD ballotBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨137⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hsz36 : 36 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hweight : voteSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : voteSenderVotedByte σ I = ⟨0⟩)
    (hbound :
      (voteProposalWord I).toNat <
        (voteProposalsLengthWord (voteAfterVoteMap σ I) I).toNat)
    (hover : UInt256.size ≤
      (voteProposalCountWord (voteAfterVoteMap σ I) I).toNat +
        (voteSenderWeightWord (voteAfterVoteMap σ I) I).toNat)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor ballotConfig ballotContract
      σ σ₀ g A I := by
  have hd := ballotDispatch_vote (cd := I.calldata) hsel
  have hdec := ballotDecode_vote_ok (I := I) hsz36 hbig
  obtain ⟨acc, hacc⟩ := Option.ne_none_iff_exists'.1 hexists
  have hex := codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hbody := ballotVoteBodyReverts_overflow hex acc.storage I
    (by simp only [initState]; exact hwv)
    (by simp [initState])
    (by
      rw [voteSenderWeightAt_of_get? hacc]
      exact hweight)
    (by
      rw [voteSenderVotedByteAt_of_get? hacc]
      exact hvoted)
    (by
      rw [voteProposalsLengthAt_afterVote hacc]
      exact hbound)
    (by
      rw [voteProposalCountAt_afterVote hacc, voteSenderWeightAt_afterVote hacc]
      exact hover)
    (by simp only [initState]; exact hperm)
  rw [setStorage_initState_self hacc] at hbody
  exact (ballotVoteX_overflow (g := Sat256.ofUInt256 g)
      hsz36 hsize hbig hperm hweight hvoted hbound hover hreach)
    |>.reEquivExecutionRevert hcode hd hdec hbody

theorem ballotVoteBodyCore_oob
    {σ σ₀ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = ballotBytecode) (hsize : I.calldata.size < UInt256.size)
    (hperm : I.perm = true) (hwv : I.weiValue = ⟨0⟩)
    (hsel : ((⟨#[0x01, 0x21, 0xb9, 0x3f]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hreach : ∃ k C, RD ballotBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨137⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hsz36 : 36 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hweight : voteSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : voteSenderVotedByte σ I = ⟨0⟩)
    (hbound :
      ¬ (voteProposalWord I).toNat <
        (voteProposalsLengthWord (voteAfterVoteMap σ I) I).toNat)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor ballotConfig ballotContract
      σ σ₀ g A I := by
  have hd := ballotDispatch_vote (cd := I.calldata) hsel
  have hdec := ballotDecode_vote_ok (I := I) hsz36 hbig
  obtain ⟨acc, hacc⟩ := Option.ne_none_iff_exists'.1 hexists
  have hex := codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hbody := ballotVoteBodyReverts_oob hex acc.storage I
    (by simp only [initState]; exact hwv)
    (by simp [initState])
    (by
      rw [voteSenderWeightAt_of_get? hacc]
      exact hweight)
    (by
      rw [voteSenderVotedByteAt_of_get? hacc]
      exact hvoted)
    (by
      rw [voteProposalsLengthAt_afterVote hacc]
      exact hbound)
    (by simp only [initState]; exact hperm)
  rw [setStorage_initState_self hacc] at hbody
  exact (ballotVoteX_oob (g := Sat256.ofUInt256 g)
      hsz36 hsize hbig hperm hweight hvoted hbound hreach)
    |>.reEquivExecutionRevert hcode hd hdec hbody

theorem ballotVoteBodyCore_static
    {σ σ₀ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = ballotBytecode) (hsize : I.calldata.size < UInt256.size)
    (hpf : I.perm = false) (hwv : I.weiValue = ⟨0⟩)
    (hsel : ((⟨#[0x01, 0x21, 0xb9, 0x3f]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hreach : ∃ k C, RD ballotBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨137⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hsz36 : 36 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hweight : voteSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : voteSenderVotedByte σ I = ⟨0⟩)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor ballotConfig ballotContract
      σ σ₀ g A I := by
  have hd := ballotDispatch_vote (cd := I.calldata) hsel
  have hdec := ballotDecode_vote_ok (I := I) hsz36 hbig
  obtain ⟨acc, hacc⟩ := Option.ne_none_iff_exists'.1 hexists
  have hex := codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hbody := ballotVoteBodyStatic hex acc.storage I
    (by simp only [initState]; exact hwv)
    (by simp [initState])
    (by
      rw [voteSenderWeightAt_of_get? hacc]
      exact hweight)
    (by
      rw [voteSenderVotedByteAt_of_get? hacc]
      exact hvoted)
    (by simp only [initState]; exact hpf)
  rw [setStorage_initState_self hacc] at hbody
  exact (permSplit_false hpf (ballotVoteX_afterSenderStores (g := Sat256.ofUInt256 g)
      hsz36 hsize hbig hweight hvoted hreach))
    |>.reEquivStaticHalt hcode hd hdec hbody

theorem ballotVoteBodyCore_voted
    {σ σ₀ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = ballotBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : ((⟨#[0x01, 0x21, 0xb9, 0x3f]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hreach : ∃ k C, RD ballotBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨137⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hsz36 : 36 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hweight : voteSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : voteSenderVotedByte σ I ≠ ⟨0⟩)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor ballotConfig ballotContract
      σ σ₀ g A I := by
  have hd := ballotDispatch_vote (cd := I.calldata) hsel
  have hdec := ballotDecode_vote_ok (I := I) hsz36 hbig
  obtain ⟨acc, hacc⟩ := Option.ne_none_iff_exists'.1 hexists
  have hex := codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hbody := ballotVoteBodyReverts_voted hex acc.storage I
    (by simp only [initState]; exact hwv)
    (by simp [initState])
    (by
      rw [voteSenderWeightAt_of_get? hacc]
      exact hweight)
    (by
      rw [voteSenderVotedByteAt_of_get? hacc]
      exact hvoted)
  rw [setStorage_initState_self hacc] at hbody
  exact (ballotVoteX_votedRevert (g := Sat256.ofUInt256 g)
      hsz36 hsize hbig hweight hvoted hreach)
    |>.reEquivExecutionRevert hcode hd hdec hbody

theorem ballotVoteBodyCore
    {σ σ₀ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = ballotBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : ((⟨#[0x01, 0x21, 0xb9, 0x3f]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hreach : ∃ k C, RD ballotBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨137⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor ballotConfig ballotContract
      σ σ₀ g A I := by
  by_cases hsz36 : 36 ≤ I.calldata.size
  · by_cases hbig : I.calldata.size < 2 ^ 255 + 4
    · by_cases hweight : voteSenderWeightWord σ I = ⟨0⟩
      · exact ballotVoteBodyCore_weight (hexists := hexists) hcode hsize hwv hsel hreach hsz36 hbig hweight
      · by_cases hvoted : voteSenderVotedByte σ I = ⟨0⟩
        · by_cases hperm : I.perm = true
          swap
          · exact ballotVoteBodyCore_static (hexists := hexists) hcode hsize (by simpa using hperm) hwv hsel hreach
              hsz36 hbig hweight hvoted
          by_cases hbound :
            (voteProposalWord I).toNat <
              (voteProposalsLengthWord (voteAfterVoteMap σ I) I).toNat
          · by_cases hfit :
              (voteProposalCountWord (voteAfterVoteMap σ I) I).toNat +
                  (voteSenderWeightWord (voteAfterVoteMap σ I) I).toNat <
                UInt256.size
            · exact ballotVoteBodyCore_success (hexists := hexists) hcode hsize hperm hwv hsel hreach hsz36 hbig
                hweight hvoted hbound hfit
            · have hover :
                UInt256.size ≤
                  (voteProposalCountWord (voteAfterVoteMap σ I) I).toNat +
                    (voteSenderWeightWord (voteAfterVoteMap σ I) I).toNat := by
                omega
              exact ballotVoteBodyCore_overflow (hexists := hexists) hcode hsize hperm hwv hsel hreach hsz36 hbig
                hweight hvoted hbound hover
          · exact ballotVoteBodyCore_oob (hexists := hexists) hcode hsize hperm hwv hsel hreach hsz36 hbig hweight
              hvoted hbound
        · exact ballotVoteBodyCore_voted (hexists := hexists) hcode hsize hwv hsel hreach hsz36 hbig hweight hvoted
    · exact ballotVoteBodyCore_huge hcode hsize hsel hreach (by omega)
  · have hshort : I.calldata.size < 36 := by omega
    exact ballotVoteBodyCore_short hcode hsize hsel hreach hshort

end Ballot
