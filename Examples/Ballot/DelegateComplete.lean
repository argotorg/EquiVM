import Examples.Ballot.DelegateTailGeneral
import Examples.Ballot.DelegateOOG

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000
set_option maxHeartbeats 4000000

namespace Ballot

/-! ## Delegate tail wrappers after a finite chain exit -/

theorem ballotDelegateTailWeightRevertEquiv_general
    {σ σ₀ A I}
    {g : UInt256} {sel w : UInt256} {L : Store}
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
        (.ok { contract := ballotContract, locals := L }
          (initState σ σ₀ (Sat256.ofUInt256 g) A I)))
    (hL : delegateLoopLocals I w L)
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
  have hweightStele := hweight
  have hvotedStele := hvoted
  have hdelegateWeightStele := hdelegateWeight
  have hbody := ballotDelegateBodyReverts_tailDelegateWeight_general hex acc.storage I w L hL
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
      (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
      (g := Sat256.ofUInt256 g) (sel := sel) (w := w) hcanonTail hdelegateWeight hreach)
    |>.reEquivExecutionRevert hcode hd hdec hbody

/-- Static mode (after the delegation chain): both sides halt at the packed sender write. -/
theorem ballotDelegateTailStaticEquiv_general
    {σ σ₀ A I}
    {g : UInt256} {sel w : UInt256} {L : Store}
    (hcode : I.code = ballotBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩) (hpf : I.perm = false)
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
        (.ok { contract := ballotContract, locals := L }
          (initState σ σ₀ (Sat256.ofUInt256 g) A I)))
    (hL : delegateLoopLocals I w L)
    (hdelegateWeight : delegateVoterWeightWord σ I w ≠ ⟨0⟩)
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
  have hbody := ballotDelegateBodyStatic_tail_general hex acc.storage I w L hL
    (by simp only [initState]; exact hwv)
    (by simp [initState])
    hcanonInit
    (by rw [delegateSenderWeightAt_of_get? hacc]; exact hweight)
    (by rw [delegateSenderVotedByteAt_of_get? hacc]; exact hvoted)
    hnotself
    (by rw [setStorage_initState_self hacc]; exact hwhile)
    (by rw [delegateTailVoterWeightAt_of_get? hacc]; exact hdelegateWeight)
    (by simp only [initState]; exact hpf)
  rw [setStorage_initState_self hacc] at hbody
  exact (permSplit_false hpf (ballotDelegateX_tailAfterSenderPackedStoreFrom1134
      (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
      (g := Sat256.ofUInt256 g) (sel := sel) (w := w) hcanonTail hdelegateWeight hreach))
    |>.reEquivStaticHalt hcode hd hdec hbody

theorem ballotDelegateTailNotVotedSuccessEquiv_general
    {σ σ₀ A I}
    {g : UInt256} {sel w : UInt256} {L : Store}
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
        (.ok { contract := ballotContract, locals := L }
          (initState σ σ₀ (Sat256.ofUInt256 g) A I)))
    (hL : delegateLoopLocals I w L)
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
  have hweightStele := hweight
  have hvotedStele := hvoted
  have hdelegateWeightStele := hdelegateWeight
  have hdelegateNotVotedStele :
      delegateVoterVotedByte (delegateTailAfterSenderMap σ I w) I w = ⟨0⟩ := by
    exact hdelegateNotVoted
  have hfitStele :
      (delegateVoterWeightWord (delegateTailAfterSenderMap σ I w) I w).toNat +
          (delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I).toNat <
        UInt256.size := by
    exact hfit
  have hbody := ballotDelegateBodyReturns_tailNotVoted_general hex acc.storage I w L hL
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
    (g := Sat256.ofUInt256 g) (sel := sel) (w := w) hcanonTail hdelegateWeight
    hreach
  exact (ballotDelegateX_tailNotVotedSuccessFrom1211
      (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := Sat256.ofUInt256 g)
      (sel := sel) (w := w) hperm hdelegateNotVoted hfit hreach1211)
    |>.reEquivExecutionGen hcode hd hdec hbody
      (by rw [setStorage_initState_accountMap hacc, delegateTailFalseSuccessMap_eq hacc])
      (returnEquiv.fallthrough rfl rfl (by native_decide))

theorem ballotDelegateTailNotVotedOverflowEquiv_general
    {σ σ₀ A I}
    {g : UInt256} {sel w : UInt256} {L : Store}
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
        (.ok { contract := ballotContract, locals := L }
          (initState σ σ₀ (Sat256.ofUInt256 g) A I)))
    (hL : delegateLoopLocals I w L)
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
  have hweightStele := hweight
  have hvotedStele := hvoted
  have hdelegateWeightStele := hdelegateWeight
  have hdelegateNotVotedStele :
      delegateVoterVotedByte (delegateTailAfterSenderMap σ I w) I w = ⟨0⟩ := by
    exact hdelegateNotVoted
  have hoverStele : UInt256.size ≤
      (delegateVoterWeightWord (delegateTailAfterSenderMap σ I w) I w).toNat +
        (delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I).toNat := by
    exact hover
  have hbody := ballotDelegateBodyReverts_tailNotVotedOverflow_general hex acc.storage I w L hL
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
    (g := Sat256.ofUInt256 g) (sel := sel) (w := w) hcanonTail hdelegateWeight
    hreach
  exact (ballotDelegateX_tailNotVotedOverflowFrom1211
      (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := Sat256.ofUInt256 g)
      (sel := sel) (w := w) hdelegateNotVoted hover hreach1211)
    |>.reEquivExecutionRevert hcode hd hdec hbody

theorem ballotDelegateTailVotedSuccessEquiv_general
    {σ σ₀ A I}
    {g : UInt256} {sel w : UInt256} {L : Store}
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
        (.ok { contract := ballotContract, locals := L }
          (initState σ σ₀ (Sat256.ofUInt256 g) A I)))
    (hL : delegateLoopLocals I w L)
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
  have hweightStele := hweight
  have hvotedStele := hvoted
  have hdelegateWeightStele := hdelegateWeight
  have hdelegateVotedStele :
      delegateVoterVotedByte (delegateTailAfterSenderMap σ I w) I w ≠ ⟨0⟩ := by
    exact hdelegateVoted
  have hboundStele :
      (delegateVoterVoteWord (delegateTailAfterSenderMap σ I w) I w).toNat <
        (delegateTailProposalsLengthWord σ I w).toNat := by
    exact hbound
  have hfitStele :
      (delegateTailProposalCountWord σ I w).toNat +
          (delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I).toNat <
        UInt256.size := by
    exact hfit
  have hbody := ballotDelegateBodyReturns_tailVoted_general hex acc.storage I w L hL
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
    (g := Sat256.ofUInt256 g) (sel := sel) (w := w) hcanonTail hdelegateWeight
    hreach
  exact (ballotDelegateX_tailVotedSuccessFrom1211
      (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := Sat256.ofUInt256 g)
      (sel := sel) (w := w) hperm hdelegateVoted hbound hfit hreach1211)
    |>.reEquivExecutionGen hcode hd hdec hbody
      (by rw [setStorage_initState_accountMap hacc, delegateTailTrueSuccessMap_eq hacc])
      (returnEquiv.fallthrough rfl rfl (by native_decide))

theorem ballotDelegateTailVotedOobEquiv_general
    {σ σ₀ A I}
    {g : UInt256} {sel w : UInt256} {L : Store}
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
        (.ok { contract := ballotContract, locals := L }
          (initState σ σ₀ (Sat256.ofUInt256 g) A I)))
    (hL : delegateLoopLocals I w L)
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
  have hweightStele := hweight
  have hvotedStele := hvoted
  have hdelegateWeightStele := hdelegateWeight
  have hdelegateVotedStele :
      delegateVoterVotedByte (delegateTailAfterSenderMap σ I w) I w ≠ ⟨0⟩ := by
    exact hdelegateVoted
  have hboundStele : ¬
      (delegateVoterVoteWord (delegateTailAfterSenderMap σ I w) I w).toNat <
        (delegateTailProposalsLengthWord σ I w).toNat := by
    exact hbound
  have hbody := ballotDelegateBodyReverts_tailVotedOob_general hex acc.storage I w L hL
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
    (g := Sat256.ofUInt256 g) (sel := sel) (w := w) hcanonTail hdelegateWeight
    hreach
  exact (ballotDelegateX_tailVotedOobFrom1211
      (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := Sat256.ofUInt256 g)
      (sel := sel) (w := w) hdelegateVoted hbound hreach1211)
    |>.reEquivExecutionRevert hcode hd hdec hbody

theorem ballotDelegateTailVotedOverflowEquiv_general
    {σ σ₀ A I}
    {g : UInt256} {sel w : UInt256} {L : Store}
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
        (.ok { contract := ballotContract, locals := L }
          (initState σ σ₀ (Sat256.ofUInt256 g) A I)))
    (hL : delegateLoopLocals I w L)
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
  have hweightStele := hweight
  have hvotedStele := hvoted
  have hdelegateWeightStele := hdelegateWeight
  have hdelegateVotedStele :
      delegateVoterVotedByte (delegateTailAfterSenderMap σ I w) I w ≠ ⟨0⟩ := by
    exact hdelegateVoted
  have hboundStele :
      (delegateVoterVoteWord (delegateTailAfterSenderMap σ I w) I w).toNat <
        (delegateTailProposalsLengthWord σ I w).toNat := by
    exact hbound
  have hoverStele : UInt256.size ≤
      (delegateTailProposalCountWord σ I w).toNat +
        (delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I).toNat := by
    exact hover
  have hbody := ballotDelegateBodyReverts_tailVotedOverflow_general hex acc.storage I w L hL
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
    (g := Sat256.ofUInt256 g) (sel := sel) (w := w) hcanonTail hdelegateWeight
    hreach
  exact (ballotDelegateX_tailVotedOverflowFrom1211
      (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := Sat256.ofUInt256 g)
      (sel := sel) (w := w) hdelegateVoted hbound hover hreach1211)
    |>.reEquivExecutionRevert hcode hd hdec hbody

/-! ## Complete delegate loop continuation -/

theorem ballotDelegateChainExitEquiv
    {σ σ₀ A I}
    {g : UInt256} {sel : UInt256} {target : Nat}
    (hcode : I.code = ballotBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : ((⟨#[0x5c, 0x19, 0xa9, 0x5c]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hsz36 : 36 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByte σ I = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hnext0 : delegateVoterDelegateWord σ I (delegateToWord I) ≠ ⟨0⟩)
    (hcycle0 : delegateVoterDelegateWord σ I (delegateToWord I) ≠ delegateSourceWord I)
    (htarget : 1 ≤ target)
    (hexit : delegateChainExitsAt σ I target)
    (hcontinue : ∀ i, 1 ≤ i → i < target → delegateChainContinuesAt σ I i)
    (hreach : ∃ k C, RD ballotBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨245⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor ballotConfig ballotContract
      σ σ₀ g A I := by
  have hnext0Stele : delegateVoterDelegateWord σ I (delegateToWord I) ≠ ⟨0⟩ := by
    exact hnext0
  have hcycle0Stele :
      delegateVoterDelegateWord σ I (delegateToWord I) ≠ delegateSourceWord I := by
    exact hcycle0
  have hexitStele : delegateChainExitsAt σ I target :=
    hexit
  have hcontinueStele :
      ∀ i, 1 ≤ i → i < target → delegateChainContinuesAt σ I i := by
    intro i hi hlt
    exact hcontinue i hi hlt
  obtain ⟨L, hwhile, hL⟩ := ballotDelegateStele_chainExit
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
    (g := Sat256.ofUInt256 g) (target := target) hnext0Stele hcycle0Stele hexitStele
    hcontinueStele
  have hreachTail0 := ballotDelegateChainReachExitFrom245
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
    (g := Sat256.ofUInt256 g) (sel := sel) (target := target)
    hsz36 hsize hbig hcanon hweight hvoted hnotself hnext0 hcycle0 htarget hexit
    hcontinue hreach
  let w := delegateChainWord σ I target

  have hLw : delegateLoopLocals I w L := by
    simpa [w] using hL
  have hcanonTail : w.toNat < EVM.addressModulus := by
    dsimp [w]
    exact delegateChainWord_canonical_of_pos σ I (by omega)
  have hreachTail : ∃ k C, RD ballotBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨1134⟩
      [delegateSenderSlot I, w, ⟨156⟩, sel]
      (delegateCurrentLoopMem I w) (UInt256.ofNat 3) ByteArray.empty σ k C := by
    simpa [w, delegateChainStack, delegateChainExitMem] using hreachTail0
  by_cases hdelegateWeight : delegateVoterWeightWord σ I w = ⟨0⟩
  · exact ballotDelegateTailWeightRevertEquiv_general (hexists := hexists) hcode hsize hwv hsel hsz36 hbig
      hcanon hcanonTail hweight hvoted hnotself hwhile hLw hdelegateWeight hreachTail
  · by_cases hperm : I.perm = true
    swap
    · exact ballotDelegateTailStaticEquiv_general (hexists := hexists) hcode hsize hwv (by simpa using hperm) hsel
        hsz36 hbig hcanon hcanonTail hweight hvoted hnotself hwhile hLw hdelegateWeight hreachTail
    by_cases hdelegateNotVoted :
      delegateVoterVotedByte (delegateTailAfterSenderMap σ I w) I w = ⟨0⟩
    · by_cases hfit :
        (delegateVoterWeightWord (delegateTailAfterSenderMap σ I w) I w).toNat +
            (delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I).toNat <
          UInt256.size
      · exact ballotDelegateTailNotVotedSuccessEquiv_general (hexists := hexists) hcode hsize hwv hperm hsel
          hsz36 hbig hcanon hcanonTail hweight hvoted hnotself hwhile hLw hdelegateWeight
          hdelegateNotVoted hfit hreachTail
      · have hover :
          UInt256.size ≤
            (delegateVoterWeightWord (delegateTailAfterSenderMap σ I w) I w).toNat +
              (delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I).toNat := by
          omega
        exact ballotDelegateTailNotVotedOverflowEquiv_general (hexists := hexists) hcode hsize hwv hperm hsel
          hsz36 hbig hcanon hcanonTail hweight hvoted hnotself hwhile hLw hdelegateWeight
          hdelegateNotVoted hover hreachTail
    · by_cases hbound :
        (delegateVoterVoteWord (delegateTailAfterSenderMap σ I w) I w).toNat <
          (delegateTailProposalsLengthWord σ I w).toNat
      · by_cases hfit :
          (delegateTailProposalCountWord σ I w).toNat +
              (delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I).toNat <
            UInt256.size
        · exact ballotDelegateTailVotedSuccessEquiv_general (hexists := hexists) hcode hsize hwv hperm hsel
            hsz36 hbig hcanon hcanonTail hweight hvoted hnotself hwhile hLw hdelegateWeight
            hdelegateNotVoted hbound hfit hreachTail
        · have hover :
            UInt256.size ≤
              (delegateTailProposalCountWord σ I w).toNat +
                (delegateSenderWeightWord (delegateTailAfterSenderMap σ I w) I).toNat := by
            omega
          exact ballotDelegateTailVotedOverflowEquiv_general (hexists := hexists) hcode hsize hwv hperm hsel
            hsz36 hbig hcanon hcanonTail hweight hvoted hnotself hwhile hLw hdelegateWeight
            hdelegateNotVoted hbound hover hreachTail
      · exact ballotDelegateTailVotedOobEquiv_general (hexists := hexists) hcode hsize hwv hperm hsel
          hsz36 hbig hcanon hcanonTail hweight hvoted hnotself hwhile hLw hdelegateWeight
          hdelegateNotVoted hbound hreachTail

theorem ballotDelegateChainOOGEquiv
    {σ σ₀ A I}
    {g : UInt256} {sel : UInt256}
    (hcode : I.code = ballotBytecode) (hsize : I.calldata.size < UInt256.size)
    (hsz36 : 36 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByte σ I = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hnext0 : delegateVoterDelegateWord σ I (delegateToWord I) ≠ ⟨0⟩)
    (hcycle0 : delegateVoterDelegateWord σ I (delegateToWord I) ≠ delegateSourceWord I)
    (hcontinue :
      ∀ i, 1 ≤ i → i ≤ (Sat256.ofUInt256 g).toNat + 1 →
        delegateChainContinuesAt σ I i)
    (hreach : ∃ k C, RD ballotBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨245⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    runtimeRefinementFor ballotConfig ballotContract
      σ σ₀ g A I := by
  have hoog := ballotDelegateChainOOGFrom245
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := Sat256.ofUInt256 g) (sel := sel)
    hsz36 hsize hbig hcanon hweight hvoted hnotself hnext0 hcycle0 hcontinue hreach
  exact reEquiv_outOfGas (Xi_error_of_X (g := g) (by
    rw [← hcode] at hoog
    simpa [initState, Sat256.ofUInt256] using hoog))

theorem ballotDelegateLoopContinuationEquiv
    {σ σ₀ A I}
    {g : UInt256} {sel : UInt256}
    (hcode : I.code = ballotBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : ((⟨#[0x5c, 0x19, 0xa9, 0x5c]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hsz36 : 36 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (delegateToWord I).toNat < EVM.addressModulus)
    (hweight : delegateSenderWeightWord σ I ≠ ⟨0⟩)
    (hvoted : delegateSenderVotedByte σ I = ⟨0⟩)
    (hnotself : delegateToWord I ≠ delegateSourceWord I)
    (hnext0 : delegateVoterDelegateWord σ I (delegateToWord I) ≠ ⟨0⟩)
    (hcycle0 : delegateVoterDelegateWord σ I (delegateToWord I) ≠ delegateSourceWord I)
    (hreach : ∃ k C, RD ballotBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨245⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor ballotConfig ballotContract
      σ σ₀ g A I := by
  let N := (Sat256.ofUInt256 g).toNat + 1
  by_cases hexit :
      ∃ target,
        1 ≤ target ∧ target ≤ N ∧ delegateChainExitsAt σ I target ∧
          ∀ i, 1 ≤ i → i < target → delegateChainContinuesAt σ I i
  · rcases hexit with ⟨target, htarget, _hle, hexitTarget, hcontinue⟩
    exact ballotDelegateChainExitEquiv (hexists := hexists) hcode hsize hwv hsel hsz36 hbig hcanon
      hweight hvoted hnotself hnext0 hcycle0 htarget hexitTarget hcontinue hreach
  · by_cases hhit :
      ∃ target,
        1 ≤ target ∧ target ≤ N ∧ delegateChainHitsSenderAt σ I target ∧
          delegateVoterDelegateWord σ I (delegateChainWord σ I target) ≠ ⟨0⟩ ∧
          ∀ i, 1 ≤ i → i < target → delegateChainContinuesAt σ I i
    · rcases hhit with ⟨target, htarget, _hle, hhitTarget, hnextTarget, hcontinue⟩
      exact ballotDelegateChainSenderRevertEquiv (hexists := hexists) hcode hsize hwv hsel hsz36 hbig hcanon
        hweight hvoted hnotself hnext0 hcycle0 htarget hhitTarget hnextTarget hcontinue
        hreach
    · have hcontinueAll :
        ∀ i, 1 ≤ i → i ≤ N → delegateChainContinuesAt σ I i := by
        intro i hi hle
        induction i using Nat.strong_induction_on with
        | h i ih =>
          have hprefix : ∀ j, 1 ≤ j → j < i → delegateChainContinuesAt σ I j := by
            intro j hj hji
            exact ih j hji hj (by omega)
          by_cases hzero :
              delegateVoterDelegateWord σ I (delegateChainWord σ I i) = ⟨0⟩
          · exact False.elim (hexit ⟨i, hi, hle, hzero, hprefix⟩)
          · by_cases hsender :
              delegateVoterDelegateWord σ I (delegateChainWord σ I i) = delegateSourceWord I
            · exact False.elim (hhit ⟨i, hi, hle, hsender, hzero, hprefix⟩)
            · exact ⟨hzero, hsender⟩
      exact ballotDelegateChainOOGEquiv hcode hsize hsz36 hbig hcanon hweight hvoted
        hnotself hnext0 hcycle0 (by simpa [N] using hcontinueAll) hreach

theorem ballotDelegateBodyCoreComplete
    {σ σ₀ A I} {g : UInt256}
    {sel : UInt256}
    (hcode : I.code = ballotBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : ((⟨#[0x5c, 0x19, 0xa9, 0x5c]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hreach : ∃ k C, RD ballotBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨245⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor ballotConfig ballotContract
      σ σ₀ g A I := by
  refine ballotDelegateBodyCoreLoopFrontier hcode hsize hwv hsel hreach hexists ?_
  intro hsz36 hbig hcanon hweight hvoted hnotself hnext0 hcycle0
  exact ballotDelegateLoopContinuationEquiv (hexists := hexists) hcode hsize hwv hsel hsz36 hbig hcanon
    hweight hvoted hnotself hnext0 hcycle0 hreach

end Ballot
