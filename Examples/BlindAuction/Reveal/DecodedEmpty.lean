import Examples.BlindAuction.Reveal.PostLoop

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000
set_option maxHeartbeats 10000000
namespace BlindAuction

set_option maxHeartbeats 10000000 in
theorem scratch_blindAuctionReveal_decoded_empty_bids
    {σ σ₀ A I} {g : UInt256}
    {callargs : Store} {values fakes secrets : List Value}
    {valuesLenWord fakesLenWord secretsLenWord : UInt256}
    (hcode : I.code = blindAuctionBytecode)
    (hd : dispatchMsg blindAuctionContract I.calldata = some revealTransition)
    (hdec : decodeCalldata (revealTransition.params.map Param.name)
      (transitionSignature revealTransition).paramTypes I.calldata = some callargs)
    (hwv : I.weiValue = ⟨0⟩)
    (hvaluesGet : callargs.get? "values" = some (.array values))
    (hfakesGet : callargs.get? "fakes" = some (.array fakes))
    (hsecretsGet : callargs.get? "secrets" = some (.array secrets))
    (hvaluesListLen : values.length = valuesLenWord.toNat)
    (hfakesListLen : fakes.length = fakesLenWord.toNat)
    (hsecretsListLen : secrets.length = secretsLenWord.toNat)
    (hafter :
      (revealScratchBiddingEndWord σ I).toNat <
        (revealScratchTimestampWord I).toNat)
    (hbefore :
      (revealScratchTimestampWord I).toNat <
        (revealScratchRevealEndWord σ I).toNat)
    (hvaluesEq : revealScratchBidsLengthWord σ I = valuesLenWord)
    (hfakesEq : revealScratchBidsLengthWord σ I = fakesLenWord)
    (hsecretsEq : revealScratchBidsLengthWord σ I = secretsLenWord)
    (hbidsZero : revealScratchBidsLengthWord σ I = ⟨0⟩)
    (h963 : ∃ k C, RD fork blindAuctionBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨963⟩
      [revealScratchRevealEndWord σ I, revealScratchBiddingEndWord σ I, secretsLenWord,
        ⟨4⟩ + revealSecretsOffsetWord I + ⟨32⟩, fakesLenWord,
        ⟨4⟩ + revealFakesOffsetWord I + ⟨32⟩, valuesLenWord,
        ⟨4⟩ + revealValuesOffsetWord I + ⟨32⟩, ⟨276⟩, blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    runtimeRefinementFor fork blindAuctionConfig blindAuctionContract
      σ σ₀ g A I := by
  obtain ⟨_, _, rd963⟩ := h963
  let evmStele : EVM.State :=
    initState σ σ₀ (Sat256.ofUInt256 g) A I
  have hwvStele : evmStele.executionEnv.weiValue = ⟨0⟩ := by
    simpa [evmStele, initState] using hwv
  have hbiddingAbsent : callargs.get? biddingEndRef.base = none :=
    blindAuctionDecode_reveal_callargs_absent hdec (by decide) (by decide) (by decide)
  have hrevealAbsent : callargs.get? revealEndRef.base = none :=
    blindAuctionDecode_reveal_callargs_absent hdec (by decide) (by decide) (by decide)
  have hafterBody :
      (Stele.EVM.storageLoad evmStele evmStele.executionEnv.codeOwner ⟨1⟩).toNat <
        (UInt256.ofNat evmStele.executionEnv.header.timestamp).toNat := by
    change (revealScratchBiddingEndWord σ I).toNat <
      (revealScratchTimestampWord I).toNat
    exact hafter
  have hbeforeBody :
      (UInt256.ofNat evmStele.executionEnv.header.timestamp).toNat <
        (Stele.EVM.storageLoad evmStele evmStele.executionEnv.codeOwner ⟨2⟩).toNat := by
    change (revealScratchTimestampWord I).toNat <
      (revealScratchRevealEndWord σ I).toNat
    exact hbefore
  have hlenBody :
      Stele.EVM.storageLoad evmStele evmStele.executionEnv.codeOwner
        (bidsBase (.address evmStele.executionEnv.source)) =
          revealScratchBidsLengthWord σ I := by
    rfl
  have hbidsHash := revealScratchBidsMappingBaseKeccak I
  have hvaluesWordZero : valuesLenWord = ⟨0⟩ := by
    rw [← hvaluesEq, hbidsZero]
  have hfakesWordZero : fakesLenWord = ⟨0⟩ := by
    rw [← hfakesEq, hbidsZero]
  have hsecretsWordZero : secretsLenWord = ⟨0⟩ := by
    rw [← hsecretsEq, hbidsZero]
  have hvaluesLenZero : values.length = 0 := by
    rw [hvaluesListLen, hvaluesWordZero]
    rfl
  have hfakesLenZero : fakes.length = 0 := by
    rw [hfakesListLen, hfakesWordZero]
    rfl
  have hsecretsLenZero : secrets.length = 0 := by
    rw [hsecretsListLen, hsecretsWordZero]
    rfl
  have hvaluesNil : values = [] :=
    List.eq_nil_of_length_eq_zero hvaluesLenZero
  have hfakesNil : fakes = [] :=
    List.eq_nil_of_length_eq_zero hfakesLenZero
  have hsecretsNil : secrets = [] :=
    List.eq_nil_of_length_eq_zero hsecretsLenZero
  have hvaluesGetEmpty :
      callargs.get? "values" = some (.array []) := by
    simpa [hvaluesNil] using hvaluesGet
  have hfakesGetEmpty :
      callargs.get? "fakes" = some (.array []) := by
    simpa [hfakesNil] using hfakesGet
  have hsecretsGetEmpty :
      callargs.get? "secrets" = some (.array []) := by
    simpa [hsecretsNil] using hsecretsGet
  have hcallargsEmpty : callargs = revealEmptyStore :=
    blindAuctionDecode_reveal_callargs_empty_eq hdec hvaluesGetEmpty
      hfakesGetEmpty hsecretsGetEmpty
  have hlenZeroBody :
      Stele.EVM.storageLoad evmStele evmStele.executionEnv.codeOwner
        (bidsBase (.address evmStele.executionEnv.source)) = ⟨0⟩ := by
    rw [hlenBody, hbidsZero]
  by_cases hdepthEq : I.depth = 1024
  · obtain ⟨_, _, rd1350⟩ :=
      blindAuctionRevealX_from963_empty_callDepth
        (σ := σ)
        (σ₀ := σ₀) (A := A) (I := I)
        (g := Sat256.ofUInt256 g)
          hdepthEq
          (by
            simpa [hvaluesWordZero, hfakesWordZero, hsecretsWordZero]
              using rd963)
          hbidsZero hbidsHash
    let evmSFail : EVM.State :=
      { evmStele with
        substate := (Ethereum.EVM.callSubstate fork evmStele.accountMap
          (EVM.address evmStele.executionEnv.source) evmStele.substate) }
    have hcallS :
        callViaEVM fork evmStele (EVM.address evmStele.executionEnv.source)
          0 ByteArray.empty (false, evmSFail, ByteArray.empty) := by
      apply callViaEVM.callNotMade
      · rfl
      · rfl
      · rintro ⟨_, hdepthNe⟩
        exact hdepthNe (by
          simpa [evmStele, initState] using hdepthEq)
    have hbody :
        ExecTransitionBody fork blindAuctionConfig blindAuctionContract evmStele
          callargs revealTransition.body .reverted := by
      have hbodyEmpty :
          ExecTransitionBody fork blindAuctionConfig blindAuctionContract evmStele
            revealEmptyStore revealTransition.body .reverted :=
        blindAuctionRevealBodyReverts_empty_callFailure evmStele evmSFail
          ByteArray.empty hwvStele hafterBody hbeforeBody hlenZeroBody
          hcallS
      simpa [hcallargsEmpty] using hbodyEmpty
    have hrev : RDrev fork blindAuctionBytecode (Sat256.ofUInt256 g)
        (initState σ σ₀
          (Sat256.ofUInt256 g) A I) :=
      blindAuctionRevealX_postCallEmpty_failure_revert
        (by simpa using rd1350)
    exact hrev.reEquivExecutionRevert hcode hd hdec hbody
  · have hdepthLt : I.depth.val < 1024 := by
      have hle : I.depth.val ≤ 1024 := Nat.le_of_lt_succ I.depth.isLt
      have hneVal : I.depth.val ≠ 1024 := by
        intro hv
        exact hdepthEq (Fin.ext hv)
      omega
    obtain ⟨σ', z, out, A_in, A', callGas, _, _, hTheta, hlogsIn,
        houtSize, rd1350⟩ :=
      blindAuctionRevealX_from963_empty_callMade
        (σ := σ)
        (σ₀ := σ₀) (A := A) (I := I)
          (g := Sat256.ofUInt256 g)
          hdepthLt
          (by
            simpa [hvaluesWordZero, hfakesWordZero, hsecretsWordZero]
              using rd963)
          hbidsZero hbidsHash
    rcases hTheta with ⟨g'', hThetaEq⟩
    let evmECall : EVM.State :=
      { initState σ σ₀
          (Sat256.ofUInt256 g) A I with
        accountMap := σ',
        substate := A' }
    have hAddressId (a : AccountAddress) : EVM.address a = a := by
      apply Fin.ext
      simp [EVM.address, EVM.uintN]
      exact Nat.mod_eq_of_lt a.isLt
    have hcallE :
        callViaEVM fork
          (initState σ σ₀
            (Sat256.ofUInt256 g) A I)
          (EVM.address I.source) 0 ByteArray.empty
          (z, evmECall, out) := by
      refine callViaEVM.callMade
        (valueWord := (⟨0⟩ : UInt256))
        (σ' := σ') (g' := g'') (A' := A')
        wordOfInt_zero.symm ?_ ?_ ?_ ?_
      · refine ⟨callGas, A_in, ?_, hlogsIn⟩
        simpa [evmECall, initState, revealScratchSenderWord,
          hAddressId, accountAddress_roundtrip] using hThetaEq
      · rfl
      · show (⟨0⟩ : UInt256) ≤ _
        exact Fin.zero_le _
      · intro hd'
        apply hdepthEq
        simpa [initState] using hd'
    let evmSCall : EVM.State := evmECall
    have hcallS :
        callViaEVM fork evmStele (EVM.address evmStele.executionEnv.source)
          0 ByteArray.empty (z, evmSCall, out) := by
      simpa [evmStele, evmSCall] using hcallE
    cases z
    · have hbody :
          ExecTransitionBody fork blindAuctionConfig blindAuctionContract
            evmStele callargs revealTransition.body .reverted := by
        have hbodyEmpty :
            ExecTransitionBody fork blindAuctionConfig blindAuctionContract
              evmStele revealEmptyStore revealTransition.body .reverted :=
          blindAuctionRevealBodyReverts_empty_callFailure evmStele evmSCall
            out hwvStele hafterBody hbeforeBody hlenZeroBody hcallS
        simpa [hcallargsEmpty] using hbodyEmpty
      by_cases hout0 : out.size = 0
      · have houtEmpty : out = ByteArray.empty := by
          apply ByteArray.ext
          change out.data = #[]
          exact Array.eq_empty_of_size_eq_zero (by
            change out.size = 0
            exact hout0)
        have hrev : RDrev fork blindAuctionBytecode (Sat256.ofUInt256 g)
            (initState σ σ₀
              (Sat256.ofUInt256 g) A I) :=
          blindAuctionRevealX_postCallEmpty_failure_revert
            (by simpa [houtEmpty] using rd1350)
        exact hrev.reEquivExecutionRevert hcode hd hdec hbody
      · obtain ⟨_, _, _, _, rd1405⟩ :=
          blindAuctionRevealX_postCallNonempty_toRequire
            (by simpa using rd1350) hout0
            houtSize
        have hrev : RDrev fork blindAuctionBytecode (Sat256.ofUInt256 g)
            (initState σ σ₀
              (Sat256.ofUInt256 g) A I) :=
          blindAuctionRevealX_postCallRequire_failure_revert
            (by simpa using rd1405)
        exact hrev.reEquivExecutionRevert hcode hd hdec hbody
    · have hbody :
          ExecTransitionBody fork blindAuctionConfig blindAuctionContract
            evmStele callargs revealTransition.body
          (.returned
            { contract := blindAuctionContract,
              locals := revealCallStore ⟨0⟩ ⟨0⟩ true out }
            evmSCall none) := by
        have hbodyEmpty :
            ExecTransitionBody fork blindAuctionConfig blindAuctionContract
              evmStele revealEmptyStore revealTransition.body
              (.returned
                { contract := blindAuctionContract,
                  locals := revealCallStore ⟨0⟩ ⟨0⟩ true out }
                evmSCall none) :=
          blindAuctionRevealBodyReturns_empty_callSuccess evmStele
            evmSCall out hwvStele hafterBody hbeforeBody hlenZeroBody
            hcallS
        simpa [hcallargsEmpty] using hbodyEmpty
      by_cases hout0 : out.size = 0
      · have houtEmpty : out = ByteArray.empty := by
          apply ByteArray.ext
          change out.data = #[]
          exact Array.eq_empty_of_size_eq_zero (by
            change out.size = 0
            exact hout0)
        have hret : RDret fork blindAuctionBytecode (Sat256.ofUInt256 g)
            (initState σ σ₀
              (Sat256.ofUInt256 g) A I)
            σ' ByteArray.empty A'.logSeries :=
          blindAuctionRevealX_postCallEmpty_success_stop
            (by simpa [houtEmpty] using rd1350)
        exact hret.reEquivExecutionGen hcode hd hdec
          hbody
          (by rfl)
          (returnEquiv.fallthrough rfl rfl (by native_decide))
      · obtain ⟨_, _, _, _, rd1405⟩ :=
          blindAuctionRevealX_postCallNonempty_toRequire
            (by simpa using rd1350) hout0
            houtSize
        have hret : RDret fork blindAuctionBytecode (Sat256.ofUInt256 g)
            (initState σ σ₀
              (Sat256.ofUInt256 g) A I)
            σ' ByteArray.empty A'.logSeries :=
          blindAuctionRevealX_postCallRequire_success_stop
            (by simpa using rd1405)
        exact hret.reEquivExecutionGen hcode hd hdec
          hbody
          (by rfl)
          (returnEquiv.fallthrough rfl rfl (by native_decide))

end BlindAuction
