import Examples.BlindAuction.Reveal.PostLoopBranches
import Lean.Elab.Tactic.AsAuxLemma

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000
set_option maxHeartbeats 10000000
namespace BlindAuction

set_option maxHeartbeats 10000000 in
theorem scratch_blindAuctionReveal_postLoop_fromDone
    {σ σ₀ A I} {g : UInt256}
    {callargs : Store} {values fakes secrets : List Value}
    {loopLen secretsLenWord fakesLenWord valuesLenWord : UInt256}
    {aDone : RevealLoopCursor} {LDone : Store} {evmDone : EVM.State}
    {kDone CDone : ℕ}
    (hcode : I.code = blindAuctionBytecode)
    (hd : dispatchMsg blindAuctionContract I.calldata = some revealTransition)
    (hdec : decodeCalldata (revealTransition.params.map Param.name)
      (transitionSignature revealTransition).paramTypes I.calldata = some callargs)
    (hstore :
      callargs =
        (((∅ : Store).insert "values" (.array values)).insert "fakes" (.array fakes)).insert
          "secrets" (.array secrets))
    (evmStele : EVM.State)
    (hevmStele : evmStele = initState σ σ₀ (Sat256.ofUInt256 g) A I)
    (hwvStele : evmStele.executionEnv.weiValue = ⟨0⟩)
    (hafterBody :
      (Stele.EVM.storageLoad evmStele evmStele.executionEnv.codeOwner ⟨1⟩).toNat <
        (UInt256.ofNat evmStele.executionEnv.header.timestamp).toNat)
    (hbeforeBody :
      (UInt256.ofNat evmStele.executionEnv.header.timestamp).toNat <
        (Stele.EVM.storageLoad evmStele evmStele.executionEnv.codeOwner ⟨2⟩).toNat)
    (hbiddingAbsent : callargs.get? biddingEndRef.base = none)
    (hrevealAbsent : callargs.get? revealEndRef.base = none)
    (hvaluesGet : callargs.get? "values" = some (.array values))
    (hfakesGet : callargs.get? "fakes" = some (.array fakes))
    (hsecretsGet : callargs.get? "secrets" = some (.array secrets))
    (hlenBody :
      Stele.EVM.storageLoad evmStele evmStele.executionEnv.codeOwner
        (bidsBase (.address evmStele.executionEnv.source)) = revealScratchBidsLengthWord σ I)
    (hloopLen : loopLen = revealScratchBidsLengthWord σ I)
    (hvaluesEq : loopLen = valuesLenWord)
    (hfakesEq : loopLen = fakesLenWord)
    (hsecretsEq : loopLen = secretsLenWord)
    (hvaluesListLen : values.length = valuesLenWord.toNat)
    (hfakesListLen : fakes.length = fakesLenWord.toNat)
    (hsecretsListLen : secrets.length = secretsLenWord.toNat)
    (hloop :
      ExecForLoop fork blindAuctionConfig
        { contract := blindAuctionContract,
          locals := scratch_revealLoopStore callargs loopLen ⟨0⟩ ⟨0⟩ } evmStele
        (.binary .lt (.var "i") (.var "length")) scratch_revealLoopPostStmts
        scratch_revealLoopBodyStmts
        (.ok { contract := blindAuctionContract, locals := LDone } evmDone))
    (hInvDone : RevealLoopInv loopLen values fakes secrets I σ₀ A 0 aDone LDone evmDone)
    (rd1331 :
      RD fork blindAuctionBytecode I (Sat256.ofUInt256 g)
        (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨1331⟩
        (scratch_revealEvmLoopStack aDone.idx aDone.refund loopLen
          (revealScratchRevealEndWord σ I)
          (revealScratchBiddingEndWord σ I)
          secretsLenWord (⟨4⟩ + revealSecretsOffsetWord I + ⟨32⟩)
          fakesLenWord (⟨4⟩ + revealFakesOffsetWord I + ⟨32⟩)
          valuesLenWord (⟨4⟩ + revealValuesOffsetWord I + ⟨32⟩)
          (blindAuctionSelWord I))
        aDone.mem aDone.aw ByteArray.empty aDone.acc kDone CDone) :
    runtimeRefinementFor fork blindAuctionConfig blindAuctionContract
      σ σ₀ g A I := by
  rcases hInvDone with
    ⟨_hiDone, _hlenDone, hrefundDone, _hbidsDone, _hvaluesDone,
      _hfakesDone, _hsecretsDone, _hvariantDone, _hidxLeDone,
      henvDone, hσ0Done, hsubDone, haccountsDone⟩
  have hlenBodyLoop :
      Stele.EVM.storageLoad evmStele evmStele.executionEnv.codeOwner
        (bidsBase (.address evmStele.executionEnv.source)) = loopLen := by
    rw [hlenBody, ← hloopLen]
  have hvaluesLenLoop : values.length = loopLen.toNat := by
    rw [hvaluesListLen, ← hvaluesEq]
  have hfakesLenLoop : fakes.length = loopLen.toNat := by
    rw [hfakesListLen, ← hfakesEq]
  have hsecretsLenLoop : secrets.length = loopLen.toNat := by
    rw [hsecretsListLen, ← hsecretsEq]
  obtain ⟨gasArg, k1349, C1349, rd1349⟩ :=
    scratch_blindAuctionRevealX_loopExit_toCall
      (I := I) (g := Sat256.ofUInt256 g)
      (s0 := initState σ σ₀ (Sat256.ofUInt256 g) A I)
      (acc := aDone.acc) (mem := aDone.mem) (aw := aDone.aw)
      (rdata := ByteArray.empty) (k := kDone) (C := CDone)
      (i := aDone.idx) (refund := aDone.refund) (len := loopLen)
      (revealEnd := revealScratchRevealEndWord σ I)
      (biddingEnd := revealScratchBiddingEndWord σ I)
      (secretsLen := secretsLenWord)
      (secretsEnd := ⟨4⟩ + revealSecretsOffsetWord I + ⟨32⟩)
      (fakesLen := fakesLenWord)
      (fakesEnd := ⟨4⟩ + revealFakesOffsetWord I + ⟨32⟩)
      (valuesLen := valuesLenWord)
      (valuesEnd := ⟨4⟩ + revealValuesOffsetWord I + ⟨32⟩)
      (sel := blindAuctionSelWord I) (freePtr := aDone.fp)
      (by simpa using! rd1331)
      aDone.hfpLoad
      (activeWords_mload64_of_ge3 aDone.haw)
  have hawCall : UInt256.ofNat
      (MachineState.M
        (MachineState.M aDone.aw.toNat aDone.fp.toNat
          (⟨0⟩ : UInt256).toNat)
        aDone.fp.toNat (⟨0⟩ : UInt256).toNat) = aDone.aw :=
    activeWords_call_empty aDone.aw aDone.fp
  by_cases hpv : I.perm = true ∨ aDone.refund = ⟨0⟩
  swap
  · have hpf : I.perm = false := by simpa using (not_or.mp hpv).1
    have hval : aDone.refund ≠ ⟨0⟩ := (not_or.mp hpv).2
    have hst : RDstatic fork blindAuctionBytecode (Sat256.ofUInt256 g)
        (initState σ σ₀ (Sat256.ofUInt256 g) A I) :=
      RD.callValueStatic rd1349 hpf hval (by decide) (by simp)
    exact hst.reEquivStaticHalt hcode hd hdec (by
      rw [← hevmStele]
      exact scratch_blindAuctionRevealBodyStatic_callValue_fromLoopOfLocals
        evmStele evmDone callargs LDone values fakes secrets loopLen aDone.refund
        hwvStele hafterBody hbeforeBody hbiddingAbsent hrevealAbsent
        (by rw [hstore]; simp) hvaluesGet hfakesGet hsecretsGet
        hlenBodyLoop hvaluesLenLoop hfakesLenLoop hsecretsLenLoop
        hrefundDone hloop hval (by rw [henvDone]; exact hpf))
  by_cases hdepthEq : I.depth = 1024
  · exact scratch_blindAuctionReveal_postLoop_callDepth_fromCall

      (σ := σ)  (σ₀ := σ₀) (A := A)
      (I := I) (g := g)
      (callargs := callargs) (values := values) (fakes := fakes) (secrets := secrets)
      (loopLen := loopLen) (secretsLenWord := secretsLenWord)
      (fakesLenWord := fakesLenWord) (valuesLenWord := valuesLenWord)
      (aDone := aDone) (LDone := LDone) (evmStele := evmStele) (evmDone := evmDone)
      (gasArg := gasArg) (k1349 := k1349) (C1349 := C1349)
      hcode hd hdec hstore hpv hevmStele hwvStele hafterBody hbeforeBody
      hbiddingAbsent hrevealAbsent hvaluesGet hfakesGet hsecretsGet hlenBodyLoop
      hvaluesLenLoop hfakesLenLoop hsecretsLenLoop hrefundDone henvDone hloop rd1349
      hawCall hdepthEq
  · have hdepthLt : I.depth.val < 1024 := by
      have hle : I.depth.val ≤ 1024 := Nat.le_of_lt_succ I.depth.isLt
      have hneVal : I.depth.val ≠ 1024 := by
        intro hv
        exact hdepthEq (Fin.ext hv)
      omega
    by_cases hbalance :
        aDone.refund ≤
          (aDone.acc.get? I.codeOwner |>.elim ⟨0⟩ (·.balance))
    · exact scratch_blindAuctionReveal_postLoop_callMade_fromCall

        (σ := σ)  (σ₀ := σ₀) (A := A)
        (I := I) (g := g)
        (callargs := callargs) (values := values) (fakes := fakes) (secrets := secrets)
        (loopLen := loopLen) (secretsLenWord := secretsLenWord)
        (fakesLenWord := fakesLenWord) (valuesLenWord := valuesLenWord)
        (aDone := aDone) (LDone := LDone) (evmStele := evmStele) (evmDone := evmDone)
        (gasArg := gasArg) (k1349 := k1349) (C1349 := C1349)
        hcode hd hdec hstore hpv hevmStele hwvStele hafterBody hbeforeBody
        hbiddingAbsent hrevealAbsent hvaluesGet hfakesGet hsecretsGet hlenBodyLoop
        hvaluesLenLoop hfakesLenLoop hsecretsLenLoop hrefundDone henvDone hloop rd1349
        hawCall hσ0Done hsubDone haccountsDone hdepthLt
        hdepthEq hbalance
    · exact scratch_blindAuctionReveal_postLoop_callInsufficient_fromCall

        (σ := σ)  (σ₀ := σ₀) (A := A)
        (I := I) (g := g)
        (callargs := callargs) (values := values) (fakes := fakes) (secrets := secrets)
        (loopLen := loopLen) (secretsLenWord := secretsLenWord)
        (fakesLenWord := fakesLenWord) (valuesLenWord := valuesLenWord)
        (aDone := aDone) (LDone := LDone) (evmStele := evmStele) (evmDone := evmDone)
        (gasArg := gasArg) (k1349 := k1349) (C1349 := C1349)
        hcode hd hdec hstore hpv hevmStele hwvStele hafterBody hbeforeBody
        hbiddingAbsent hrevealAbsent hvaluesGet hfakesGet hsecretsGet hlenBodyLoop
        hvaluesLenLoop hfakesLenLoop hsecretsLenLoop hrefundDone henvDone hloop rd1349
        hawCall hσ0Done hsubDone haccountsDone hdepthLt
        hbalance

end BlindAuction
