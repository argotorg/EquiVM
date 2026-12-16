import Examples.UniswapV2Pair.MintBodyPrelude
import Examples.UniswapV2Pair.BalanceCallSource
import Examples.UniswapV2Pair.MintFeeFactoryCompleteCases
import Examples.UniswapV2Pair.MintSimpleFactoryCompleteCases

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
set_option maxRecDepth 2000000
namespace UniswapV2Pair
set_option maxHeartbeats 3000000 in
theorem uniswapMintBody
    {σ σ₀ A I} {g : UInt256}
    (hcode : I.code = uniswapV2PairBytecode) (hsize : I.calldata.size < UInt256.size)
    (hperm : I.perm = true) (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I ⟨#[0x6a, 0x62, 0x78, 0x42]⟩)
    (hdispatch : dispatchMsg contract I.calldata = some mintTransition) :
    runtimeRefinementFor fork config contract σ σ₀ g A I := by
  by_cases hsz36 : 36 ≤ I.calldata.size
  · by_cases hlocked :
      ((σ.get? I.codeOwner |>.option (⟨0⟩ : UInt256)
        (fun acc => acc.storage.getD ⟨12⟩ ⟨0⟩)) : UInt256) ≠ (UInt256.ofNat 1)
    · exact uniswapMintBodyRevert_locked hcode hsize hwv hsel hsz36 hlocked hdispatch
    · have hunlocked :
        (σ.get? I.codeOwner |>.option (⟨0⟩ : UInt256)
          (fun acc => acc.storage.getD ⟨12⟩ ⟨0⟩)) =
          (⟨1⟩ : UInt256) := by
        exact not_not.mp hlocked
      have hsz4 : 4 ≤ I.calldata.size :=
        calldata_size_ge_of_selIs I ⟨#[0x6a, 0x62, 0x78, 0x42]⟩ rfl hsel
      have hreach : ∃ k C, RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
          (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨1041⟩
          [uniswapSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
          σ k C :=
        uniswapReachMintBody (g := Sat256.ofUInt256 g) hcode hwv hsz4 hsize hsel
      have hdecoded := uniswapMintX_decoded_masked (g := Sat256.ofUInt256 g)
        hsz36 hsize hreach
      have hlockEntered := uniswapMintX_lockEntered (g := Sat256.ofUInt256 g)
        hperm hunlocked hdecoded
      let evmS := initState σ σ₀ (Sat256.ofUInt256 g) A I
      have hunlockedStele :
          Stele.EVM.storageLoad evmS evmS.executionEnv.codeOwner ⟨12⟩ = ⟨1⟩ := by
        simpa [evmS, initState, Stele.EVM.storageLoad, Ethereum.State.lookupAccount,
          Ethereum.Account.lookupStorage] using hunlocked
      by_cases htoken0NoCode :
        extCodeSizeWord (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩)
          (UInt256.land solcAddrMask
            (solcSlotWordAt ⟨6⟩ (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I)) =
          ⟨0⟩
      · have hguard0 :=
          mintToken0GuardFalse_initState_of_noCode
            (σ₀ := σ₀) (A := A) (I := I)
            (g := Sat256.ofUInt256 g) htoken0NoCode
        have hbody :
            ExecTransitionBody fork config contract evmS (mintStore I) mintTransition.body
              .reverted := by
          exact uniswapMintBodyReverts_firstNoCode (hperm := by assumption) evmS I
            (by simp only [evmS, initState]; exact hwv)
            hunlockedStele hguard0
        exact (uniswapMintRuntimeFirstBalanceOfMissingCodeReverts
            (g := g) hlockEntered htoken0NoCode).reEquivExecutionRevert
          hcode hdispatch (uniswapDecode_mint_ok hsz36) hbody
      · by_cases hdepth : I.depth.val < 1024
        · obtain ⟨σ', z, o, A_in, A0', callGas, hΘ, hlogs0, hrev, hrevShort, hcont, hoSize⟩ :=
            uniswapMintRuntimeFirstBalanceOfResultBranches
              (g := g) hdepth hlockEntered htoken0NoCode
          obtain ⟨evm0S, hcallAll, hMap0, henv0, hσ0, hlogs0S⟩ :=
            uniswapFirstBalanceTypedCall_source
              (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g)
              (σ' := σ') (z := z) (o := o)
              (A_in := A_in) (callGas := callGas) hdepth hΘ hlogs0
          have hPostAccounts0 : σ' = evm0S.accountMap := hMap0.symm
          have hguard0 :=
            mintToken0GuardTrue_initState_of_code
              (σ₀ := σ₀) (A := A) (I := I)
                    (g := Sat256.ofUInt256 g) htoken0NoCode
          by_cases hz : z = false
          · exact (hrev hz).reEquivExecutionRevert hcode hdispatch
              (uniswapDecode_mint_ok hsz36) (by
                have hcall0 : typedCallViaEVM fork config (uniswapLockEnteredState evmS)
                    (EVM.address (uniswapAddressAtSlot (uniswapLockEnteredState evmS) ⟨6⟩))
                    "balanceOf" 0
                    [.address (uniswapLockEnteredState evmS).executionEnv.codeOwner]
                    (false, evm0S, o) false := by
                  simpa [evmS, hz, initState, uniswapLockEnteredState,
                    uniswapUnlockedState, storageStore_executionEnv] using hcallAll
                exact uniswapMintBodyReverts_firstCallFailure (hperm := by assumption) evmS evm0S I
                  (by simp only [evmS, initState]; exact hwv)
                  hunlockedStele hguard0 hcall0)
          · by_cases hshort : o.size < 32
            · have hzTrue : z = true := Bool.eq_true_of_not_eq_false hz
              have hcall0 : typedCallViaEVM fork config (uniswapLockEnteredState evmS)
                  (EVM.address (uniswapAddressAtSlot (uniswapLockEnteredState evmS) ⟨6⟩))
                  "balanceOf" 0
                  [.address (uniswapLockEnteredState evmS).executionEnv.codeOwner]
                  (true, evm0S, o) false := by
                simpa [evmS, hzTrue, initState, uniswapLockEnteredState,
                  uniswapUnlockedState, storageStore_executionEnv] using hcallAll
              have hdec0 : config.externalABI.decode? "balanceOf" o = none := by
                change uniswapExternalABI.decode? "balanceOf" o = none
                simpa [uniswapExternalABI, uint256, uint256Int, abiUInt256] using
                  (decodeReturnValueWithMode_legacy_uint256_none_short (returndata := o)
                    hshort)
              have hbody :
                  ExecTransitionBody fork config contract evmS (mintStore I) mintTransition.body
                    .reverted := by
                exact uniswapMintBodyReverts_firstCallDecode (hperm := by assumption) evmS evm0S I
                  (by simp only [evmS, initState]; exact hwv)
                  hunlockedStele hguard0 hcall0 hdec0
              exact (hrevShort hzTrue hshort).reEquivExecutionRevert hcode hdispatch
                (uniswapDecode_mint_ok hsz36) hbody
            · have hzTrue : z = true := Bool.eq_true_of_not_eq_false hz
              have ho32 : 32 ≤ o.size := not_lt.mp hshort
              let balance0 := UInt256.ofNat (fromByteArrayBigEndian (o.extract 0 32))
              have henv0I : evm0S.executionEnv = I := by
                simpa [evmS, uniswapLockEnteredState, uniswapUnlockedState, initState,
                  storageStore_executionEnv] using henv0
              have hcall0 : typedCallViaEVM fork config (uniswapLockEnteredState evmS)
                  (EVM.address (uniswapAddressAtSlot (uniswapLockEnteredState evmS) ⟨6⟩))
                  "balanceOf" 0
                  [.address (uniswapLockEnteredState evmS).executionEnv.codeOwner]
                  (true, evm0S, o) false := by
                simpa [evmS, hzTrue, initState, uniswapLockEnteredState,
                  uniswapUnlockedState, storageStore_executionEnv] using hcallAll
              have hdec0 :
                  config.externalABI.decode? "balanceOf" o =
                    some [uniswapUint256Value balance0] := by
                simpa [balance0] using
                  uniswapBalanceOfDecode_ok (returndata := o) ho32
              obtain ⟨_, _, rd3505⟩ := hcont hzTrue ho32
              rw [← hlogs0S] at rd3505
              obtain ⟨_, _, rd3573⟩ :=
                uniswapMintRuntimeSecondBalanceOfExtcodesizeFromFirst rd3505 ho32 hoSize
              by_cases htoken1NoCode :
                extCodeSizeWord σ'
                  (UInt256.land solcAddrMask (solcSlotWordAt ⟨7⟩ σ' I)) = ⟨0⟩
              · have hbody :
                    ExecTransitionBody fork config contract evmS (mintStore I) mintTransition.body
                      .reverted := by
                  have hguard1 :=
                    mintToken1GuardFalse_of_noCode
                      (reserveEvm := uniswapLockEnteredState evmS)
                      (balance0 := uniswapUint256Value balance0)
                      hPostAccounts0 henv0I htoken1NoCode
                  exact uniswapMintBodyReverts_secondNoCode (hperm := by assumption) evmS evm0S I
                    (by simp only [evmS, initState]; exact hwv)
                    hunlockedStele hguard0 hcall0 hdec0 hguard1
                exact (uniswapMintRuntimeSecondBalanceOfMissingCodeFromExtcodesize
                  rd3573 htoken1NoCode).reEquivExecutionRevert hcode hdispatch
                    (uniswapDecode_mint_ok hsz36) hbody
              · have hguard1 :=
                  mintToken1GuardTrue_of_code
                    (reserveEvm := uniswapLockEnteredState evmS)
                    (balance0 := uniswapUint256Value balance0)
                    hPostAccounts0 henv0I htoken1NoCode
                obtain ⟨σ'', z1, o1, A_in1, A1', callGas1, hΘ1, hlogs1, hrev1, hrevShort1,
                    hcont1, ho1Size⟩ :=
                  uniswapMintRuntimeSecondBalanceOfResultBranchesFromExtcodesize
                    rd3573 hdepth ho32 hoSize htoken1NoCode
                obtain ⟨evm1S, hcall1All, hMap1, henv1, hσ01, hlogs1S⟩ :=
                  uniswapSyncSecondBalanceTypedCall_source
                    (σ1 := σ') (σ₀ := σ₀)
                    (I := I) (evm0S := evm0S) (σ2 := σ'')
                    (z2 := z1) (out2 := o1) (A_in2 := A_in1)
                    (callGas2 := callGas1) (o := o)
                    hPostAccounts0 hσ0 henv0I hdepth
                    ho32 hoSize hΘ1 hlogs1
                have hPostAccounts1 : σ'' = evm1S.accountMap := hMap1.symm
                have hσ01I : evm1S.σ₀ = σ₀ := hσ01.trans hσ0
                by_cases hz1 : z1 = false
                · have hcall1 : typedCallViaEVM fork config evm0S
                      (EVM.address (uniswapAddressAtSlot evm0S ⟨7⟩)) "balanceOf" 0
                      [.address evm0S.executionEnv.codeOwner] (false, evm1S, o1) false := by
                    simpa [hz1] using hcall1All
                  have hbody :
                      ExecTransitionBody fork config contract evmS (mintStore I) mintTransition.body
                        .reverted := by
                    exact uniswapMintBodyReverts_secondCallFailure (hperm := by assumption) evmS evm0S evm1S I
                      (by simp only [evmS, initState]; exact hwv)
                      hunlockedStele hguard0 hcall0 hdec0 hguard1 hcall1
                  exact (hrev1 hz1).reEquivExecutionRevert hcode hdispatch
                    (uniswapDecode_mint_ok hsz36) hbody
                · by_cases hshort1 : o1.size < 32
                  · have hz1True : z1 = true := Bool.eq_true_of_not_eq_false hz1
                    have hcall1 : typedCallViaEVM fork config evm0S
                        (EVM.address (uniswapAddressAtSlot evm0S ⟨7⟩)) "balanceOf" 0
                        [.address evm0S.executionEnv.codeOwner] (true, evm1S, o1) false := by
                      simpa [hz1True] using hcall1All
                    have hdec1 : config.externalABI.decode? "balanceOf" o1 = none := by
                      change uniswapExternalABI.decode? "balanceOf" o1 = none
                      simpa [uniswapExternalABI, uint256, uint256Int, abiUInt256] using
                        (decodeReturnValueWithMode_legacy_uint256_none_short (returndata := o1)
                          hshort1)
                    have hbody :
                        ExecTransitionBody fork config contract evmS (mintStore I) mintTransition.body
                          .reverted := by
                      exact uniswapMintBodyReverts_secondCallDecode (hperm := by assumption) evmS evm0S evm1S I
                        (by simp only [evmS, initState]; exact hwv)
                        hunlockedStele hguard0 hcall0 hdec0 hguard1 hcall1 hdec1
                    exact (hrevShort1 hz1True hshort1).reEquivExecutionRevert hcode hdispatch
                      (uniswapDecode_mint_ok hsz36) hbody
                  · have hz1True : z1 = true := Bool.eq_true_of_not_eq_false hz1
                    have ho132 : 32 ≤ o1.size := not_lt.mp hshort1
                    let balance1 := UInt256.ofNat (fromByteArrayBigEndian (o1.extract 0 32))
                    have hcall1 : typedCallViaEVM fork config evm0S
                        (EVM.address (uniswapAddressAtSlot evm0S ⟨7⟩)) "balanceOf" 0
                        [.address evm0S.executionEnv.codeOwner] (true, evm1S, o1) false := by
                      simpa [hz1True] using hcall1All
                    have hdec1 :
                        config.externalABI.decode? "balanceOf" o1 =
                          some [uniswapUint256Value balance1] := by
                      simpa [balance1] using
                        uniswapBalanceOfDecode_ok (returndata := o1) ho132
                    obtain ⟨_, _, rd3630⟩ := hcont1 hz1True ho132
                    rw [← hlogs1S] at rd3630
                    have hreserve0Eq :
                        uniswapReserve0Word (uniswapLockEnteredState evmS) =
                          reserve0Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I := by
                      simpa [evmS] using
                        (mintReserve0Word_initState_eq_evm
                          (σ₀ := σ₀) (A := A)
                          (I := I) (g := Sat256.ofUInt256 g))
                    have hreserve1Eq :
                        uniswapReserve1Word (uniswapLockEnteredState evmS) =
                          reserve1Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I := by
                      simpa [evmS] using
                        (mintReserve1Word_initState_eq_evm
                          (σ₀ := σ₀) (A := A)
                          (I := I) (g := Sat256.ofUInt256 g))
                    by_cases hlt0 :
                      balance0.toNat <
                        (reserve0Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I).toNat
                    · have hlt0Source :
                          balance0.toNat <
                            (uniswapReserve0Word (uniswapLockEnteredState evmS)).toNat := by
                        simpa [hreserve0Eq] using hlt0
                      have hbody :
                          ExecTransitionBody fork config contract evmS (mintStore I) mintTransition.body
                            .reverted := by
                        exact uniswapMintBodyReverts_amount0Underflow (hperm := by assumption) evmS evm0S evm1S I
                          (by simp only [evmS, initState]; exact hwv)
                          hunlockedStele hguard0 hguard1 hcall0 hdec0 hcall1 hdec1 hlt0Source
                      exact (uniswapMintRuntimeAmount0SubUnderflowFromBalances
                        rd3630 hlt0 ho32 hoSize ho132 ho1Size).reEquivExecutionRevert
                          hcode hdispatch (uniswapDecode_mint_ok hsz36) hbody
                    · have hle0 :
                          (reserve0Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I).toNat ≤
                            balance0.toNat := by
                        omega
                      have hle0Source :
                          (uniswapReserve0Word (uniswapLockEnteredState evmS)).toNat ≤
                            balance0.toNat := by
                        simpa [hreserve0Eq] using hle0
                      obtain ⟨_, _, rd3661⟩ :=
                        uniswapMintRuntimeAmount0SubSuccessFromBalances rd3630 hle0
                      by_cases hlt1 :
                        balance1.toNat <
                          (reserve1Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I).toNat
                      · have hlt1Source :
                            balance1.toNat <
                              (uniswapReserve1Word (uniswapLockEnteredState evmS)).toNat := by
                          simpa [hreserve1Eq] using hlt1
                        have hbody :
                            ExecTransitionBody fork config contract evmS (mintStore I) mintTransition.body
                              .reverted := by
                          exact uniswapMintBodyReverts_amount1Underflow (hperm := by assumption) evmS evm0S evm1S I
                            (by simp only [evmS, initState]; exact hwv)
                            hunlockedStele hguard0 hguard1 hcall0 hdec0 hcall1 hdec1
                            hle0Source hlt1Source
                        exact (uniswapMintRuntimeAmount1SubUnderflowFromAmount0
                          rd3661 hlt1 ho32 hoSize ho132 ho1Size).reEquivExecutionRevert
                            hcode hdispatch (uniswapDecode_mint_ok hsz36) hbody
                      · have hle1 :
                            (reserve1Word
                              (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I).toNat ≤
                              balance1.toNat := by
                          omega
                        have hle1Source :
                            (uniswapReserve1Word (uniswapLockEnteredState evmS)).toNat ≤
                              balance1.toNat := by
                          simpa [hreserve1Eq] using hle1
                        let amount0 :=
                          UInt256.sub balance0
                            (reserve0Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I)
                        let amount1 :=
                          UInt256.sub balance1
                            (reserve1Word (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) I)
                        obtain ⟨_, _, rd3690⟩ :=
                          uniswapMintRuntimeAmount1SubSuccessFromAmount0
                            (amount0 := amount0) rd3661 hle1
                        obtain ⟨_, _, rd7696⟩ :=
                          uniswapMintRuntimeMintFeeEntryFromAmounts rd3690
                        obtain ⟨_, _, rd7765⟩ :=
                          uniswapMintFeeRuntimeFactoryExtcodesize rd7696 ho32 hoSize ho132 ho1Size
                        have henv1I : evm1S.executionEnv = I := henv1.trans henv0I
                        by_cases hfactoryNoCode :
                          extCodeSizeWord σ'' (mintFeeFactoryWord σ'' I) = ⟨0⟩
                        · have hfeeGuard :
                              evalExpr? config
                                (mintFeeCallFrame
                                  (uniswapReserve0Word (uniswapLockEnteredState evmS))
                                  (uniswapReserve1Word (uniswapLockEnteredState evmS)))
                                evm1S
                                (.binary .gt (.extCodeSize (.storage factoryRef)) (.intLit 0)) =
                                  .ok (.bool false) := by
                            exact mintFeeFactoryGuardFalse_of_noCode
                              (σ := σ'') (evm := evm1S) (I := I)
                              (reserve0 :=
                                uniswapReserve0Word (uniswapLockEnteredState evmS))
                              (reserve1 :=
                                uniswapReserve1Word (uniswapLockEnteredState evmS))
                              hPostAccounts1 henv1I hfactoryNoCode
                          have hbody :
                              ExecTransitionBody fork config contract evmS (mintStore I)
                                mintTransition.body .reverted := by
                            exact uniswapMintBodyReverts_mintFeeNoCode (hperm := by assumption) evmS evm0S evm1S I
                              (by simp only [evmS, initState]; exact hwv)
                              hunlockedStele hguard0 hguard1 hcall0 hdec0 hcall1 hdec1
                              hle0Source hle1Source hfeeGuard
                          exact (uniswapMintFeeRuntimeFactoryMissingCodeReverts rd7765
                              hfactoryNoCode).reEquivExecutionRevert
                            hcode hdispatch (uniswapDecode_mint_ok hsz36) hbody
                        · obtain ⟨σFee, zFee, outFee, A_inFee, AFee', callGasFee, _,
                              _, hΘFee, hlogsFee, rd7781, houtFeeSize⟩ :=
                            uniswapMintFeeRuntimeFactoryStaticcallMade rd7765 hdepth
                              hfactoryNoCode
                          obtain ⟨evmFeeS, hfeeCallAll, hPostAccountsFee, hσ0Fee, henvFee,
                              hlogsFeeS⟩ :=
                            uniswapMintFeeToTypedCall_source
                              (σ1 := σ'')
                              (σ₀ := σ₀) (I := I) (evm1S := evm1S)
                              (σ2 := σFee) (z2 := zFee)
                              (out2 := outFee) (A_in2 := A_inFee)
                              (callGas2 := callGasFee) (oPrev := o) (o := o1)
                              hPostAccounts1 hσ01I henv1I
                              hdepth ho32 hoSize ho132 ho1Size hΘFee hlogsFee
                          rw [← hlogsFeeS] at rd7781
                          have hfeeGuard :
                              evalExpr? config
                                (mintFeeCallFrame
                                  (uniswapReserve0Word (uniswapLockEnteredState evmS))
                                  (uniswapReserve1Word (uniswapLockEnteredState evmS)))
                                evm1S
                                (.binary .gt (.extCodeSize (.storage factoryRef)) (.intLit 0)) =
                                  .ok (.bool true) := by
                            exact mintFeeFactoryGuardTrue_of_code
                              (σ := σ'') (evm := evm1S) (I := I)
                              (reserve0 :=
                                uniswapReserve0Word (uniswapLockEnteredState evmS))
                              (reserve1 :=
                                uniswapReserve1Word (uniswapLockEnteredState evmS))
                              hPostAccounts1 henv1I hfactoryNoCode
                          obtain ⟨hFeeRev, hFeeRevShort, hFeeCont⟩ :=
                            uniswapMintFeeRuntimeFactoryResultBranchesFromCall rd7781
                              ho32 hoSize ho132 ho1Size houtFeeSize
                          by_cases hzFee : zFee = false
                          · have hfeeCall : typedCallViaEVM fork config evm1S
                                (EVM.address (uniswapAddressAtSlot evm1S ⟨5⟩))
                                "feeTo" 0 [] (false, evmFeeS, outFee) false := by
                              simpa [hzFee] using hfeeCallAll
                            have hbody :
                                ExecTransitionBody fork config contract evmS (mintStore I)
                                  mintTransition.body .reverted := by
                              exact uniswapMintBodyReverts_mintFeeCallFailure (hperm := by assumption)
                                evmS evm0S evm1S evmFeeS I
                                (by simp only [evmS, initState]; exact hwv)
                                hunlockedStele hguard0 hguard1 hcall0 hdec0 hcall1 hdec1
                                hle0Source hle1Source hfeeGuard hfeeCall
                            exact (hFeeRev hzFee).reEquivExecutionRevert
                              hcode hdispatch (uniswapDecode_mint_ok hsz36) hbody
                          · by_cases houtFeeShort : outFee.size < 32
                            · have hzFeeTrue : zFee = true := Bool.eq_true_of_not_eq_false hzFee
                              have hfeeCall : typedCallViaEVM fork config evm1S
                                  (EVM.address (uniswapAddressAtSlot evm1S ⟨5⟩))
                                  "feeTo" 0 [] (true, evmFeeS, outFee) false := by
                                simpa [hzFeeTrue] using hfeeCallAll
                              have hfeeDec : config.externalABI.decode? "feeTo" outFee = none :=
                                uniswapFeeToDecode_none_short houtFeeShort
                              have hbody :
                                  ExecTransitionBody fork config contract evmS (mintStore I)
                                    mintTransition.body .reverted := by
                                exact uniswapMintBodyReverts_mintFeeDecode (hperm := by assumption)
                                  evmS evm0S evm1S evmFeeS I
                                  (by simp only [evmS, initState]; exact hwv)
                                  hunlockedStele hguard0 hguard1 hcall0 hdec0 hcall1 hdec1
                                  hle0Source hle1Source hfeeGuard hfeeCall hfeeDec
                              exact (hFeeRevShort hzFeeTrue houtFeeShort).reEquivExecutionRevert
                                hcode hdispatch (uniswapDecode_mint_ok hsz36) hbody
                            · have hzFeeTrue : zFee = true :=
                                Bool.eq_true_of_not_eq_false hzFee
                              have houtFee32 : 32 ≤ outFee.size := not_lt.mp houtFeeShort
                              let feeToWord : UInt256 :=
                                UInt256.ofNat (fromByteArrayBigEndian (outFee.extract 0 32))
                              let feeTo : AccountAddress :=
                                AccountAddress.ofNat
                                  (fromByteArrayBigEndian (outFee.extract 0 32))
                              have hfeeCall : typedCallViaEVM fork config evm1S
                                  (EVM.address (uniswapAddressAtSlot evm1S ⟨5⟩))
                                  "feeTo" 0 [] (true, evmFeeS, outFee) false := by
                                simpa [hzFeeTrue] using hfeeCallAll
                              have hfeeDec :
                                  config.externalABI.decode? "feeTo" outFee =
                                    some [.address feeTo] := by
                                simpa [feeTo] using uniswapFeeToDecode_ok houtFee32
                              have henvFeeI : evmFeeS.executionEnv = I := henvFee.trans henv1I
                              have hkLastEq :
                                  mintFeeKLastWord evmFeeS =
                                    mintFeeKLastSlotWord σFee I :=
                                mintFeeKLastWord_eq_slot
                                  hPostAccountsFee henvFeeI
                              have htotalEq :
                                  mintFunctionTotalSupplyWord evmFeeS =
                                    solcSlotWordAt ⟨0⟩ σFee I :=
                                mintFunctionTotalSupplyWord_eq_slot
                                  hPostAccountsFee henvFeeI
                              have hamount0Eq := congrArg (balance0.sub ·) hreserve0Eq
                              have hamount1Eq := congrArg (balance1.sub ·) hreserve1Eq
                              by_cases hfeeToNonzero : UInt256.land feeToWord solcAddrMask ≠ ⟨0⟩
                              · by_cases hkLastNonzero : mintFeeKLastSlotWord σFee I ≠ ⟨0⟩
                                · exact uniswapMintFeeOnKLastNonzeroCompleteFromFactoryCases feeTo
                                    hcode hdispatch hsz36 hwv hunlockedStele hguard0 hguard1
                                    hcall0 hdec0 hcall1 hdec1 hle0Source hle1Source
                                    hfeeGuard hfeeCall hfeeDec rfl rd7781 ho32 hoSize
                                    ho132 ho1Size houtFeeSize hzFeeTrue houtFee32
                                    hkLastEq hreserve0Eq hreserve1Eq rfl rfl
                                    (by simpa [mintAmount0Word, amount0, evmS] using hamount0Eq)
                                    (by simpa [mintAmount1Word, amount1, evmS] using hamount1Eq)
                                    hfeeToNonzero hkLastNonzero
                                    hPostAccountsFee henvFeeI hσ0Fee rfl hperm
                                · exact uniswapMintFeeOnKLastZeroCompleteFromFactoryCases feeTo
                                    hcode hdispatch hsz36 hwv hunlockedStele hguard0 hguard1
                                    hcall0 hdec0 hcall1 hdec1 hle0Source hle1Source
                                    hfeeGuard hfeeCall hfeeDec rfl rd7781 ho32 hoSize
                                    ho132 ho1Size houtFeeSize hzFeeTrue houtFee32
                                    hkLastEq htotalEq rfl hreserve0Eq hreserve1Eq rfl rfl
                                    (by simpa [mintAmount0Word, amount0, evmS] using hamount0Eq)
                                    (by simpa [mintAmount1Word, amount1, evmS] using hamount1Eq)
                                    hfeeToNonzero (not_not.mp hkLastNonzero)
                                    hPostAccountsFee henvFeeI rfl hperm
                              · have hfeeToZero := not_not.mp hfeeToNonzero
                                by_cases hkLastNonzero : mintFeeKLastSlotWord σFee I ≠ ⟨0⟩
                                · exact uniswapMintFeeOffKLastNonzeroCompleteFromFactoryCases feeTo
                                    hcode hdispatch hsz36 hperm hwv hunlockedStele hguard0 hguard1
                                    hcall0 hdec0 hcall1 hdec1 hle0Source hle1Source
                                    hfeeGuard hfeeCall hfeeDec rfl hPostAccountsFee henvFeeI rfl
                                    rd7781 ho32 hoSize ho132 ho1Size houtFeeSize hzFeeTrue houtFee32
                                    hkLastEq rfl hreserve0Eq hreserve1Eq rfl rfl
                                    (by simpa [mintAmount0Word, amount0, evmS] using hamount0Eq)
                                    (by simpa [mintAmount1Word, amount1, evmS] using hamount1Eq)
                                    hfeeToZero hkLastNonzero rfl
                                · exact uniswapMintFeeOffKLastZeroCompleteFromFactoryCases feeTo
                                    hcode hdispatch hsz36 hwv hunlockedStele hguard0 hguard1
                                    hcall0 hdec0 hcall1 hdec1 hle0Source hle1Source
                                    hfeeGuard hfeeCall hfeeDec rfl rd7781 ho32 hoSize
                                    ho132 ho1Size houtFeeSize hzFeeTrue houtFee32
                                    hkLastEq htotalEq rfl hreserve0Eq hreserve1Eq rfl rfl
                                    (by simpa [mintAmount0Word, amount0, evmS] using hamount0Eq)
                                    (by simpa [mintAmount1Word, amount1, evmS] using hamount1Eq)
                                    hfeeToZero (not_not.mp hkLastNonzero)
                                    hPostAccountsFee henvFeeI rfl hperm
        · rw [not_lt] at hdepth
          have hdepth1024 : I.depth = 1024 := Fin.ext (by have := I.depth.isLt; omega)
          let evmL := uniswapLockEnteredState evmS
          let target := EVM.address (uniswapAddressAtSlot evmL ⟨6⟩)
          have hguard0 :=
            mintToken0GuardTrue_initState_of_code
              (σ₀ := σ₀) (A := A) (I := I)
              (g := Sat256.ofUInt256 g) htoken0NoCode
          have hdepthStele : evmL.executionEnv.depth = 1024 := by
            simpa [evmL, evmS, uniswapLockEnteredState, uniswapUnlockedState, initState,
              storageStore_executionEnv] using hdepth1024
          have hcall0 : typedCallViaEVM fork config evmL target "balanceOf" 0
              [.address evmL.executionEnv.codeOwner]
              (false, { evmL with substate := (Ethereum.EVM.callSubstate fork
                evmL.accountMap target evmL.substate) },
                ByteArray.empty) false := by
            exact callNotMade_depthLimit
              (cfg := config) (evm := evmL) (tgt := target)
              (name := "balanceOf") (args := [.address evmL.executionEnv.codeOwner])
              (callPerm := false)
              (balanceOfThisCalldataMem_encode evmL.executionEnv.codeOwner)
              hdepthStele
          have hbody :
              ExecTransitionBody fork config contract evmS (mintStore I) mintTransition.body
                .reverted := by
            exact uniswapMintBodyReverts_firstCallFailure (hperm := by assumption) evmS
              { evmL with substate := (Ethereum.EVM.callSubstate fork
                evmL.accountMap target evmL.substate) } I
              (by simp only [evmS, initState]; exact hwv)
              hunlockedStele hguard0 hcall0
          have hRuntime :
              RDrev fork uniswapV2PairBytecode (Sat256.ofUInt256 g)
                (initState σ σ₀ (Sat256.ofUInt256 g) A I) := by
            obtain ⟨_, _, _, rd3463⟩ :=
              uniswapMintRuntimeFirstBalanceOfStaticcallEntry
                (g := g) hlockEntered htoken0NoCode
            exact uniswapMintRuntimeFirstBalanceOfStaticcallDepthReverts
              rd3463 hdepth1024
              (by simp only [List.length_cons, List.length_nil]; omega)
              (by simp only [List.length_cons, List.length_nil]; omega)
          exact hRuntime.reEquivExecutionRevert hcode hdispatch
            (uniswapDecode_mint_ok hsz36) hbody
  · exact uniswapMintBodyDecodeFailed_short hcode hsize hwv hsel (by omega) hdispatch
/-- `mint` with any call permission; a static call halts at the lock-entry `SSTORE`. -/
theorem uniswapMintBodyAnyPerm
    {σ σ₀ A I} {g : UInt256}
    (hcode : I.code = uniswapV2PairBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I ⟨#[0x6a, 0x62, 0x78, 0x42]⟩)
    (hdispatch : dispatchMsg contract I.calldata = some mintTransition) :
    runtimeRefinementFor fork config contract σ σ₀ g A I := by
  by_cases hperm : I.perm = true
  · exact uniswapMintBody hcode hsize hperm hwv hsel hdispatch
  replace hperm : I.perm = false := by simpa using hperm
  by_cases hsz36 : 36 ≤ I.calldata.size
  · by_cases hlocked :
      ((σ.get? I.codeOwner |>.option (⟨0⟩ : UInt256)
        (fun acc => acc.storage.getD ⟨12⟩ ⟨0⟩)) : UInt256) ≠ (UInt256.ofNat 1)
    · exact uniswapMintBodyRevert_locked hcode hsize hwv hsel hsz36 hlocked hdispatch
    · have hunlocked :
        (σ.get? I.codeOwner |>.option (⟨0⟩ : UInt256)
          (fun acc => acc.storage.getD ⟨12⟩ ⟨0⟩)) =
          (⟨1⟩ : UInt256) := by
        exact not_not.mp hlocked
      have hsz4 : 4 ≤ I.calldata.size :=
        calldata_size_ge_of_selIs I ⟨#[0x6a, 0x62, 0x78, 0x42]⟩ rfl hsel
      have hreach : ∃ k C, RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
          (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨1041⟩
          [uniswapSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
          σ k C :=
        uniswapReachMintBody (g := Sat256.ofUInt256 g) hcode hwv hsz4 hsize hsel
      let evmS := initState σ σ₀ (Sat256.ofUInt256 g) A I
      have hunlockedStele :
          Stele.EVM.storageLoad evmS evmS.executionEnv.codeOwner ⟨12⟩ = ⟨1⟩ := by
        simpa [evmS, initState, Stele.EVM.storageLoad, Ethereum.State.lookupAccount,
          Ethereum.Account.lookupStorage] using hunlocked
      exact (uniswapMintX_lockEnteredStatic (g := Sat256.ofUInt256 g) hperm hunlocked
          (uniswapMintX_decoded_masked (g := Sat256.ofUInt256 g) hsz36 hsize hreach))
        |>.reEquivStaticHalt hcode hdispatch (uniswapDecode_mint_ok hsz36)
          (uniswapMintBodyStatic evmS I (by simp only [evmS, initState]; exact hwv)
            hunlockedStele (by simp only [evmS, initState]; exact hperm))
  · exact uniswapMintBodyDecodeFailed_short hcode hsize hwv hsel (by omega) hdispatch

end UniswapV2Pair
