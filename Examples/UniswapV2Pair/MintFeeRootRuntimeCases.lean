import Examples.UniswapV2Pair.ZeroSlotMemory
import Examples.UniswapV2Pair.MintFeeActualHelpers
import Examples.UniswapV2Pair.MintTailMintCases

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace UniswapV2Pair

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 1000000 in
theorem uniswapMintFeeActualRootRuntimeCasesWithMemoryOfTail
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σFee : AccountMap}
     {mem rdata : ByteArray} {k C : ℕ}
    {rootK rootKLast : Int} {feeTo : AccountAddress}
    {kLast feeToWord reserve0 reserve1 ret : UInt256} {R : List UInt256}
    (evmFeeS : EVM.State) (rd7899 : RD fork uniswapV2PairBytecode I g
      s0 ⟨7899⟩
      (UInt256.ofNat rootKLast.toNat :: ⟨0⟩ :: UInt256.ofNat rootK.toNat :: kLast :: feeToWord ::
        ⟨1⟩ :: reserve1 :: reserve0 :: ret :: R)
      mem feeToStaticcallActiveWords rdata σFee k C evmFeeS.substate.logSeries)
    (hAccounts : σFee = evmFeeS.accountMap)
    (henv : evmFeeS.executionEnv = I)
    (hσ0 : evmFeeS.σ₀ = s0.σ₀)
    (hrecipient : feeTo = AccountAddress.ofNat feeToWord.toNat)
    (hrootKNonneg : 0 ≤ rootK) (hrootKSize : rootK.toNat < UInt256.size)
    (hrootKLastNonneg : 0 ≤ rootKLast) (hrootKLastSize : rootKLast.toNat < UInt256.size)
    (hperm : I.perm = true) (hmem : mem.size = 164)
    (hmem64 : mem.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩)
    (hret : (D_J uniswapV2PairBytecode 0).contains ret = true)
    (hov : R.length + 32 ≤ 1024) :
    (ExecBlock fork config
      (mintFeeAfterRootKLastFrame reserve0 reserve1 feeTo true kLast rootK rootKLast)
      evmFeeS [mintFeeRootComparisonStmt] .reverted ∧
      RDrev fork uniswapV2PairBytecode g
        s0) ∨
    (∃ frame' evm' σ' mem' k' C',
      ExecBlock fork config
        (mintFeeAfterRootKLastFrame reserve0 reserve1 feeTo true kLast rootK rootKLast)
        evmFeeS [mintFeeRootComparisonStmt] (.ok frame' evm') ∧
      evalExpr? config frame' evm' (.var "feeOn") = .ok (.bool true) ∧
      σ' = evm'.accountMap ∧ evm'.executionEnv = I ∧
      RD fork uniswapV2PairBytecode I g
        s0 ret
        (⟨1⟩ :: R) mem' feeToStaticcallActiveWords rdata σ' k' C' evm'.substate.logSeries ∧
      mem'.size = 164 ∧ mem'.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩ ∧
      mem'.readWithPadding 96 32 = mem.readWithPadding 96 32 ∧
      evm'.σ₀ = s0.σ₀) := by
  have htotalEq := mintFunctionTotalSupplyWord_eq_slot hAccounts henv
  by_cases hroot : rootK > rootKLast
  · rcases uniswapMintFeeActualRootArithmeticCasesOfTail (hov := hov) rd7899 htotalEq hroot hrootKNonneg
      hrootKSize hrootKLastNonneg hrootKLastSize hmem hmem64 with
      ⟨hnumFit, hrootFiveFit, hdenFit⟩ | hrev
    · have hdenom := mintFeeDenominatorWord_ne_zero_of_fits hroot hrootKLastNonneg
        hrootFiveFit hdenFit
      have hliqFit := mintFeeLiquidityInt_toNat_lt evmFeeS rootK rootKLast
      have hliqRuntimeEq := mintFeeLiquidityWord_eq_runtime_div evmFeeS rootK rootKLast
        hroot hrootKNonneg hrootKSize hrootKLastNonneg hnumFit hrootFiveFit hdenFit hliqFit
      rw [htotalEq] at hliqRuntimeEq
      have hnumFitRuntime := mintFeeRuntimeNumeratorFit evmFeeS rootK rootKLast hroot
        hrootKNonneg hrootKSize hrootKLastNonneg hnumFit
      rw [htotalEq] at hnumFitRuntime
      obtain ⟨_, _, rd7982⟩ := uniswapMintFeeRuntimeAfterRootsPositiveComputedLiquidityEntryOfTail (hov := hov)
        rd7899 (wordOfInt_toNat_lt_of_int_lt rootK rootKLast hroot hrootKSize hrootKLastNonneg)
        hnumFitRuntime (mintFeeRuntimeRootTimesFiveFit rootK hrootFiveFit)
        (mintFeeRuntimeDenominatorFit rootK rootKLast hrootFiveFit hdenFit)
      obtain ⟨_, _, rd7999Raw⟩ := uniswapMintFeeRuntimePositiveLiquidityEntryOfTail (hov := hov) rd7982
        (mintFeeRuntimeDenominator_ne_zero rootK rootKLast hrootFiveFit hdenFit hdenom)
      rw [← hliqRuntimeEq] at rd7999Raw
      by_cases hliq : mintFeeLiquidityInt evmFeeS rootK rootKLast > 0
      · obtain ⟨_, _, rd8128⟩ := uniswapMintFeeRuntimePositiveLiquidityMintEntryOfTail (hov := hov) rd7999Raw
          (mintFeeLiquidityWord_ne_zero_of_pos evmFeeS rootK rootKLast hliq hliqFit)
        have htotalNewEq := mintFunctionTotalSupplyNewNat_eq_runtime
          (liquidity := mintFeeLiquidityWord evmFeeS rootK rootKLast) hAccounts henv
        have hargs := evalExprs_mintFee_mintArgs evmFeeS reserve0 reserve1 feeTo kLast
          rootK rootKLast (le_of_lt hliq) hliqFit
        by_cases hfitSupply : mintFunctionTotalSupplyNewNat evmFeeS
            (mintFeeLiquidityWord evmFeeS rootK rootKLast) < UInt256.size
        · have htotalFit := hfitSupply
          rw [htotalNewEq] at htotalFit
          have hbalanceEq := mintFunctionToBalanceNewNat_eq_runtimeMintRecipient
            (mem := mem) hAccounts henv hrecipient (by rw [hmem]; omega) hfitSupply
          by_cases hfitBalance : mintFunctionToBalanceNewNat evmFeeS feeTo
              (mintFeeLiquidityWord evmFeeS rootK rootKLast) < UInt256.size
          · have hbalanceFit := hfitBalance
            rw [hbalanceEq] at hbalanceFit
            obtain ⟨_, _, rd8014⟩ := uniswapInternalMintRuntimeSuccess rd8128
              hperm htotalFit hbalanceFit
              (uniswapInternalMintDoubleBalanceHashMem_mload64_of_ge160 feeToWord
                (by rw [hmem]; omega) hmem64)
              (uniswapInternalMintSuccessMem_mload64_of_ge160 feeToWord
                (mintFeeLiquidityWord evmFeeS rootK rootKLast) (by rw [hmem]; omega) hmem64)
              (by jump_dest) (by simp only [List.length_cons]; omega)
            obtain ⟨_, _, rdRet⟩ :=
              uniswapMintFeeRuntimeAfterInternalMintReturnOfTail rd8014 hret hov
            rw [← mintFunctionPostState_logSeries_of_word henv hrecipient] at rdRet
            refine Or.inr ⟨_, _, _, _, _, _,
              uniswapMintFeeAfterRoots_positiveWithLiquidity (hperm := by simpa only [henv] using hperm) evmFeeS reserve0 reserve1
                feeTo kLast rootK rootKLast hroot hrootKNonneg hrootKSize hrootKLastNonneg
                hnumFit hrootFiveFit hdenFit hdenom hliq hliqFit hfitSupply hfitBalance,
              evalExpr_mintFee_afterFeeMint_feeOn evmFeeS _ reserve0 reserve1 feeTo
                kLast rootK rootKLast,
              mintFunctionPostState_accountMap_eq_of_runtimeMintRecipient hAccounts henv
                hrecipient (by rw [hmem]; omega) hfitSupply hfitBalance,
              ?_, rdRet, ?_, ?_, ?_, ?_⟩
            · rw [mintFunctionPostState_executionEnv, henv]
            · exact (uniswapInternalMintSuccessMem_size_of_ge160 feeToWord
                (mintFeeLiquidityWord evmFeeS rootK rootKLast) (by rw [hmem]; omega)).trans hmem
            · exact uniswapInternalMintSuccessMem_read64_of_ge160 feeToWord
                (mintFeeLiquidityWord evmFeeS rootK rootKLast) (by rw [hmem]; omega) hmem64
            · exact uniswapInternalMintSuccessMem_read96 feeToWord
                (mintFeeLiquidityWord evmFeeS rootK rootKLast) (by rw [hmem]; omega)
            · simpa only [mintFunctionPostState, mintFunctionAfterToBalanceState,
                mintFunctionAfterTotalSupplyState, appendLog_σ₀, storageStore_σ0] using hσ0
          · exact Or.inl ⟨uniswapMintFeeAfterRoots_mintCallReverts evmFeeS reserve0 reserve1
              feeTo kLast rootK rootKLast hroot hrootKNonneg hrootKSize hrootKLastNonneg
              hnumFit hrootFiveFit hdenFit hdenom hliq
              (uniswapMintFunctionCallRevert_balanceOverflow (fork := fork) (hperm := by simpa only [henv] using hperm) rfl hargs hfitSupply
                (Nat.le_of_not_lt hfitBalance)),
              uniswapInternalMintRuntimeBalanceOverflowReverts rd8128 hperm htotalFit
                (by rw [← hbalanceEq]; exact Nat.le_of_not_lt hfitBalance) hmem hmem64
                (by simp only [List.length_cons]; omega)⟩
        · exact Or.inl ⟨uniswapMintFeeAfterRoots_mintCallReverts evmFeeS reserve0 reserve1
            feeTo kLast rootK rootKLast hroot hrootKNonneg hrootKSize hrootKLastNonneg
            hnumFit hrootFiveFit hdenFit hdenom hliq
            (uniswapMintFunctionCallRevert_totalSupplyOverflow rfl hargs
              (Nat.le_of_not_lt hfitSupply)),
            uniswapInternalMintRuntimeTotalSupplyOverflowReverts rd8128
              (by rw [← htotalNewEq]; exact Nat.le_of_not_lt hfitSupply) hmem hmem64
              (by simp only [List.length_cons]; omega)⟩
      · obtain ⟨_, _, rdRet⟩ := uniswapMintFeeRuntimePositiveLiquidityZeroNoMintReturnOfTail
          rd7999Raw (mintFeeLiquidityWord_eq_zero_of_not_pos evmFeeS rootK rootKLast hliq)
          hret hov
        exact Or.inr ⟨_, evmFeeS, σFee, mem, _, _,
          uniswapMintFeeAfterRoots_positiveNoLiquidity evmFeeS reserve0 reserve1 feeTo kLast
            rootK rootKLast hroot hrootKNonneg hrootKSize hrootKLastNonneg
            hnumFit hrootFiveFit hdenFit hdenom hliq,
          evalExpr_mintFee_afterLiquidity_feeOn evmFeeS reserve0 reserve1 feeTo true kLast
            rootK rootKLast, hAccounts, henv, rdRet, hmem, hmem64, rfl, hσ0⟩
    · exact Or.inl hrev
  · obtain ⟨_, _, rdRet⟩ := uniswapMintFeeRuntimeAfterRootsNoMintReturnOfTail rd7899
      (wordOfInt_toNat_le_of_int_not_gt rootK rootKLast hroot hrootKSize hrootKLastSize)
      hret hov
    exact Or.inr ⟨_, evmFeeS, σFee, mem, _, _,
      uniswapMintFeeAfterRoots_noMint evmFeeS reserve0 reserve1 feeTo kLast rootK rootKLast hroot,
      evalExpr_mintFee_afterRootKLast_feeOn evmFeeS reserve0 reserve1 feeTo true kLast
        rootK rootKLast, hAccounts, henv, rdRet, hmem, hmem64, rfl, hσ0⟩


set_option maxRecDepth 2000000 in
set_option maxHeartbeats 1000000 in
theorem uniswapMintFeeActualRootRuntimeCasesWithWorldOfTail
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σFee : AccountMap}
     {mem rdata : ByteArray} {k C : ℕ}
    {rootK rootKLast : Int} {feeTo : AccountAddress}
    {kLast feeToWord reserve0 reserve1 ret : UInt256} {R : List UInt256}
    (evmFeeS : EVM.State) (rd7899 : RD fork uniswapV2PairBytecode I g
      s0 ⟨7899⟩
      (UInt256.ofNat rootKLast.toNat :: ⟨0⟩ :: UInt256.ofNat rootK.toNat :: kLast :: feeToWord ::
        ⟨1⟩ :: reserve1 :: reserve0 :: ret :: R)
      mem feeToStaticcallActiveWords rdata σFee k C evmFeeS.substate.logSeries)
    (hAccounts : σFee = evmFeeS.accountMap)
    (henv : evmFeeS.executionEnv = I)
    (hσ0 : evmFeeS.σ₀ = s0.σ₀)
    (hrecipient : feeTo = AccountAddress.ofNat feeToWord.toNat)
    (hrootKNonneg : 0 ≤ rootK) (hrootKSize : rootK.toNat < UInt256.size)
    (hrootKLastNonneg : 0 ≤ rootKLast) (hrootKLastSize : rootKLast.toNat < UInt256.size)
    (hperm : I.perm = true) (hmem : mem.size = 164)
    (hmem64 : mem.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩)
    (hret : (D_J uniswapV2PairBytecode 0).contains ret = true)
    (hov : R.length + 32 ≤ 1024) :
    (ExecBlock fork config
      (mintFeeAfterRootKLastFrame reserve0 reserve1 feeTo true kLast rootK rootKLast)
      evmFeeS [mintFeeRootComparisonStmt] .reverted ∧
      RDrev fork uniswapV2PairBytecode g
        s0) ∨
    (∃ frame' evm' σ' mem' k' C',
      ExecBlock fork config
        (mintFeeAfterRootKLastFrame reserve0 reserve1 feeTo true kLast rootK rootKLast)
        evmFeeS [mintFeeRootComparisonStmt] (.ok frame' evm') ∧
      evalExpr? config frame' evm' (.var "feeOn") = .ok (.bool true) ∧
      σ' = evm'.accountMap ∧ evm'.executionEnv = I ∧
      RD fork uniswapV2PairBytecode I g
        s0 ret
        (⟨1⟩ :: R) mem' feeToStaticcallActiveWords rdata σ' k' C' evm'.substate.logSeries ∧
      mem'.size = 164 ∧ mem'.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩ ∧
      evm'.σ₀ = s0.σ₀) := by
  rcases uniswapMintFeeActualRootRuntimeCasesWithMemoryOfTail evmFeeS rd7899 hAccounts henv hσ0
      hrecipient hrootKNonneg hrootKSize hrootKLastNonneg hrootKLastSize hperm hmem hmem64 hret hov with
    hrev | ⟨f, e, σ', m, k', C', hb, hf, ha, he, rd, hm, h64, _, hσ0⟩
  · exact Or.inl hrev
  · exact Or.inr ⟨f, e, σ', m, k', C', hb, hf, ha, he, rd, hm, h64, hσ0⟩


set_option maxRecDepth 2000000 in
set_option maxHeartbeats 1000000 in
theorem uniswapMintFeeActualRootRuntimeCasesOfTail
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σFee : AccountMap}
     {mem rdata : ByteArray} {k C : ℕ}
    {rootK rootKLast : Int} {feeTo : AccountAddress}
    {kLast feeToWord reserve0 reserve1 ret : UInt256} {R : List UInt256}
    (evmFeeS : EVM.State) (rd7899 : RD fork uniswapV2PairBytecode I g
      s0 ⟨7899⟩
      (UInt256.ofNat rootKLast.toNat :: ⟨0⟩ :: UInt256.ofNat rootK.toNat :: kLast :: feeToWord ::
        ⟨1⟩ :: reserve1 :: reserve0 :: ret :: R)
      mem feeToStaticcallActiveWords rdata σFee k C evmFeeS.substate.logSeries)
    (hAccounts : σFee = evmFeeS.accountMap)
    (henv : evmFeeS.executionEnv = I)
    (hσ0 : evmFeeS.σ₀ = s0.σ₀)
    (hrecipient : feeTo = AccountAddress.ofNat feeToWord.toNat)
    (hrootKNonneg : 0 ≤ rootK) (hrootKSize : rootK.toNat < UInt256.size)
    (hrootKLastNonneg : 0 ≤ rootKLast) (hrootKLastSize : rootKLast.toNat < UInt256.size)
    (hperm : I.perm = true) (hmem : mem.size = 164)
    (hmem64 : mem.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩)
    (hret : (D_J uniswapV2PairBytecode 0).contains ret = true)
    (hov : R.length + 32 ≤ 1024) :
    (ExecBlock fork config
      (mintFeeAfterRootKLastFrame reserve0 reserve1 feeTo true kLast rootK rootKLast)
      evmFeeS [mintFeeRootComparisonStmt] .reverted ∧
      RDrev fork uniswapV2PairBytecode g
        s0) ∨
    (∃ frame' evm' σ' mem' k' C',
      ExecBlock fork config
        (mintFeeAfterRootKLastFrame reserve0 reserve1 feeTo true kLast rootK rootKLast)
        evmFeeS [mintFeeRootComparisonStmt] (.ok frame' evm') ∧
      evalExpr? config frame' evm' (.var "feeOn") = .ok (.bool true) ∧
      σ' = evm'.accountMap ∧ evm'.executionEnv = I ∧
      RD fork uniswapV2PairBytecode I g
        s0 ret
        (⟨1⟩ :: R) mem' feeToStaticcallActiveWords rdata σ' k' C' evm'.substate.logSeries ∧
      mem'.size = 164 ∧ mem'.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩ ∧
      evm'.σ₀ = s0.σ₀) := by
  rcases uniswapMintFeeActualRootRuntimeCasesWithWorldOfTail evmFeeS rd7899 hAccounts henv hσ0
      hrecipient hrootKNonneg hrootKSize hrootKLastNonneg hrootKLastSize hperm hmem
      hmem64 hret hov with hrev | ⟨f, e, σ', m, k', C', hb, hf, ha, he, rd, hm, h64, hσ0⟩
  · exact Or.inl hrev
  · exact Or.inr ⟨f, e, σ', m, k', C', hb, hf, ha, he, rd, hm, h64, hσ0⟩

end UniswapV2Pair
