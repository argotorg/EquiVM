import Examples.UniswapV2Pair.MintRuntimeAfterFee
import Examples.UniswapV2Pair.MintSourceReturns
import Examples.UniswapV2Pair.MintReserveProductFits

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace UniswapV2Pair

set_option maxRecDepth 2000000 in
theorem uniswapMintAfterUpdateRuntimeReturns
    {σ σ₀ A I} {g : UInt256}
    {σUpd : AccountMap}
    {mem rdata : ByteArray} {k C : ℕ}
    {totalSupply feeOn amount0 amount1 balance0 balance1 reserve0 reserve1 liquidity toWord sel :
      UInt256} {locals : Store} (evm : EVM.State) (fee : Bool)
    (rd3926 : RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨3926⟩
      [totalSupply, feeOn, amount1, amount0, balance1, balance0, reserve1, reserve0,
        liquidity, toWord, ⟨861⟩, sel]
      mem feeToStaticcallActiveWords rdata σUpd k C evm.substate.logSeries)
    (hAccounts : Eq σUpd evm.accountMap)
    (henv : evm.executionEnv = I)
    (hflag : feeOn = if fee then ⟨1⟩ else ⟨0⟩)
    (hamount0 : locals.get? "amount0" = some (uniswapUint256Value amount0))
    (hamount1 : locals.get? "amount1" = some (uniswapUint256Value amount1))
    (hfee : locals.get? "feeOn" = some (.bool fee))
    (hliq : locals.get? "liquidity" = some (uniswapUint256Value liquidity))
    (hreserve0 : locals.get? "reserve0" = none)
    (hreserve1 : locals.get? "reserve1" = none)
    (hkLast : locals.get? "kLast" = none)
    (hunlocked : locals.get? "unlocked" = none)
    (hmem : mem.size = 192)
    (hmem64 : mem.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩)
    (hperm : I.perm = true) :
    ∃ evm' σ',
      ExecBlock fork config { contract := contract, locals := locals } evm
        ([.ite (.var "feeOn")
          [.assign .storage kLastRef
            (u256 (.binary .mul (.storage reserve0Ref) (.storage reserve1Ref)))] [],
          .emit "Mint" [sender, .var "amount0", .var "amount1"]] ++
          lockExit ++ [.return [.var "liquidity"]])
        (.returned { contract := contract, locals := locals } evm'
          (some [uniswapUint256Value liquidity])) ∧
      σ' = evm'.accountMap ∧
      RDret fork uniswapV2PairBytecode (Sat256.ofUInt256 g)
        (initState σ σ₀ (Sat256.ofUInt256 g) A I)
        σ' (UInt256.toByteArray liquidity) evm'.substate.logSeries := by
  cases fee with
  | false =>
    refine ⟨uniswapLockExitedState (mintEmittedState evm amount0 amount1),
      sstoreAccountMap I.codeOwner σUpd ⟨12⟩ ⟨1⟩,
      uniswapMintAfterUpdateFeeOffReturn (hperm := by simpa only [henv] using hperm)
        evm amount0 amount1 liquidity hamount0 hamount1 hfee hliq hunlocked, ?_, ?_⟩
    · simpa only [uniswapLockExitedState, uniswapUnlockedState, storageStore_accountMap,
        mintEmittedState_accountMap, mintEmittedState_executionEnv, henv] using congrArg
          (fun accounts => sstoreAccountMap I.codeOwner accounts ⟨12⟩ ⟨1⟩) hAccounts
    · rw [uniswapLockExitedState_substate, mintEmittedState_logSeries, henv]
      exact uniswapMintRuntimeAfterUpdateFeeOffReturns rd3926 hflag hmem hmem64 hperm
  | true =>
    have hslot8 : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨8⟩ =
        solcSlotWordAt ⟨8⟩ σUpd I := by
      simpa only [Stele.EVM.storageLoad, State.lookupAccount, Account.lookupStorage,
        solcSlotWordAt, solcSlotWord, henv, ← hAccounts]
    have hkLastValue :
        mintFeeReserveProductWord (uniswapReserve0Word evm) (uniswapReserve1Word evm) =
          UInt256.mul (UInt256.land (solcSlotWordAt ⟨8⟩ σUpd I) reserve112Mask)
            (UInt256.land (UInt256.div (solcSlotWordAt ⟨8⟩ σUpd I) reserve112Shift)
              reserve112Mask) := by
      rw [mintFeeReserveProductWord_eq_mul _ _ (mintFeeReserveProductNat_source_lt evm)]
      simp only [uniswapReserve0Word, uniswapReserve1Word, hslot8]
    have hKLastAccounts := congrArg
      (fun accounts => sstoreAccountMap I.codeOwner accounts ⟨11⟩
        (mintFeeReserveProductWord (uniswapReserve0Word evm) (uniswapReserve1Word evm)))
      hAccounts
    have hAfterKLast : Eq
        (sstoreAccountMap I.codeOwner σUpd ⟨11⟩
          (UInt256.mul (UInt256.land (solcSlotWordAt ⟨8⟩ σUpd I) reserve112Mask)
            (UInt256.land (UInt256.div (solcSlotWordAt ⟨8⟩ σUpd I) reserve112Shift)
              reserve112Mask))) (mintKLastUpdatedState evm).accountMap := by
      simpa only [mintKLastUpdatedState, storageStore_accountMap, henv, hkLastValue]
        using hKLastAccounts
    refine ⟨uniswapLockExitedState
        (mintEmittedState (mintKLastUpdatedState evm) amount0 amount1),
      sstoreAccountMap I.codeOwner
        (sstoreAccountMap I.codeOwner σUpd ⟨11⟩
          (UInt256.mul (UInt256.land (solcSlotWordAt ⟨8⟩ σUpd I) reserve112Mask)
            (UInt256.land (UInt256.div (solcSlotWordAt ⟨8⟩ σUpd I) reserve112Shift)
              reserve112Mask))) ⟨12⟩ ⟨1⟩,
      uniswapMintAfterUpdateFeeOnReturn (hperm := by simpa only [henv] using hperm)
        evm amount0 amount1 liquidity hamount0 hamount1 hfee hliq hreserve0 hreserve1
        hkLast hunlocked (mintFeeReserveProductNat_source_lt evm), ?_, ?_⟩
    · simpa only [uniswapLockExitedState, uniswapUnlockedState, storageStore_accountMap,
        storageStore_executionEnv, mintEmittedState_accountMap, mintEmittedState_executionEnv,
        mintKLastUpdatedState, henv]
        using congrArg
          (fun accounts => sstoreAccountMap I.codeOwner accounts ⟨12⟩ ⟨1⟩) hAfterKLast
    · rw [uniswapLockExitedState_substate, mintEmittedState_logSeries, mintKLastUpdatedState,
        storageStore_substate, storageStore_executionEnv, henv]
      exact uniswapMintRuntimeAfterUpdateFeeOnReturns rd3926
        (by rw [hflag]; native_decide) (mintFeeReserveProductNat_masked_lt _) hmem hmem64 hperm

end UniswapV2Pair
