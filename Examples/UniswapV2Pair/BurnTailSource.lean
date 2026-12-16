import Examples.UniswapV2Pair.MintAfterUpdateCases
import Examples.UniswapV2Pair.BurnUpdateSource

variable {fork : Ethereum.Fork}
open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
namespace UniswapV2Pair
set_option maxRecDepth 2000000

abbrev uniswapKLastIfFeeState (evm : EVM.State) (fee : Bool) : EVM.State :=
  if fee then mintKLastUpdatedState evm else evm
abbrev uniswapKLastIfFeeStmt : Stmt := .ite (.var "feeOn")
  [.assign .storage kLastRef (u256 (.binary .mul (.storage reserve0Ref) (.storage reserve1Ref)))] []

theorem uniswapKLastIfFeeSource {locals : Store} (evm : EVM.State) (fee : Bool)
    (hfee : locals.get? "feeOn" = some (.bool fee))
    (hr0 : locals.get? "reserve0" = none) (hr1 : locals.get? "reserve1" = none)
    (hk : locals.get? "kLast" = none)
    (hperm : evm.executionEnv.perm = true) :
    ExecStmt fork config { contract := contract, locals := locals } evm uniswapKLastIfFeeStmt
      (.ok { contract := contract, locals := locals } (uniswapKLastIfFeeState evm fee)) := by
  have heval : evalExpr? config { contract := contract, locals := locals } evm (.var "feeOn") = .ok (.bool fee) := by
    simp only [evalExpr?, EvalResult.ofOption, hfee]
  cases fee with
  | false => exact ExecStmt.iteFalse heval ExecBlock.nil
  | true =>
    exact ExecStmt.iteTrue heval (ExecBlock.consNormal
      (ExecStmt.assign
        (hperm := Or.inr hperm)
        (evalExpr_mint_kLastReserveProduct_of_storage evm hr0 hr1
        (mintFeeReserveProductNat_source_lt evm)) (mintAssignKLastProduct evm hk)) ExecBlock.nil)

/-- The state after `emit Burn(msg.sender, amount0, amount1, to)`. -/
def burnEmittedState (evm : EVM.State) (amount0 amount1 : UInt256)
    (recipient : AccountAddress) : EVM.State :=
  appendLog evm (burnEventLog evm.executionEnv.codeOwner
    (UInt256.ofNat evm.executionEnv.source.val) amount0 amount1 (UInt256.ofNat recipient.val))

@[simp] theorem burnEmittedState_accountMap (evm : EVM.State) (amount0 amount1 : UInt256)
    (recipient : AccountAddress) :
    (burnEmittedState evm amount0 amount1 recipient).accountMap = evm.accountMap := rfl

@[simp] theorem burnEmittedState_executionEnv (evm : EVM.State) (amount0 amount1 : UInt256)
    (recipient : AccountAddress) :
    (burnEmittedState evm amount0 amount1 recipient).executionEnv = evm.executionEnv := rfl

theorem burnEmittedState_logSeries (evm : EVM.State) (amount0 amount1 : UInt256)
    (recipient : AccountAddress) :
    (burnEmittedState evm amount0 amount1 recipient).substate.logSeries =
      evm.substate.logSeries.push (burnEventLog evm.executionEnv.codeOwner
        (UInt256.ofNat evm.executionEnv.source.val) amount0 amount1
        (UInt256.ofNat recipient.val)) := rfl

abbrev burnEmitStmt : Stmt := .emit "Burn" [sender, .var "amount0", .var "amount1", .var "to"]

theorem execStmt_emitBurn {evm : EVM.State} {locals : Store} {amount0 amount1 : UInt256}
    {recipient : AccountAddress}
    (ha0 : locals.get? "amount0" = some (uniswapUint256Value amount0))
    (ha1 : locals.get? "amount1" = some (uniswapUint256Value amount1))
    (hto : locals.get? "to" = some (.address recipient))
    (hperm : evm.executionEnv.perm = true) :
    ExecStmt fork config { contract := contract, locals := locals } evm burnEmitStmt
      (.ok { contract := contract, locals := locals }
        (burnEmittedState evm amount0 amount1 recipient)) :=
  ExecStmt.emit hperm
    (by
      simp only [evalExprs?, sender, evalExpr?, envValue, EvalResult.ofOption, ha0, ha1, hto,
        EvalResult.bind, bind, pure])
    (emitLog?_burn _ _ _ _ _)

abbrev burnAfterUpdateTail : List Stmt :=
  [uniswapKLastIfFeeStmt, burnEmitStmt] ++ lockExit ++ [.return [.var "amount0", .var "amount1"]]

theorem uniswapBurnAfterUpdateSourceReturns {locals : Store} (evm : EVM.State) (fee : Bool)
    (amount0 amount1 : UInt256) (recipient : AccountAddress)
    (hfee : locals.get? "feeOn" = some (.bool fee))
    (ha0 : locals.get? "amount0" = some (uniswapUint256Value amount0))
    (ha1 : locals.get? "amount1" = some (uniswapUint256Value amount1))
    (hto : locals.get? "to" = some (.address recipient))
    (hr0 : locals.get? "reserve0" = none) (hr1 : locals.get? "reserve1" = none)
    (hk : locals.get? "kLast" = none) (hu : locals.get? "unlocked" = none)
    (hperm : evm.executionEnv.perm = true) :
    ExecBlock fork config { contract := contract, locals := locals } evm burnAfterUpdateTail
      (.returned { contract := contract, locals := locals }
        (uniswapLockExitedState
          (burnEmittedState (uniswapKLastIfFeeState evm fee) amount0 amount1 recipient))
        (some [uniswapUint256Value amount0, uniswapUint256Value amount1])) := by
  have hpermK : (uniswapKLastIfFeeState evm fee).executionEnv.perm = true := by
    cases fee <;> simpa [uniswapKLastIfFeeState, mintKLastUpdatedState] using hperm
  have hkStep := uniswapKLastIfFeeSource (fork := fork) (hperm := by assumption) evm fee hfee hr0 hr1 hk
  have hlock := uniswapLockExitSuffix (fork := fork) (hperm := hpermK)
    (burnEmittedState (uniswapKLastIfFeeState evm fee) amount0 amount1 recipient) locals hu
  have hreturn : ExecBlock fork config { contract := contract, locals := locals }
      (uniswapLockExitedState
        (burnEmittedState (uniswapKLastIfFeeState evm fee) amount0 amount1 recipient))
      [.return [.var "amount0", .var "amount1"]]
      (.returned { contract := contract, locals := locals }
        (uniswapLockExitedState
          (burnEmittedState (uniswapKLastIfFeeState evm fee) amount0 amount1 recipient))
        (some [uniswapUint256Value amount0, uniswapUint256Value amount1])) := by
    exact ExecBlock.consReturn (ExecStmt.return (by
      simp only [evalExprs?, evalExpr?, EvalResult.ofOption, ha0, ha1, EvalResult.bind, bind, pure]))
  exact ExecBlock.consNormal hkStep (ExecBlock.consNormal (execStmt_emitBurn ha0 ha1 hto hpermK)
    (execBlock_append hlock hreturn))

theorem burnAfterUpdateStore_bases (reserveEvm callEvm feeEvm : EVM.State) (I : ExecutionEnv)
    (balance0 balance1 : UInt256) (feeOn : Bool) (newBalance0 newBalance1 : UInt256) :
    let locals := (burnBeforeUpdateStore reserveEvm callEvm feeEvm I balance0 balance1 feeOn newBalance0 newBalance1).insert "_updateResult" .unit
    locals.get? "reserve0" = none ∧ locals.get? "reserve1" = none ∧ locals.get? "kLast" = none ∧ locals.get? "unlocked" = none := by
  dsimp only
  unfold burnBeforeUpdateStore burnAfterTransfersStore burnAfterInternalStore burnAmountsStore
    burnTotalSupplyStore burnFeeStore burnLiquidityStore burnBalanceStore burnBalance0Store
    burnCacheStore burnReserveStore burnStore
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals repeat' first | rw [store_get_ne _ _ (by decide)]
  all_goals simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_empty]

theorem uniswapBurnBodyReturns_afterUpdate (evm evmU evmR : EVM.State) (I : ExecutionEnv) (locals : Store) (amount0 amount1 : UInt256)
    (hprefix : ExecBlock fork config { contract := contract, locals := burnStore I } evm burnBeforeUpdatePrefix
      (.ok { contract := contract, locals := locals } evmU))
    (hupdate : ExecStmt fork config { contract := contract, locals := locals } evmU
      (.internalCall "_update" [.var "newBalance0", .var "newBalance1", .var "_reserve0", .var "_reserve1"] "_updateResult")
      (.ok (resumeAfterInternalCall { contract := contract, locals := locals } "_updateResult" none) evmR))
    {evmFinal : EVM.State}
    (htail : ExecBlock fork config (resumeAfterInternalCall { contract := contract, locals := locals } "_updateResult" none) evmR
      burnAfterUpdateTail (.returned (resumeAfterInternalCall { contract := contract, locals := locals } "_updateResult" none)
        evmFinal (some [uniswapUint256Value amount0, uniswapUint256Value amount1]))) :
    ExecTransitionBody fork config contract evm (burnStore I) burnTransition.body
      (.returned (resumeAfterInternalCall { contract := contract, locals := locals } "_updateResult" none)
        evmFinal (some [uniswapUint256Value amount0, uniswapUint256Value amount1])) := by
  apply ExecFuncBody.execBlockRet
  simpa only [burnTransition, burnBeforeUpdatePrefix, burnBeforeUpdatedBalancesPrefix, burnBeforeTransfersPrefix,
    burnBeforeAmountsPrefix, burnBeforeFeePrefix, burnCachePrefix, burnAmount0Stmt, burnAmount1Stmt,
    burnAmountsRequireStmt, burnAmountsRequireExpr, burnInternalBurnStmt, burnAfterUpdateTail,
    uniswapKLastIfFeeStmt, burnEmitStmt, updateReservesStmtsWith, List.append_assoc, List.cons_append, List.nil_append] using
    execBlock_append hprefix (ExecBlock.consNormal hupdate htail)

end UniswapV2Pair
