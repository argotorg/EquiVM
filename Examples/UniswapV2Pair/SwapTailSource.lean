import Examples.UniswapV2Pair.SwapCallbackInput
import Examples.UniswapV2Pair.SwapUpdateSource

variable {fork : Ethereum.Fork}
open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
namespace UniswapV2Pair
set_option maxRecDepth 2000

theorem swapBeforeUpdateFrame_unlocked (evm : EVM.State) (I : ExecutionEnv)
    (balance0 balance1 amount0In amount1In : UInt256) :
    (swapBeforeUpdateFrame evm I balance0 balance1 amount0In amount1In).locals.get? "unlocked" = none := by
  unfold swapBeforeUpdateFrame
  rw [swapAfterAdjustmentsFrame_get_ne _ _ _ _ (by decide) (by decide),
    swapAfterInputsFrame_get_ne _ _ _ _ (by decide) (by decide)]
  unfold swapBeforeInputsFrame
  rw [swapAfterBalancesFrame_get_ne _ _ _ _ (by decide) (by decide),
    swapAfterCallbackFrame_get_ne _ _ _ (by decide),
    swapAfterTransfersFrame_get_ne _ _ _ _ (by decide) (by decide)]
  change (swapTokenStore evm I).get? "unlocked" = none
  unfold swapTokenStore swapReserveStore swapStore
  repeat' rw [store_get_ne _ _ (by decide)]
  simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_empty]

theorem swapBeforeUpdateFrame_eventGets (evm : EVM.State) (I : ExecutionEnv)
    (balance0 balance1 amount0In amount1In : UInt256) :
    (swapBeforeUpdateFrame evm I balance0 balance1 amount0In amount1In).locals.get? "amount0In" =
      some (uniswapUint256Value amount0In) ∧
    (swapBeforeUpdateFrame evm I balance0 balance1 amount0In amount1In).locals.get? "amount1In" =
      some (uniswapUint256Value amount1In) ∧
    (swapBeforeUpdateFrame evm I balance0 balance1 amount0In amount1In).locals.get? "amount0Out" =
      some (uniswapUint256Value (swapAmount0OutWord I)) ∧
    (swapBeforeUpdateFrame evm I balance0 balance1 amount0In amount1In).locals.get? "amount1Out" =
      some (uniswapUint256Value (swapAmount1OutWord I)) ∧
    (swapBeforeUpdateFrame evm I balance0 balance1 amount0In amount1In).locals.get? "to" =
      some (.address (AccountAddress.ofNat (swapToWord I).toNat)) := by
  obtain ⟨hb0, hb1, -, -, ho0, ho1⟩ := swapBeforeInputsFrame_gets evm I balance0 balance1
  obtain ⟨-, -, hi0, hi1⟩ := swapAfterInputsFrame_adjustmentGets
    (swapBeforeInputsFrame evm I balance0 balance1) amount0In amount1In balance0 balance1 hb0 hb1
  have hto := (swapAfterTransfersFrame_callbackGets evm I).1
  unfold swapBeforeUpdateFrame
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [swapAfterAdjustmentsFrame_get_ne _ _ _ _ (by decide) (by decide)]
  · exact hi0
  · exact hi1
  all_goals rw [swapAfterInputsFrame_get_ne _ _ _ _ (by decide) (by decide)]
  · exact ho0
  · exact ho1
  · rw [swapBeforeInputsFrame, swapAfterBalancesFrame_get_ne _ _ _ _ (by decide) (by decide),
      swapAfterCallbackFrame_get_ne _ _ _ (by decide)]
    exact hto

/-- The state after `emit Swap(msg.sender, amount0In, amount1In, amount0Out, amount1Out, to)`. -/
def swapEmittedState (evm : EVM.State) (amount0In amount1In amount0Out amount1Out : UInt256)
    (recipient : AccountAddress) : EVM.State :=
  appendLog evm (swapEventLog evm.executionEnv.codeOwner
    (UInt256.ofNat evm.executionEnv.source.val) amount0In amount1In amount0Out amount1Out
    (UInt256.ofNat recipient.val))

@[simp] theorem swapEmittedState_accountMap (evm : EVM.State)
    (amount0In amount1In amount0Out amount1Out : UInt256) (recipient : AccountAddress) :
    (swapEmittedState evm amount0In amount1In amount0Out amount1Out recipient).accountMap =
      evm.accountMap := rfl

@[simp] theorem swapEmittedState_executionEnv (evm : EVM.State)
    (amount0In amount1In amount0Out amount1Out : UInt256) (recipient : AccountAddress) :
    (swapEmittedState evm amount0In amount1In amount0Out amount1Out recipient).executionEnv =
      evm.executionEnv := rfl

theorem swapEmittedState_logSeries (evm : EVM.State)
    (amount0In amount1In amount0Out amount1Out : UInt256) (recipient : AccountAddress) :
    (swapEmittedState evm amount0In amount1In amount0Out amount1Out recipient).substate.logSeries =
      evm.substate.logSeries.push (swapEventLog evm.executionEnv.codeOwner
        (UInt256.ofNat evm.executionEnv.source.val) amount0In amount1In amount0Out amount1Out
        (UInt256.ofNat recipient.val)) := rfl

theorem execStmt_emitSwap {evm : EVM.State} {locals : Store}
    {amount0In amount1In amount0Out amount1Out : UInt256} {recipient : AccountAddress}
    (hin0 : locals.get? "amount0In" = some (uniswapUint256Value amount0In))
    (hin1 : locals.get? "amount1In" = some (uniswapUint256Value amount1In))
    (hout0 : locals.get? "amount0Out" = some (uniswapUint256Value amount0Out))
    (hout1 : locals.get? "amount1Out" = some (uniswapUint256Value amount1Out))
    (hto : locals.get? "to" = some (.address recipient))
    (hperm : evm.executionEnv.perm = true) :
    ExecStmt fork config { contract := contract, locals := locals } evm
      (.emit "Swap" [sender, .var "amount0In", .var "amount1In", .var "amount0Out",
        .var "amount1Out", .var "to"])
      (.ok { contract := contract, locals := locals }
        (swapEmittedState evm amount0In amount1In amount0Out amount1Out recipient)) :=
  ExecStmt.emit hperm
    (by
      simp only [evalExprs?, sender, evalExpr?, envValue, EvalResult.ofOption, hin0, hin1, hout0,
        hout1, hto, EvalResult.bind, bind, pure])
    (emitLog?_swap _ _ _ _ _ _ _)

theorem uniswapSwapBodyReturns_afterUpdate (evm evmU evmR : EVM.State) (I : ExecutionEnv)
    (locals : Store) (amount0In amount1In amount0Out amount1Out : UInt256)
    (recipient : AccountAddress)
    (hprefix : ExecBlock fork config { contract := contract, locals := swapStore I } evm swapInvariantPrefix
      (.ok { contract := contract, locals := locals } evmU))
    (hupdate : ExecStmt fork config { contract := contract, locals := locals } evmU
      (.internalCall "_update" [.var "balance0", .var "balance1", .var "_reserve0", .var "_reserve1"]
        "_updateResult")
      (.ok (resumeAfterInternalCall { contract := contract, locals := locals } "_updateResult" none) evmR))
    (hu : locals.get? "unlocked" = none)
    (hin0 : locals.get? "amount0In" = some (uniswapUint256Value amount0In))
    (hin1 : locals.get? "amount1In" = some (uniswapUint256Value amount1In))
    (hout0 : locals.get? "amount0Out" = some (uniswapUint256Value amount0Out))
    (hout1 : locals.get? "amount1Out" = some (uniswapUint256Value amount1Out))
    (hto : locals.get? "to" = some (.address recipient))
    (hperm : evmR.executionEnv.perm = true) :
    ExecTransitionBody fork config contract evm (swapStore I) swapTransition.body
      (.returned (resumeAfterInternalCall { contract := contract, locals := locals } "_updateResult" none)
        (uniswapLockExitedState
          (swapEmittedState evmR amount0In amount1In amount0Out amount1Out recipient)) none) := by
  have hemit := execStmt_emitSwap (fork := fork) (evm := evmR)
    (locals := locals.insert "_updateResult" .unit)
    ((store_get_ne _ _ (by decide)).trans hin0) ((store_get_ne _ _ (by decide)).trans hin1)
    ((store_get_ne _ _ (by decide)).trans hout0) ((store_get_ne _ _ (by decide)).trans hout1)
    ((store_get_ne _ _ (by decide)).trans hto) hperm
  have htail := uniswapLockExitSuffix (fork := fork) (hperm := hperm)
    (swapEmittedState evmR amount0In amount1In amount0Out amount1Out recipient)
    (locals.insert "_updateResult" .unit)
    (by rw [store_get_ne _ _ (by decide)]; exact hu)
  apply ExecFuncBody.execBlockOK
  simpa only [swapTransition, swapInvariantPrefix, swapAdjustmentPrefix, swapInputGuardPrefix,
    swapInputsPrefix, swapBalancesPrefix, swapCallbackPrefix, swapTransferPrefix, swapRecipientGuardPrefix,
    swapTokenPrefix, swapReserveGuardPrefix, swapReservePrefix, swapOutputPrefix, swapOutputRequireStmt,
    swapOutputRequireExpr, swapReserveRequireStmt, swapReserveRequireExpr, swapRecipientRequireStmt,
    swapRecipientRequireExpr, swapFirstTransferStmt, swapSecondTransferStmt, swapCallbackStmt,
    swapCallbackCondition, swapCallbackBody, swapBalanceStmts, swapInputStmts, swapInputExpr,
    swapInputRequireStmt, swapInputRequireExpr, swapAdjustmentStmts, swapAdjustedExpr,
    swapInvariantStmt, swapInvariantExpr, updateReservesStmtsWith,
    List.append_assoc, List.cons_append, List.nil_append] using
    execBlock_append hprefix (ExecBlock.consNormal hupdate (ExecBlock.consNormal hemit htail))

end UniswapV2Pair
