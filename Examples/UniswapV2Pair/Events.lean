import Examples.UniswapV2Pair.Spec
import Reasoning.Solc

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace UniswapV2Pair

/-! # UniswapV2Pair events -/

/-! ## Topics -/

/-- `keccak("Transfer(address,address,uint256)")`. -/
def uniswapTransferTopic : UInt256 :=
  ⟨0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef⟩

/-- `keccak("Approval(address,address,uint256)")`. -/
def uniswapApprovalTopic : UInt256 :=
  ⟨0x8c5be1e5ebec7d5bd14f71427d1e84f3dd0314c0f7b2291e5b200ac8c7c3b925⟩

/-- `keccak("Mint(address,uint256,uint256)")`. -/
abbrev uniswapMintTopic : UInt256 :=
  ⟨0x4c209b5fc8ad50758f13e2e1088ba56a560dff690a1c6fef26394f4c03821c4f⟩

/-- `keccak("Burn(address,uint256,uint256,address)")`. -/
abbrev uniswapBurnTopic : UInt256 :=
  ⟨0xdccd412f0b1252819cb1fd330b93224ca42612892bb3f4f789976e6d81936496⟩

/-- `keccak("Swap(address,uint256,uint256,uint256,uint256,address)")`. -/
abbrev uniswapSwapTopic : UInt256 :=
  ⟨0xd78ad95fa46c994b6551d0da85fc275fe613ce37657fb8d5e3d130840159d822⟩

/-- `keccak("Sync(uint112,uint112)")`. -/
abbrev uniswapSyncTopic : UInt256 :=
  ⟨0x1c411e9a96e071241c2f21f7726b17ae89e3cab4c78be50e062b03a9fffbbad1⟩

theorem transferEventTopic :
    eventSignatureTopic ⟨"Transfer", [.elem .address, .elem .address, .elem (.int uint256Int)]⟩ =
      uniswapTransferTopic := by
  unfold uint256Int
  event_topic

theorem approvalEventTopic :
    eventSignatureTopic ⟨"Approval", [.elem .address, .elem .address, .elem (.int uint256Int)]⟩ =
      uniswapApprovalTopic := by
  unfold uint256Int
  event_topic

theorem mintEventTopic :
    eventSignatureTopic
        ⟨"Mint", [.elem .address, .elem (.int uint256Int), .elem (.int uint256Int)]⟩ =
      uniswapMintTopic := by
  unfold uint256Int
  event_topic

theorem burnEventTopic :
    eventSignatureTopic
        ⟨"Burn", [.elem .address, .elem (.int uint256Int), .elem (.int uint256Int),
          .elem .address]⟩ =
      uniswapBurnTopic := by
  unfold uint256Int
  event_topic

theorem swapEventTopic :
    eventSignatureTopic
        ⟨"Swap", [.elem .address, .elem (.int uint256Int), .elem (.int uint256Int),
          .elem (.int uint256Int), .elem (.int uint256Int), .elem .address]⟩ =
      uniswapSwapTopic := by
  unfold uint256Int
  event_topic

theorem syncEventTopic :
    eventSignatureTopic ⟨"Sync", [.elem (.int uint112Int), .elem (.int uint112Int)]⟩ =
      uniswapSyncTopic := by
  unfold uint112Int
  event_topic

/-! ## Logs

The arguments are the words of the event's arguments. -/

/-- The log of `Transfer(from, to, value)` emitted by `emitter`. -/
def transferEventLog (emitter : AccountAddress) (src dst value : UInt256) : LogEntry :=
  ⟨emitter, #[uniswapTransferTopic, src, dst], UInt256.toByteArray value⟩

/-- The log of `Approval(owner, spender, value)` emitted by `emitter`. -/
def approvalEventLog (emitter : AccountAddress) (holder spender value : UInt256) : LogEntry :=
  ⟨emitter, #[uniswapApprovalTopic, holder, spender], UInt256.toByteArray value⟩

/-- The log of `Mint(sender, amount0, amount1)` emitted by `emitter`. -/
def mintEventLog (emitter : AccountAddress) (sender amount0 amount1 : UInt256) : LogEntry :=
  ⟨emitter, #[uniswapMintTopic, sender], wordsBytes [amount0, amount1]⟩

/-- The log of `Burn(sender, amount0, amount1, to)` emitted by `emitter`. -/
def burnEventLog (emitter : AccountAddress) (sender amount0 amount1 dst : UInt256) : LogEntry :=
  ⟨emitter, #[uniswapBurnTopic, sender, dst], wordsBytes [amount0, amount1]⟩

/-- The log of `Swap(sender, amount0In, amount1In, amount0Out, amount1Out, to)` emitted by
    `emitter`. -/
def swapEventLog (emitter : AccountAddress)
    (sender amount0In amount1In amount0Out amount1Out dst : UInt256) : LogEntry :=
  ⟨emitter, #[uniswapSwapTopic, sender, dst],
    wordsBytes [amount0In, amount1In, amount0Out, amount1Out]⟩

/-- The log of `Sync(reserve0, reserve1)` emitted by `emitter`. -/
def syncEventLog (emitter : AccountAddress) (reserve0 reserve1 : UInt256) : LogEntry :=
  ⟨emitter, #[uniswapSyncTopic], wordsBytes [reserve0, reserve1]⟩

/-! ## The logs of the Stele `emit`s -/

theorem evalExpr_zeroAddr (frame : Frame) (evm : EVM.State) :
    evalExpr? config frame evm zeroAddr = .ok (.address (AccountAddress.ofNat 0)) := by
  simp only [zeroAddr, evalExpr?, castValue?, addrSt, EvalResult.ofOption, EvalResult.bind, bind,
    pure]
  norm_num

theorem emitLog?_transfer (emitter a b : AccountAddress) (v : UInt256) :
    emitLog? contract emitter "Transfer" [.address a, .address b, .int (Int.ofNat v.toNat)] =
      some (transferEventLog emitter (UInt256.ofNat a.val) (UInt256.ofNat b.val) v) :=
  emitLog?_words emitter
    [(.address, true, .address a, UInt256.ofNat a.val),
      (.address, true, .address b, UInt256.ofNat b.val),
      (.int uint256Int, false, .int (Int.ofNat v.toNat), v)]
    transferEventTopic
    ⟨encodeABIValue_address a, encodeABIValue_address b, encodeABIValue_uint256 v⟩

theorem emitLog?_approval (emitter a b : AccountAddress) (v : UInt256) :
    emitLog? contract emitter "Approval" [.address a, .address b, .int (Int.ofNat v.toNat)] =
      some (approvalEventLog emitter (UInt256.ofNat a.val) (UInt256.ofNat b.val) v) :=
  emitLog?_words emitter
    [(.address, true, .address a, UInt256.ofNat a.val),
      (.address, true, .address b, UInt256.ofNat b.val),
      (.int uint256Int, false, .int (Int.ofNat v.toNat), v)]
    approvalEventTopic
    ⟨encodeABIValue_address a, encodeABIValue_address b, encodeABIValue_uint256 v⟩

theorem emitLog?_mint (emitter a : AccountAddress) (amount0 amount1 : UInt256) :
    emitLog? contract emitter "Mint"
        [.address a, .int (Int.ofNat amount0.toNat), .int (Int.ofNat amount1.toNat)] =
      some (mintEventLog emitter (UInt256.ofNat a.val) amount0 amount1) :=
  emitLog?_words emitter
    [(.address, true, .address a, UInt256.ofNat a.val),
      (.int uint256Int, false, .int (Int.ofNat amount0.toNat), amount0),
      (.int uint256Int, false, .int (Int.ofNat amount1.toNat), amount1)]
    mintEventTopic
    ⟨encodeABIValue_address a, encodeABIValue_uint256 amount0, encodeABIValue_uint256 amount1⟩

theorem emitLog?_burn (emitter a b : AccountAddress) (amount0 amount1 : UInt256) :
    emitLog? contract emitter "Burn"
        [.address a, .int (Int.ofNat amount0.toNat), .int (Int.ofNat amount1.toNat),
          .address b] =
      some (burnEventLog emitter (UInt256.ofNat a.val) amount0 amount1 (UInt256.ofNat b.val)) :=
  emitLog?_words emitter
    [(.address, true, .address a, UInt256.ofNat a.val),
      (.int uint256Int, false, .int (Int.ofNat amount0.toNat), amount0),
      (.int uint256Int, false, .int (Int.ofNat amount1.toNat), amount1),
      (.address, true, .address b, UInt256.ofNat b.val)]
    burnEventTopic
    ⟨encodeABIValue_address a, encodeABIValue_uint256 amount0, encodeABIValue_uint256 amount1,
      encodeABIValue_address b⟩

theorem emitLog?_swap (emitter a b : AccountAddress)
    (amount0In amount1In amount0Out amount1Out : UInt256) :
    emitLog? contract emitter "Swap"
        [.address a, .int (Int.ofNat amount0In.toNat), .int (Int.ofNat amount1In.toNat),
          .int (Int.ofNat amount0Out.toNat), .int (Int.ofNat amount1Out.toNat), .address b] =
      some (swapEventLog emitter (UInt256.ofNat a.val) amount0In amount1In amount0Out amount1Out
        (UInt256.ofNat b.val)) :=
  emitLog?_words emitter
    [(.address, true, .address a, UInt256.ofNat a.val),
      (.int uint256Int, false, .int (Int.ofNat amount0In.toNat), amount0In),
      (.int uint256Int, false, .int (Int.ofNat amount1In.toNat), amount1In),
      (.int uint256Int, false, .int (Int.ofNat amount0Out.toNat), amount0Out),
      (.int uint256Int, false, .int (Int.ofNat amount1Out.toNat), amount1Out),
      (.address, true, .address b, UInt256.ofNat b.val)]
    swapEventTopic
    ⟨encodeABIValue_address a, encodeABIValue_uint256 amount0In,
      encodeABIValue_uint256 amount1In, encodeABIValue_uint256 amount0Out,
      encodeABIValue_uint256 amount1Out, encodeABIValue_address b⟩

theorem emitLog?_sync (emitter : AccountAddress) (reserve0 reserve1 : UInt256)
    (h0 : reserve0.toNat < 2 ^ 112) (h1 : reserve1.toNat < 2 ^ 112) :
    emitLog? contract emitter "Sync"
        [.int (Int.ofNat reserve0.toNat), .int (Int.ofNat reserve1.toNat)] =
      some (syncEventLog emitter reserve0 reserve1) :=
  emitLog?_words emitter
    [(.int uint112Int, false, .int (Int.ofNat reserve0.toNat), reserve0),
      (.int uint112Int, false, .int (Int.ofNat reserve1.toNat), reserve1)]
    syncEventTopic
    ⟨encodeABIValue_uint _ reserve0 h0, encodeABIValue_uint _ reserve1 h1⟩

/-! ## The logs of the `LOG` instructions -/

theorem transferEventLog_eq_logEntry (ee : ExecutionEnv) (src dst : UInt256) {value : UInt256}
    {mem : ByteArray} {a : UInt256} (hmem : memWords mem a.toNat [value]) :
    transferEventLog ee.codeOwner src dst value =
      logEntry ee #[uniswapTransferTopic, src, dst] mem a ⟨32⟩ :=
  (logEntry_words _ hmem).symm

theorem approvalEventLog_eq_logEntry (ee : ExecutionEnv) (holder spender : UInt256)
    {value : UInt256} {mem : ByteArray} {a : UInt256} (hmem : memWords mem a.toNat [value]) :
    approvalEventLog ee.codeOwner holder spender value =
      logEntry ee #[uniswapApprovalTopic, holder, spender] mem a ⟨32⟩ :=
  (logEntry_words _ hmem).symm

theorem mintEventLog_eq_logEntry (ee : ExecutionEnv) (sender : UInt256)
    {amount0 amount1 : UInt256} {mem : ByteArray} {a : UInt256}
    (hmem : memWords mem a.toNat [amount0, amount1]) :
    mintEventLog ee.codeOwner sender amount0 amount1 =
      logEntry ee #[uniswapMintTopic, sender] mem a ⟨64⟩ :=
  (logEntry_words _ hmem).symm

theorem burnEventLog_eq_logEntry (ee : ExecutionEnv) (sender dst : UInt256)
    {amount0 amount1 : UInt256} {mem : ByteArray} {a : UInt256}
    (hmem : memWords mem a.toNat [amount0, amount1]) :
    burnEventLog ee.codeOwner sender amount0 amount1 dst =
      logEntry ee #[uniswapBurnTopic, sender, dst] mem a ⟨64⟩ :=
  (logEntry_words _ hmem).symm

theorem swapEventLog_eq_logEntry (ee : ExecutionEnv) (sender dst : UInt256)
    {amount0In amount1In amount0Out amount1Out : UInt256} {mem : ByteArray} {a : UInt256}
    (hmem : memWords mem a.toNat [amount0In, amount1In, amount0Out, amount1Out]) :
    swapEventLog ee.codeOwner sender amount0In amount1In amount0Out amount1Out dst =
      logEntry ee #[uniswapSwapTopic, sender, dst] mem a ⟨128⟩ :=
  (logEntry_words _ hmem).symm

theorem syncEventLog_eq_logEntry (ee : ExecutionEnv) {reserve0 reserve1 : UInt256}
    {mem : ByteArray} {a : UInt256} (hmem : memWords mem a.toNat [reserve0, reserve1]) :
    syncEventLog ee.codeOwner reserve0 reserve1 =
      logEntry ee #[uniswapSyncTopic] mem a ⟨64⟩ :=
  (logEntry_words _ hmem).symm

end UniswapV2Pair
