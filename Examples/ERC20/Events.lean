import Examples.ERC20.Common

/-! The logs of the `Transfer` and `Approval` events. -/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory

namespace ERC20

/-- `keccak("Transfer(address,address,uint256)")`. -/
def transferTransferTopic : UInt256 :=
  ⟨0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef⟩

/-- `keccak("Approval(address,address,uint256)")`. -/
def approveApprovalTopic : UInt256 :=
  ⟨0x8c5be1e5ebec7d5bd14f71427d1e84f3dd0314c0f7b2291e5b200ac8c7c3b925⟩

theorem transferEventTopic :
    eventSignatureTopic ⟨"Transfer", [.elem .address, .elem .address, .elem (.int uint256Int)]⟩ =
      transferTransferTopic := by
  unfold uint256Int
  event_topic

theorem approvalEventTopic :
    eventSignatureTopic ⟨"Approval", [.elem .address, .elem .address, .elem (.int uint256Int)]⟩ =
      approveApprovalTopic := by
  unfold uint256Int
  event_topic

/-- The log of `Transfer(from, to, value)` emitted by `emitter`, where `src` and `dst` are the words
    of `from` and `to`. -/
def transferEventLog (emitter : AccountAddress) (src dst value : UInt256) : LogEntry :=
  ⟨emitter, #[transferTransferTopic, src, dst], UInt256.toByteArray value⟩

/-- The log of `Approval(owner, spender, value)` emitted by `emitter`, where `holder` and `spender`
    are the words of `owner` and `spender`. -/
def approvalEventLog (emitter : AccountAddress) (holder spender value : UInt256) : LogEntry :=
  ⟨emitter, #[approveApprovalTopic, holder, spender], UInt256.toByteArray value⟩

theorem emitLog?_transfer (emitter a b : AccountAddress) (v : UInt256) :
    emitLog? erc20Contract emitter "Transfer" [.address a, .address b, .int (Int.ofNat v.toNat)] =
      some (transferEventLog emitter (UInt256.ofNat a.val) (UInt256.ofNat b.val) v) :=
  emitLog?_words emitter
    [(.address, true, .address a, UInt256.ofNat a.val),
      (.address, true, .address b, UInt256.ofNat b.val),
      (.int uint256Int, false, .int (Int.ofNat v.toNat), v)]
    transferEventTopic
    ⟨encodeABIValue_address a, encodeABIValue_address b, encodeABIValue_uint256 v⟩

theorem emitLog?_approval (emitter a b : AccountAddress) (v : UInt256) :
    emitLog? erc20Contract emitter "Approval" [.address a, .address b, .int (Int.ofNat v.toNat)] =
      some (approvalEventLog emitter (UInt256.ofNat a.val) (UInt256.ofNat b.val) v) :=
  emitLog?_words emitter
    [(.address, true, .address a, UInt256.ofNat a.val),
      (.address, true, .address b, UInt256.ofNat b.val),
      (.int uint256Int, false, .int (Int.ofNat v.toNat), v)]
    approvalEventTopic
    ⟨encodeABIValue_address a, encodeABIValue_address b, encodeABIValue_uint256 v⟩

end ERC20
