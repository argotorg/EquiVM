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

private lemma natRepr256 : Nat.repr 256 = "256" := by
  decide +kernel

private lemma transferEventSigStr :
    printSignature ⟨"Transfer", [addr, addr, uint256]⟩ = "Transfer(address,address,uint256)" := by
  simp [printSignature, uint256, addr, abiToSigStr, elemToSigStr, uint256Int, intTypeToSigStr,
    natRepr256]
  decide +kernel

private lemma approvalEventSigStr :
    printSignature ⟨"Approval", [addr, addr, uint256]⟩ = "Approval(address,address,uint256)" := by
  simp [printSignature, uint256, addr, abiToSigStr, elemToSigStr, uint256Int, intTypeToSigStr,
    natRepr256]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem transferEventTopic :
    eventSignatureTopic ⟨"Transfer", [addr, addr, uint256]⟩ = transferTransferTopic := by
  rw [eventSignatureTopic, transferEventSigStr]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem approvalEventTopic :
    eventSignatureTopic ⟨"Approval", [addr, addr, uint256]⟩ = approveApprovalTopic := by
  rw [eventSignatureTopic, approvalEventSigStr]
  decide +kernel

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
      some (transferEventLog emitter (UInt256.ofNat a.val) (UInt256.ofNat b.val) v) := by
  simp [emitLog?, eventDecl?, erc20Contract, erc20Events, encodeEvent?, transferEventTopic]
  simp [transferEventLog, addr, uint256, uint256Int, indexedTopic?_address,
    encodeABIValues?_uint256, toByteArray_eq_toBytesBE]

theorem emitLog?_approval (emitter a b : AccountAddress) (v : UInt256) :
    emitLog? erc20Contract emitter "Approval" [.address a, .address b, .int (Int.ofNat v.toNat)] =
      some (approvalEventLog emitter (UInt256.ofNat a.val) (UInt256.ofNat b.val) v) := by
  simp [emitLog?, eventDecl?, erc20Contract, erc20Events, encodeEvent?, approvalEventTopic]
  simp [approvalEventLog, addr, uint256, uint256Int, indexedTopic?_address,
    encodeABIValues?_uint256, toByteArray_eq_toBytesBE]

end ERC20
