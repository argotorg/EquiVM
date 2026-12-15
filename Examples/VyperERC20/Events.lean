import Examples.ERC20.Events
import Examples.VyperERC20.Spec

/-! The logs of the `Transfer` and `Approval` events, which the contract shares with the Solidity
ERC20. -/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace VyperERC20

theorem emitLog?_transfer (emitter a b : AccountAddress) (v : UInt256) :
    emitLog? erc20Contract emitter "Transfer" [.address a, .address b, .int (Int.ofNat v.toNat)] =
      some (ERC20.transferEventLog emitter (UInt256.ofNat a.val) (UInt256.ofNat b.val) v) :=
  ERC20.emitLog?_transfer emitter a b v

theorem emitLog?_approval (emitter a b : AccountAddress) (v : UInt256) :
    emitLog? erc20Contract emitter "Approval" [.address a, .address b, .int (Int.ofNat v.toNat)] =
      some (ERC20.approvalEventLog emitter (UInt256.ofNat a.val) (UInt256.ofNat b.val) v) :=
  ERC20.emitLog?_approval emitter a b v

/-- `LOG3` writes the `Transfer` log from the `value` word at `off`. -/
theorem transferEventLog_eq_logEntry (ee : ExecutionEnv) (src dst value off : UInt256)
    {mem : ByteArray} (hmem : mem.readWithPadding off.toNat 32 = UInt256.toByteArray value) :
    ERC20.transferEventLog ee.codeOwner src dst value =
      logEntry ee #[ERC20.transferTransferTopic, src, dst] mem off ⟨32⟩ :=
  (logEntry_words [value] ⟨hmem, trivial⟩).symm

/-- `LOG3` writes the `Approval` log from the `value` word at `off`. -/
theorem approvalEventLog_eq_logEntry (ee : ExecutionEnv) (holder spender value off : UInt256)
    {mem : ByteArray} (hmem : mem.readWithPadding off.toNat 32 = UInt256.toByteArray value) :
    ERC20.approvalEventLog ee.codeOwner holder spender value =
      logEntry ee #[ERC20.approveApprovalTopic, holder, spender] mem off ⟨32⟩ :=
  (logEntry_words [value] ⟨hmem, trivial⟩).symm

end VyperERC20
