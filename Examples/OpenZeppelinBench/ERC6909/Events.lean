import Examples.OpenZeppelinBench.ERC6909.Spec
import Reasoning.ABIViews
import Reasoning.Solc

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace OpenZeppelinBench.ERC6909

/-! ## ERC6909Bench events -/

/-- `keccak("Approval(address,address,uint256,uint256)")`. -/
def approvalTopic : UInt256 :=
  ⟨0xb3fd5071835887567a0671151121894ddccc2842f1d10bedad13e0d17cace9a7⟩

/-- `keccak("OperatorSet(address,address,bool)")`. -/
def operatorSetTopic : UInt256 :=
  ⟨0xceb576d9f15e4e200fdb5096d64d5dfd667e16def20c1eefd14256d8e3faa267⟩

/-- `keccak("Transfer(address,address,address,uint256,uint256)")`. -/
def transferTopic : UInt256 :=
  ⟨0x1b3d7edb2e9c0b0e7c525b20aaaef0f5940d2ed71663c7d39266ecafac728859⟩

theorem approvalEventTopic :
    eventSignatureTopic ⟨"Approval", [.elem .address, .elem .address, .elem (.int uint256Int),
      .elem (.int uint256Int)]⟩ = approvalTopic := by
  unfold uint256Int
  event_topic

theorem operatorSetEventTopic :
    eventSignatureTopic ⟨"OperatorSet", [.elem .address, .elem .address, .elem .bool]⟩ =
      operatorSetTopic := by
  event_topic

theorem transferEventTopic :
    eventSignatureTopic ⟨"Transfer", [.elem .address, .elem .address, .elem .address,
      .elem (.int uint256Int), .elem (.int uint256Int)]⟩ = transferTopic := by
  unfold uint256Int
  event_topic

/-- The log of `Approval(owner, spender, id, amount)` emitted by `emitter`. -/
def approvalEventLog (emitter : AccountAddress) (owner spender id amount : UInt256) : LogEntry :=
  ⟨emitter, #[approvalTopic, owner, spender, id], UInt256.toByteArray amount⟩

/-- The log of `OperatorSet(owner, spender, approved)` emitted by `emitter`. -/
def operatorSetEventLog (emitter : AccountAddress) (owner spender approved : UInt256) : LogEntry :=
  ⟨emitter, #[operatorSetTopic, owner, spender], UInt256.toByteArray approved⟩

/-- The log of `Transfer(caller, sender, receiver, id, amount)` emitted by `emitter`. -/
def transferEventLog (emitter : AccountAddress) (caller sender receiver id amount : UInt256) :
    LogEntry :=
  ⟨emitter, #[transferTopic, sender, receiver, id],
    UInt256.toByteArray caller ++ UInt256.toByteArray amount⟩

theorem emitLog?_approval (emitter a b : AccountAddress) (id amount : UInt256) :
    emitLog? contract emitter "Approval"
        [.address a, .address b, .int (Int.ofNat id.toNat), .int (Int.ofNat amount.toNat)] =
      some (approvalEventLog emitter (UInt256.ofNat a.val) (UInt256.ofNat b.val) id amount) :=
  emitLog?_words emitter
    [(.address, true, .address a, UInt256.ofNat a.val),
      (.address, true, .address b, UInt256.ofNat b.val),
      (.int uint256Int, true, .int (Int.ofNat id.toNat), id),
      (.int uint256Int, false, .int (Int.ofNat amount.toNat), amount)]
    approvalEventTopic
    ⟨encodeABIValue_address a, encodeABIValue_address b, encodeABIValue_uint256 id,
      encodeABIValue_uint256 amount⟩

theorem emitLog?_operatorSet (emitter a b : AccountAddress) (approved : Bool) :
    emitLog? contract emitter "OperatorSet" [.address a, .address b, .bool approved] =
      some (operatorSetEventLog emitter (UInt256.ofNat a.val) (UInt256.ofNat b.val)
        approved.toUInt256) :=
  emitLog?_words emitter
    [(.address, true, .address a, UInt256.ofNat a.val),
      (.address, true, .address b, UInt256.ofNat b.val),
      (.bool, false, .bool approved, approved.toUInt256)]
    operatorSetEventTopic
    ⟨encodeABIValue_address a, encodeABIValue_address b, encodeABIValue_bool approved⟩

theorem emitLog?_transfer (emitter a b c : AccountAddress) (id amount : UInt256) :
    emitLog? contract emitter "Transfer"
        [.address a, .address b, .address c, .int (Int.ofNat id.toNat),
          .int (Int.ofNat amount.toNat)] =
      some (transferEventLog emitter (UInt256.ofNat a.val) (UInt256.ofNat b.val)
        (UInt256.ofNat c.val) id amount) :=
  emitLog?_words emitter
    [(.address, false, .address a, UInt256.ofNat a.val),
      (.address, true, .address b, UInt256.ofNat b.val),
      (.address, true, .address c, UInt256.ofNat c.val),
      (.int uint256Int, true, .int (Int.ofNat id.toNat), id),
      (.int uint256Int, false, .int (Int.ofNat amount.toNat), amount)]
    transferEventTopic
    ⟨encodeABIValue_address a, encodeABIValue_address b, encodeABIValue_address c,
      encodeABIValue_uint256 id, encodeABIValue_uint256 amount⟩

theorem approvalEventLog_eq_logEntry (ee : ExecutionEnv) (owner spender id : UInt256)
    {amount : UInt256} {mem : ByteArray} {a : UInt256}
    (hread : mem.readWithPadding a.toNat 32 = UInt256.toByteArray amount) :
    approvalEventLog ee.codeOwner owner spender id amount =
      logEntry ee #[approvalTopic, owner, spender, id] mem a ⟨32⟩ :=
  (logEntry_words [amount] ⟨hread, trivial⟩).symm

theorem operatorSetEventLog_eq_logEntry (ee : ExecutionEnv) (owner spender : UInt256)
    {approved : UInt256} {mem : ByteArray} {a : UInt256}
    (hread : mem.readWithPadding a.toNat 32 = UInt256.toByteArray approved) :
    operatorSetEventLog ee.codeOwner owner spender approved =
      logEntry ee #[operatorSetTopic, owner, spender] mem a ⟨32⟩ :=
  (logEntry_words [approved] ⟨hread, trivial⟩).symm

theorem transferEventLog_eq_logEntry (ee : ExecutionEnv) (sender receiver id : UInt256)
    {caller amount : UInt256} {mem : ByteArray} {a : UInt256}
    (hcaller : mem.readWithPadding a.toNat 32 = UInt256.toByteArray caller)
    (hamount : mem.readWithPadding (a.toNat + 32) 32 = UInt256.toByteArray amount) :
    transferEventLog ee.codeOwner caller sender receiver id amount =
      logEntry ee #[transferTopic, sender, receiver, id] mem a ⟨64⟩ :=
  (logEntry_words [caller, amount] ⟨hcaller, hamount, trivial⟩).symm

end OpenZeppelinBench.ERC6909
