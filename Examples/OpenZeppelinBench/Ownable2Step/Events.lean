import Examples.OpenZeppelinBench.Ownable2Step.Spec
import Reasoning.Solc

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace OpenZeppelinBench.Ownable2Step

/-! ## Ownable2StepBench events -/

/-- `keccak("OwnershipTransferred(address,address)")`. -/
def ownershipTransferredTopic : UInt256 :=
  ⟨0x8be0079c531659141344cd1fd0a4f28419497f9722a3daafe3b4186f6b6457e0⟩

/-- `keccak("OwnershipTransferStarted(address,address)")`. -/
def ownershipTransferStartedTopic : UInt256 :=
  ⟨0x38d16b8cac22d99fc7c124b9cd0de2d3fa1faef420bfe791d8c362d765e22700⟩

theorem ownershipTransferredEventTopic :
    eventSignatureTopic ⟨"OwnershipTransferred", [.elem .address, .elem .address]⟩ =
      ownershipTransferredTopic := by
  event_topic

theorem ownershipTransferStartedEventTopic :
    eventSignatureTopic ⟨"OwnershipTransferStarted", [.elem .address, .elem .address]⟩ =
      ownershipTransferStartedTopic := by
  event_topic

/-- The log of `OwnershipTransferred(previousOwner, newOwner)` emitted by `emitter`. -/
def ownershipTransferredLog (emitter : AccountAddress) (previousOwner newOwner : UInt256) :
    LogEntry :=
  ⟨emitter, #[ownershipTransferredTopic, previousOwner, newOwner], ByteArray.empty⟩

/-- The log of `OwnershipTransferStarted(previousOwner, newOwner)` emitted by `emitter`. -/
def ownershipTransferStartedLog (emitter : AccountAddress) (previousOwner newOwner : UInt256) :
    LogEntry :=
  ⟨emitter, #[ownershipTransferStartedTopic, previousOwner, newOwner], ByteArray.empty⟩

theorem emitLog?_ownershipTransferred (emitter a b : AccountAddress) :
    emitLog? contract emitter "OwnershipTransferred" [.address a, .address b] =
      some (ownershipTransferredLog emitter (UInt256.ofNat a.val) (UInt256.ofNat b.val)) :=
  emitLog?_words emitter
    [(.address, true, .address a, UInt256.ofNat a.val),
      (.address, true, .address b, UInt256.ofNat b.val)]
    ownershipTransferredEventTopic ⟨encodeABIValue_address a, encodeABIValue_address b⟩

theorem emitLog?_ownershipTransferStarted (emitter a b : AccountAddress) :
    emitLog? contract emitter "OwnershipTransferStarted" [.address a, .address b] =
      some (ownershipTransferStartedLog emitter (UInt256.ofNat a.val) (UInt256.ofNat b.val)) :=
  emitLog?_words emitter
    [(.address, true, .address a, UInt256.ofNat a.val),
      (.address, true, .address b, UInt256.ofNat b.val)]
    ownershipTransferStartedEventTopic ⟨encodeABIValue_address a, encodeABIValue_address b⟩

theorem ownershipTransferredLog_eq_logEntry (ee : ExecutionEnv) (previousOwner newOwner : UInt256)
    (mem : ByteArray) (a : UInt256) :
    ownershipTransferredLog ee.codeOwner previousOwner newOwner =
      logEntry ee #[ownershipTransferredTopic, previousOwner, newOwner] mem a ⟨0⟩ :=
  (logEntry_words [] trivial).symm

theorem ownershipTransferStartedLog_eq_logEntry (ee : ExecutionEnv)
    (previousOwner newOwner : UInt256) (mem : ByteArray) (a : UInt256) :
    ownershipTransferStartedLog ee.codeOwner previousOwner newOwner =
      logEntry ee #[ownershipTransferStartedTopic, previousOwner, newOwner] mem a ⟨0⟩ :=
  (logEntry_words [] trivial).symm

end OpenZeppelinBench.Ownable2Step
