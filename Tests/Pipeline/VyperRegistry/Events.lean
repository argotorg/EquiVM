import Tests.Pipeline.VyperRegistry.Common

/-! The logs of the `Registered` and `OwnershipTransferred` events. -/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace Tests.Pipeline.VyperRegistry

/-- `keccak("Registered(uint256,address,uint256)")`. -/
def registeredTopic : UInt256 :=
  ⟨0x39dd062cc095bf933d83338d8e4591b7eb119264d876f173cacb1cfdf2c9737f⟩

/-- `keccak("OwnershipTransferred(address,address)")`. -/
def ownershipTransferredTopic : UInt256 :=
  ⟨0x8be0079c531659141344cd1fd0a4f28419497f9722a3daafe3b4186f6b6457e0⟩

theorem registeredEventTopic :
    eventSignatureTopic ⟨"Registered", [.elem (.int (.uint ⟨256, by decide⟩)), .elem .address,
      .elem (.int (.uint ⟨256, by decide⟩))]⟩ = registeredTopic := by
  event_topic

theorem ownershipTransferredEventTopic :
    eventSignatureTopic ⟨"OwnershipTransferred", [.elem .address, .elem .address]⟩ =
      ownershipTransferredTopic := by
  event_topic

/-- The log of `Registered(id, account, weight)` emitted by `emitter`, where `account` is the word
    of the address. -/
def registeredLog (emitter : AccountAddress) (id account weight : UInt256) : LogEntry :=
  ⟨emitter, #[registeredTopic, id, account], UInt256.toByteArray weight⟩

/-- The log of `OwnershipTransferred(previous_owner, new_owner)` emitted by `emitter`. -/
def ownershipTransferredLog (emitter : AccountAddress) (previousOwner newOwner : UInt256) :
    LogEntry :=
  ⟨emitter, #[ownershipTransferredTopic, previousOwner, newOwner], ByteArray.empty⟩

theorem emitLog?_registered (emitter a : AccountAddress) (id weight : UInt256) :
    emitLog? contract emitter "Registered" [uint256Value id, .address a, uint256Value weight] =
      some (registeredLog emitter id (UInt256.ofNat a.val) weight) :=
  emitLog?_words emitter
    [(.int (.uint ⟨256, by decide⟩), true, uint256Value id, id),
      (.address, true, .address a, UInt256.ofNat a.val),
      (.int (.uint ⟨256, by decide⟩), false, uint256Value weight, weight)]
    registeredEventTopic
    ⟨encodeABIValue_uint256 id, encodeABIValue_address a, encodeABIValue_uint256 weight⟩

theorem emitLog?_ownershipTransferred (emitter a b : AccountAddress) :
    emitLog? contract emitter "OwnershipTransferred" [.address a, .address b] =
      some (ownershipTransferredLog emitter (UInt256.ofNat a.val) (UInt256.ofNat b.val)) :=
  emitLog?_words emitter
    [(.address, true, .address a, UInt256.ofNat a.val),
      (.address, true, .address b, UInt256.ofNat b.val)]
    ownershipTransferredEventTopic ⟨encodeABIValue_address a, encodeABIValue_address b⟩

/-- The `LOG3` at pc 1055 logs `Registered`, with `weight` written at offset 352. -/
theorem registeredLog_eq_logEntry (ee : ExecutionEnv) (id account weight : UInt256) (mem : ByteArray) :
    registeredLog ee.codeOwner id account weight =
      logEntry ee #[UInt256.ofNat 26172348187559504066660147035819207163357294089524509884755932214346360910719, id, account]
        ((UInt256.toByteArray weight).write 0 mem (UInt256.ofNat 352).toNat 32)
        (UInt256.ofNat 352) (UInt256.ofNat 32) :=
  (logEntry_words [weight] ⟨toByteArray_write_read_back_of_gap _ _ _
    ((Nat.sub_le _ _).trans_lt (by rw [ulit_toNat' 352 (by decide)]; exact lt_usize _ (by decide))), trivial⟩).symm

/-- The `LOG3` at pc 196 logs `OwnershipTransferred`, which has no data. -/
theorem ownershipTransferredLog_eq_logEntry (ee : ExecutionEnv) (previousOwner newOwner : UInt256)
    (mem : ByteArray) (a : UInt256) :
    ownershipTransferredLog ee.codeOwner previousOwner newOwner =
      logEntry ee #[UInt256.ofNat 63267312222310607310220992301550539520881909915348243260808268974908359596000, previousOwner, newOwner]
        mem a ⟨0⟩ :=
  (logEntry_words [] trivial).symm

end Tests.Pipeline.VyperRegistry
