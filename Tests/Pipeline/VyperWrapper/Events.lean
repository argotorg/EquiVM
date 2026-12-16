import Tests.Pipeline.VyperWrapper.Common

/-! The logs of the `Wrapped` and `Unwrapped` events. -/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace Tests.Pipeline.VyperWrapper

/-- `keccak("Wrapped(address,uint256)")`. -/
def wrappedTopic : UInt256 :=
  ⟨0x4700c1726b4198077cd40320a32c45265a1910521eb0ef713dd1d8412413d7fc⟩

/-- `keccak("Unwrapped(address,uint256)")`. -/
def unwrappedTopic : UInt256 :=
  ⟨0x95ae649bfaaef9def56a52f4fb2d9e8fa5496bb7082930e442c74cc76b03dcb3⟩

theorem wrappedEventTopic :
    eventSignatureTopic ⟨"Wrapped", [.elem .address, .elem (.int (.uint ⟨256, by decide⟩))]⟩ =
      wrappedTopic := by
  event_topic

theorem unwrappedEventTopic :
    eventSignatureTopic ⟨"Unwrapped", [.elem .address, .elem (.int (.uint ⟨256, by decide⟩))]⟩ =
      unwrappedTopic := by
  event_topic

/-- The log of `Wrapped(account, amount)` emitted by `emitter`, where `account` is the word of the
    address. -/
def wrappedLog (emitter : AccountAddress) (account amount : UInt256) : LogEntry :=
  ⟨emitter, #[wrappedTopic, account], UInt256.toByteArray amount⟩

/-- The log of `Unwrapped(account, amount)` emitted by `emitter`, where `account` is the word of
    the address. -/
def unwrappedLog (emitter : AccountAddress) (account amount : UInt256) : LogEntry :=
  ⟨emitter, #[unwrappedTopic, account], UInt256.toByteArray amount⟩

theorem emitLog?_wrapped (emitter a : AccountAddress) (amount : UInt256) :
    emitLog? contract emitter "Wrapped" [.address a, uint256Value amount] =
      some (wrappedLog emitter (UInt256.ofNat a.val) amount) :=
  emitLog?_words emitter
    [(.address, true, .address a, UInt256.ofNat a.val),
      (.int (.uint ⟨256, by decide⟩), false, uint256Value amount, amount)]
    wrappedEventTopic ⟨encodeABIValue_address a, encodeABIValue_uint256 amount⟩

theorem emitLog?_unwrapped (emitter a : AccountAddress) (amount : UInt256) :
    emitLog? contract emitter "Unwrapped" [.address a, uint256Value amount] =
      some (unwrappedLog emitter (UInt256.ofNat a.val) amount) :=
  emitLog?_words emitter
    [(.address, true, .address a, UInt256.ofNat a.val),
      (.int (.uint ⟨256, by decide⟩), false, uint256Value amount, amount)]
    unwrappedEventTopic ⟨encodeABIValue_address a, encodeABIValue_uint256 amount⟩

/-- The `LOG2` at pc 846 logs `Wrapped`, with `amount` written at offset 160. -/
theorem wrappedLog_eq_logEntry (ee : ExecutionEnv) (account amount : UInt256) (mem : ByteArray) :
    wrappedLog ee.codeOwner account amount =
      logEntry ee #[UInt256.ofNat 32115547371186163167665232851642580405598206436585934868468754706858941601788, account]
        ((UInt256.toByteArray amount).write 0 mem (UInt256.ofNat 160).toNat 32)
        (UInt256.ofNat 160) (UInt256.ofNat 32) :=
  (logEntry_words [amount] ⟨toByteArray_write_read_back_of_gap _ _ _
    ((Nat.sub_le _ _).trans_lt (by rw [ulit_toNat' 160 (by decide)]; exact lt_usize _ (by decide))), trivial⟩).symm

/-- The `LOG2` at pc 1435 logs `Unwrapped`, with `amount` written at offset 160. -/
theorem unwrappedLog_eq_logEntry (ee : ExecutionEnv) (account amount : UInt256) (mem : ByteArray) :
    unwrappedLog ee.codeOwner account amount =
      logEntry ee #[UInt256.ofNat 67702740208004597098190646505210970707668317710481605226116601562998497336499, account]
        ((UInt256.toByteArray amount).write 0 mem (UInt256.ofNat 160).toNat 32)
        (UInt256.ofNat 160) (UInt256.ofNat 32) :=
  (logEntry_words [amount] ⟨toByteArray_write_read_back_of_gap _ _ _
    ((Nat.sub_le _ _).trans_lt (by rw [ulit_toNat' 160 (by decide)]; exact lt_usize _ (by decide))), trivial⟩).symm

end Tests.Pipeline.VyperWrapper
