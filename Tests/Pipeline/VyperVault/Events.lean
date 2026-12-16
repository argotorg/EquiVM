import Tests.Pipeline.VyperVault.Common

/-! The logs of the `Deposited` and `Withdrawn` events. -/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace Tests.Pipeline.VyperVault

/-- `keccak("Deposited(address,uint256)")`. -/
def depositedTopic : UInt256 :=
  ⟨0x2da466a7b24304f47e87fa2e1e5a81b9831ce54fec19055ce277ca2f39ba42c4⟩

/-- `keccak("Withdrawn(address,uint256)")`. -/
def withdrawnTopic : UInt256 :=
  ⟨0x7084f5476618d8e60b11ef0d7d3f06914655adb8793e28ff7f018d4c76d505d5⟩

theorem depositedEventTopic :
    eventSignatureTopic ⟨"Deposited", [.elem .address, .elem (.int (.uint ⟨256, by decide⟩))]⟩ =
      depositedTopic := by
  event_topic

theorem withdrawnEventTopic :
    eventSignatureTopic ⟨"Withdrawn", [.elem .address, .elem (.int (.uint ⟨256, by decide⟩))]⟩ =
      withdrawnTopic := by
  event_topic

/-- The log of `Deposited(account, amount)` emitted by `emitter`, where `account` is the word of
    the address. -/
def depositedLog (emitter : AccountAddress) (account amount : UInt256) : LogEntry :=
  ⟨emitter, #[depositedTopic, account], UInt256.toByteArray amount⟩

/-- The log of `Withdrawn(account, amount)` emitted by `emitter`, where `account` is the word of
    the address. -/
def withdrawnLog (emitter : AccountAddress) (account amount : UInt256) : LogEntry :=
  ⟨emitter, #[withdrawnTopic, account], UInt256.toByteArray amount⟩

theorem emitLog?_deposited (emitter a : AccountAddress) (amount : UInt256) :
    emitLog? contract emitter "Deposited" [.address a, uint256Value amount] =
      some (depositedLog emitter (UInt256.ofNat a.val) amount) :=
  emitLog?_words emitter
    [(.address, true, .address a, UInt256.ofNat a.val),
      (.int (.uint ⟨256, by decide⟩), false, uint256Value amount, amount)]
    depositedEventTopic ⟨encodeABIValue_address a, encodeABIValue_uint256 amount⟩

theorem emitLog?_withdrawn (emitter a : AccountAddress) (amount : UInt256) :
    emitLog? contract emitter "Withdrawn" [.address a, uint256Value amount] =
      some (withdrawnLog emitter (UInt256.ofNat a.val) amount) :=
  emitLog?_words emitter
    [(.address, true, .address a, UInt256.ofNat a.val),
      (.int (.uint ⟨256, by decide⟩), false, uint256Value amount, amount)]
    withdrawnEventTopic ⟨encodeABIValue_address a, encodeABIValue_uint256 amount⟩

/-- The `LOG2` at pc 408 logs `Deposited`, with `amount` written at offset 128. -/
theorem depositedLog_eq_logEntry (ee : ExecutionEnv) (account amount : UInt256) (mem : ByteArray) :
    depositedLog ee.codeOwner account amount =
      logEntry ee #[UInt256.ofNat 20644549604082266639320257001935285394590065917650136896563126397825491550916, account]
        ((UInt256.toByteArray amount).write 0 mem (UInt256.ofNat 128).toNat 32)
        (UInt256.ofNat 128) (UInt256.ofNat 32) :=
  (logEntry_words [amount] ⟨toByteArray_write_read_back_of_gap _ _ _
    ((Nat.sub_le _ _).trans_lt (by rw [ulit_toNat' 128 (by decide)]; exact lt_usize _ (by decide))), trivial⟩).symm

/-- The `LOG2` at pc 922 logs `Withdrawn`, with `amount` written at offset 64. -/
theorem withdrawnLog_eq_logEntry (ee : ExecutionEnv) (account amount : UInt256) (mem : ByteArray) :
    withdrawnLog ee.codeOwner account amount =
      logEntry ee #[UInt256.ofNat 50893955706639834605299804440155310915055312867673792774376955235295819007445, account]
        ((UInt256.toByteArray amount).write 0 mem (UInt256.ofNat 64).toNat 32)
        (UInt256.ofNat 64) (UInt256.ofNat 32) :=
  (logEntry_words [amount] ⟨toByteArray_write_read_back_of_gap _ _ _
    ((Nat.sub_le _ _).trans_lt (by rw [ulit_toNat' 64 (by decide)]; exact lt_usize _ (by decide))), trivial⟩).symm

end Tests.Pipeline.VyperVault
