import Examples.OpenZeppelinBench.Pausable.Spec
import Reasoning.ABI

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory

namespace OpenZeppelinBench.Pausable

/-! ## PausableBench events -/

/-- `keccak("Paused(address)")`. -/
def pausedTopic : UInt256 :=
  ⟨0x62e78cea01bee320cd4e420270b5ea74000d11b0c9f74754ebdbfc544b05a258⟩

/-- `keccak("Unpaused(address)")`. -/
def unpausedTopic : UInt256 :=
  ⟨0x5db9ee0a495bf2e6ff9c91a7834c1ba4fdd244a5e8aa4e537bd38aeae4b073aa⟩

theorem pausedEventTopic :
    eventSignatureTopic ⟨"Paused", [.elem .address]⟩ = pausedTopic := by
  event_topic

theorem unpausedEventTopic :
    eventSignatureTopic ⟨"Unpaused", [.elem .address]⟩ = unpausedTopic := by
  event_topic

/-- The log of `Paused(account)` emitted by `emitter`. -/
def pausedEventLog (emitter : AccountAddress) (account : UInt256) : LogEntry :=
  ⟨emitter, #[pausedTopic], UInt256.toByteArray account⟩

/-- The log of `Unpaused(account)` emitted by `emitter`. -/
def unpausedEventLog (emitter : AccountAddress) (account : UInt256) : LogEntry :=
  ⟨emitter, #[unpausedTopic], UInt256.toByteArray account⟩

theorem emitLog?_paused (emitter a : AccountAddress) :
    emitLog? contract emitter "Paused" [.address a] =
      some (pausedEventLog emitter (UInt256.ofNat a.val)) :=
  emitLog?_words emitter [(.address, false, .address a, UInt256.ofNat a.val)] pausedEventTopic
    (encodeABIValue_address a)

theorem emitLog?_unpaused (emitter a : AccountAddress) :
    emitLog? contract emitter "Unpaused" [.address a] =
      some (unpausedEventLog emitter (UInt256.ofNat a.val)) :=
  emitLog?_words emitter [(.address, false, .address a, UInt256.ofNat a.val)] unpausedEventTopic
    (encodeABIValue_address a)

end OpenZeppelinBench.Pausable
