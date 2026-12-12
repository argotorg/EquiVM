import Ethereum.State.Substate

/-! Observations of non-anonymous ABI events in EVM logs. -/

namespace ABI.Event

open Ethereum

set_option autoImplicit false

variable {α : Type} (emitter : AccountAddress) (topic : UInt256)
    (read : List UInt256 → ByteArray → Option α)

/-- Keep events in emission order, including duplicates. The reader sees the indexed words
after the signature and the untouched data. It can reject an unexpected topic count. -/
def collect (logs : List LogEntry) : List α :=
  logs.filterMap fun entry =>
    match entry.topics.toList with
    | signature :: words =>
      if entry.address = emitter ∧ signature = topic then read words entry.data else none
    | [] => none

theorem mem_collect (logs : List LogEntry) (value : α) :
    value ∈ collect emitter topic read logs ↔
      ∃ entry ∈ logs, entry.address = emitter ∧
        ∃ words, entry.topics.toList = topic :: words ∧ read words entry.data = some value := by
  rw [collect, List.mem_filterMap]
  apply exists_congr
  intro entry
  apply and_congr_right
  intro _
  cases entry.topics.toList <;> simp [and_assoc]

theorem collect_append (first second : List LogEntry) :
    collect emitter topic read (first ++ second) =
      collect emitter topic read first ++ collect emitter topic read second :=
  List.filterMap_append

end ABI.Event
