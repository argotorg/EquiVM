import ABI.Encode
import ABI.Signature

/-!
# ABI encoding of events

The topics and data of the log an event writes (Solidity ABI specification, "Events"; Vyper
follows the same rules). The log's address, the emitting contract, is not part of the encoding.

* The first topic is the Keccak-256 hash of the event's signature, hashed as for a function
  selector but kept whole. An `anonymous` event has no such topic.
* Each `indexed` argument is one more topic. An argument of a value type is its ABI word; any
  other argument is the Keccak-256 hash of its in-place encoding (`encodeIndexed?`), which is not
  its ABI encoding.
* The data is the ABI encoding of the other arguments, as for a function's return values.

A log has at most four topics (`LOG0`–`LOG4`).
-/

namespace ABI

/-- The word with big-endian bytes `bytes`, as `KECCAK256` pushes a hash. -/
def wordOfByteArray (bytes : ByteArray) : EVM.Word :=
  .ofNat (Ethereum.fromByteArrayBigEndian bytes)

/-- The first topic of an event that is not anonymous: the hash of its signature. -/
def eventSignatureTopic (sig : Signature) : EVM.Word :=
  wordOfByteArray (Ethereum.KEC (String.toByteArray (printSignature sig)))

mutual
  /-- The in-place encoding of an indexed argument, which its topic hashes unless the argument has
      a value type. `bytes` and `string` are their contents, without length or padding. Arrays and
      tuples concatenate the encodings of their elements, each padded to a multiple of 32 bytes,
      without length or offsets. A value type is its ABI word. -/
  def encodeIndexed? (ty : ABIType) (value : Stele.Value) : Option (List UInt8) :=
    match ty, value with
    | .elem t, v => encodeABIValue? (.elem t) v
    | .bytes, .bytes b => some b.toList
    | .string, .bytes b => some b.toList
    | .array t n, .array vs => if vs.length = n then encodeIndexedElems? t vs else none
    | .dynamicArray t, .array vs => encodeIndexedElems? t vs
    | .tuple ts, .tuple vs => encodeIndexedFields? ts vs
    | _, _ => none
  termination_by (sizeOf ty, 0)

  def encodeIndexedElems? (ty : ABIType) (values : List Stele.Value) : Option (List UInt8) :=
    match values with
    | [] => some []
    | v :: vs => do
        let b ← encodeIndexed? ty v
        let bs ← encodeIndexedElems? ty vs
        some (padRightToWord b ++ bs)
  termination_by (sizeOf ty, values.length + 1)

  def encodeIndexedFields? (tys : List ABIType) (values : List Stele.Value) :
      Option (List UInt8) :=
    match tys, values with
    | [], [] => some []
    | t :: ts, v :: vs => do
        let b ← encodeIndexed? t v
        let bs ← encodeIndexedFields? ts vs
        some (padRightToWord b ++ bs)
    | _, _ => none
  termination_by (sizeOf tys, 0)
decreasing_by
  all_goals simp_wf
  all_goals omega
end

/-- The topic of an indexed argument: its ABI word if it has a value type, the hash of its
    in-place encoding otherwise. -/
def indexedTopic? (ty : ABIType) (value : Stele.Value) : Option EVM.Word := do
  let bytes ← encodeIndexed? ty value
  match ty with
  | .elem _ => some (wordOfByteArray (ByteArray.mk bytes.toArray))
  | _ => some (wordOfByteArray (Ethereum.KEC (ByteArray.mk bytes.toArray)))

/-- The topics and data of the log of the event `name` emitted with `values`. Each parameter is an
    ABI type and whether it is `indexed`. `none` when there is not one value per parameter, a value
    does not encode at its parameter's type, or there would be more than four topics. -/
def encodeEvent? (name : String) (params : List (ABIType × Bool)) (anonymous : Bool)
    (values : List Stele.Value) : Option (Array EVM.Word × EVM.Bytes) := do
  guard (values.length = params.length)
  let args := params.zip values
  let indexed := args.filter (·.1.2)
  let unindexed := args.filter (!·.1.2)
  let argTopics ← indexed.mapM fun ((ty, _), v) => indexedTopic? ty v
  let topics :=
    if anonymous then argTopics
    else eventSignatureTopic ⟨name, params.map (·.1)⟩ :: argTopics
  guard (topics.length ≤ 4)
  let data ← encodeABIValues? (unindexed.map (·.1.1)) (unindexed.map (·.2))
  some (topics.toArray, ByteArray.mk data.toArray)

end ABI
