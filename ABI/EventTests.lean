import ABI.Event

/-! Regression tests for the ABI encoding of events (`ABI.encodeEvent?`). -/

namespace ABI.EventTests

private def uint256 : ABIType := .elem (.int (.uint ⟨256, by decide⟩))
private def uint8 : ABIType := .elem (.int (.uint ⟨8, by decide⟩))
private def int8 : ABIType := .elem (.int (.sint ⟨8, by decide⟩))
private def address : ABIType := .elem .address
private def bytes2 : ABIType := .elem (.bytes ⟨1, by decide⟩)

private def word (n : Nat) : List UInt8 := (EVM.word n).toBytesBE
private def alice : Stele.Value := .address (EVM.address 0xa11ce)
private def bob : Stele.Value := .address (EVM.address 0xb0b)

private def topics? (r : Option (Array EVM.Word × EVM.Bytes)) : Option (List EVM.Word) :=
  r.map (·.1.toList)

private def data? (r : Option (Array EVM.Word × EVM.Bytes)) : Option (List UInt8) :=
  r.map (·.2.toList)

/-! ERC20 `Transfer(address indexed from, address indexed to, uint256 value)`. -/

private def transfer : List (ABIType × Bool) := [(address, true), (address, true), (uint256, false)]

#guard topics? (encodeEvent? "Transfer" transfer false [alice, bob, .int 1000]) =
  some [EVM.word 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef,
        EVM.word 0xa11ce, EVM.word 0xb0b]
#guard data? (encodeEvent? "Transfer" transfer false [alice, bob, .int 1000]) = some (word 1000)

-- `Approval(address indexed owner, address indexed spender, uint256 value)`.
#guard eventSignatureTopic ⟨"Approval", [address, address, uint256]⟩ =
  EVM.word 0x8c5be1e5ebec7d5bd14f71427d1e84f3dd0314c0f7b2291e5b200ac8c7c3b925

-- An anonymous event has no signature topic.
#guard topics? (encodeEvent? "Transfer" transfer true [alice, bob, .int 1000]) =
  some [EVM.word 0xa11ce, EVM.word 0xb0b]

-- One value per parameter, each encodable at its type.
#guard encodeEvent? "Transfer" transfer false [alice, bob] |>.isNone
#guard encodeEvent? "Transfer" transfer false [alice, bob, .int (-1)] |>.isNone
#guard encodeEvent? "Transfer" transfer false [alice, .int 1, .int 1000] |>.isNone

-- At most four topics.
#guard encodeEvent? "E" [(uint256, true), (uint256, true), (uint256, true)] false
  [.int 1, .int 2, .int 3] |>.isSome
#guard encodeEvent? "E" [(uint256, true), (uint256, true), (uint256, true), (uint256, true)]
  false [.int 1, .int 2, .int 3, .int 4] |>.isNone
#guard encodeEvent? "E" [(uint256, true), (uint256, true), (uint256, true), (uint256, true)]
  true [.int 1, .int 2, .int 3, .int 4] |>.isSome

/-! Value types are their ABI words: sign-extended or right-aligned. -/

#guard indexedTopic? int8 (.int (-1)) = some (EVM.word (2 ^ 256 - 1))
#guard indexedTopic? bytes2 (.fixedBytes ⟨1, by decide⟩ [0xab, 0xcd]) =
  some (EVM.word (0xabcd * 2 ^ 240))

/-! Other types are the hash of their in-place encoding. -/

-- `bytes` and `string`: their contents, without length or padding. keccak256("abc"):
#guard indexedTopic? .string (.bytes "abc".toUTF8) =
  some (EVM.word 0x4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45)
#guard encodeIndexed? .bytes (.bytes ⟨#[1, 2, 3]⟩) = some [1, 2, 3]

-- Arrays: each element padded to a word, without a length.
#guard encodeIndexed? (.dynamicArray uint8) (.array [.int 1, .int 2]) = some (word 1 ++ word 2)
#guard encodeIndexed? (.array uint8 2) (.array [.int 1]) = none
#guard encodeIndexed? (.dynamicArray .string) (.array [.bytes "ab".toUTF8, .bytes ByteArray.empty]) =
  some ([0x61, 0x62] ++ List.replicate 30 0)

-- Tuples: each field padded to a word, without offsets.
#guard encodeIndexed? (.tuple [uint8, .bytes]) (.tuple [.int 7, .bytes ⟨#[0xff]⟩]) =
  some (word 7 ++ [0xff] ++ List.replicate 31 0)
#guard indexedTopic? (.tuple [uint8, uint8]) (.tuple [.int 7, .int 8]) =
  some (wordOfByteArray (Ethereum.KEC ⟨(word 7 ++ word 8).toArray⟩))

/-! The data is the ABI encoding of the arguments that are not indexed. -/

#guard data? (encodeEvent? "Log" [(uint256, true), (.string, false), (uint8, false)] false
    [.int 1, .bytes "hi".toUTF8, .int 9]) =
  some (word 64 ++ word 9 ++ word 2 ++ [0x68, 0x69] ++ List.replicate 30 0)

end ABI.EventTests
