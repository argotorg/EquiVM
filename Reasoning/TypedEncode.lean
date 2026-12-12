import ABI.TypedEncode
import Reasoning.ABI

namespace ABI.TypedEncode

open Ethereum

theorem addressWord_eq_abi (address : AccountAddress) :
    (ABI.encodeABIValue? (.elem .address) (.address address)).map List.toByteArray =
      some (ABI.TypedEncode.addressWord address) := by
  simp only [ABI.encodeABIValue?, ABI.encodeABIWord?, bind, Option.bind, Option.map]
  exact congrArg some (Reasoning.Theory.word_toBytesBE_toByteArray_eq_toByteArray _)

theorem bytesTail_eq_abi (data : ByteArray) :
    (ABI.encodeABIValue? .bytes (.bytes data)).map List.toByteArray =
      some (ABI.TypedEncode.bytesTail data) := by
  rw [ABI.encodeABIValue?, Option.map_some, List.toByteArray_append,
    Reasoning.Theory.natBytes_toByteArray, Reasoning.Theory.padRightToWord_toByteArray]
  have padding : ABI.paddedSize data.size - data.size = (32 - data.size % 32) % 32 := by
    unfold ABI.paddedSize
    omega
  rw [padding, ABI.TypedEncode.bytesTail, ByteArray.append_assoc, ByteArray.zeroes]

end ABI.TypedEncode
