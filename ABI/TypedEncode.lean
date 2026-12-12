import ABI.Encode

/-! Total encoders for Solidity arguments already represented by their native Lean types. -/

namespace ABI.TypedEncode

open Ethereum

/-- The ABI word for an address is its zero-extended 160-bit value. -/
def addressWord (value : AccountAddress) : ByteArray :=
  (UInt256.ofNat value.val).toByteArray

/-- A dynamic bytes tail contains its length, payload and padding. -/
def bytesTail (data : ByteArray) : ByteArray :=
  (UInt256.ofNat data.size).toByteArray ++ data ++ ⟨Array.replicate ((32 - data.size % 32) % 32) 0⟩

end ABI.TypedEncode
