import Benchmarks.UniswapV3.Pool.OracleInitializeStorage

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
namespace Benchmarks.UniswapV3.Pool

def packedAppend (low field : UInt256) (offset width : Nat) : UInt256 :=
  UInt256.ofNat (low.toNat + 2 ^ offset * (field.toNat % 2 ^ width))

theorem packedAppend_bound (low field : UInt256) (offset width : Nat)
    (hlow : low.toNat < 2 ^ offset) :
    low.toNat + 2 ^ offset * (field.toNat % 2 ^ width) < 2 ^ (offset + width) := by
  rw [Nat.pow_add]
  have hm := Nat.mod_lt field.toNat (by positivity : 0 < 2 ^ width)
  calc
    low.toNat + 2 ^ offset * (field.toNat % 2 ^ width) <
        2 ^ offset + 2 ^ offset * (field.toNat % 2 ^ width) := Nat.add_lt_add_right hlow _
    _ = 2 ^ offset * (field.toNat % 2 ^ width + 1) := by ring
    _ ≤ 2 ^ offset * 2 ^ width := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hm)

theorem packedAppend_toNat (low field : UInt256) (offset width : Nat)
    (hb : offset + width ≤ 256) (hlow : low.toNat < 2 ^ offset) :
    (packedAppend low field offset width).toNat =
      low.toNat + 2 ^ offset * (field.toNat % 2 ^ width) := by
  apply UInt256.toNat_ofNat_of_lt
  exact lt_of_lt_of_le (packedAppend_bound low field offset width hlow)
    (Nat.pow_le_pow_right (by decide) hb)

theorem packedAppend_lt (low field : UInt256) (offset width : Nat)
    (hb : offset + width ≤ 256) (hlow : low.toNat < 2 ^ offset) :
    (packedAppend low field offset width).toNat < 2 ^ (offset + width) := by
  rw [packedAppend_toNat low field offset width hb hlow]
  exact packedAppend_bound low field offset width hlow

end Benchmarks.UniswapV3.Pool
