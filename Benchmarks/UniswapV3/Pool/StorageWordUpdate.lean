import Benchmarks.UniswapV3.Pool.PackedPrefix

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
namespace Benchmarks.UniswapV3.Pool

-- GENERALIZES masked packed writes to a storage location of any scalar type.
theorem storageLocStore_masked (s : SlotMap) (loc : StorageLoc)
    (value : Value) (word mask field : UInt256)
    (hv : valueToWord value = some word) (hbit : loc.bitOffset = none)
    (hmask : mask.toNat = (2 ^ (8 * loc.offset.val) - 1) |||
      (2 ^ 256 - 2 ^ (8 * (loc.offset.val + loc.size.val))))
    (hfield : field.toNat = (word.toNat % 2 ^ (8 * loc.size.val)) * 2 ^ (8 * loc.offset.val)) :
    storageLocStore s loc value =
      some (s.store loc.slot
        (UInt256.lor (UInt256.land (s.load loc.slot) mask) field)) := by
  apply storageLocStore_packed_of_toNat s loc value word _ hv hbit
  rw [packedMaskedWord_toNat _ mask field (8 * loc.offset.val) (8 * loc.size.val)
    (word.toNat % 2 ^ (8 * loc.size.val))
    (by have h := loc.hbound; omega) (by simpa only [Nat.mul_add] using hmask)
    hfield (Nat.mod_lt _ (by positivity))]
  simp only [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul,
    Nat.mul_add, Nat.add_mul, Nat.mul_comm]

end Benchmarks.UniswapV3.Pool
