import Benchmarks.UniswapV3.Pool.PackedStorage

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
namespace Benchmarks.UniswapV3.Pool

-- A low field with the original bits above a boundary retained.
def packedPrefixWord (old value : UInt256) (bits : Nat) : UInt256 :=
  UInt256.ofNat (value.toNat + 2 ^ bits * (old.toNat / 2 ^ bits))

theorem packedPrefixWord_toNat (old value : UInt256) (bits : Nat)
    (hb : bits ≤ 256) (hv : value.toNat < 2 ^ bits) :
    (packedPrefixWord old value bits).toNat = value.toNat + 2 ^ bits * (old.toNat / 2 ^ bits) := by
  have hp : 0 < 2 ^ bits := by positivity
  have hpow : 2 ^ bits * 2 ^ (256 - bits) = UInt256.size := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hb]
    rfl
  have hq : old.toNat / 2 ^ bits < 2 ^ (256 - bits) := by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rw [Nat.mul_comm, hpow]
    exact old.val.isLt
  apply UInt256.toNat_ofNat_of_lt
  calc
    value.toNat + 2 ^ bits * (old.toNat / 2 ^ bits) <
        2 ^ bits + 2 ^ bits * (old.toNat / 2 ^ bits) := Nat.add_lt_add_right hv _
    _ = 2 ^ bits * (old.toNat / 2 ^ bits + 1) := by ring
    _ ≤ 2 ^ bits * 2 ^ (256 - bits) := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hq)
    _ = UInt256.size := hpow

theorem packedPrefixWord_mod (old value : UInt256) (bits : Nat)
    (hb : bits ≤ 256) (hv : value.toNat < 2 ^ bits) :
    (packedPrefixWord old value bits).toNat % 2 ^ bits = value.toNat := by
  rw [packedPrefixWord_toNat old value bits hb hv, Nat.add_mod, Nat.mul_mod_right,
    Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hv]

theorem packedPrefixWord_div (old value : UInt256) (bits top : Nat)
    (hb : bits ≤ top) (ht : top ≤ 256) (hv : value.toNat < 2 ^ bits) :
    (packedPrefixWord old value bits).toNat / 2 ^ top = old.toNat / 2 ^ top := by
  have hp : 0 < 2 ^ bits := by positivity
  have hpow : 2 ^ top = 2 ^ bits * 2 ^ (top - bits) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hb]
  rw [packedPrefixWord_toNat old value bits (hb.trans ht) hv, hpow,
    ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hv, Nat.zero_add]

-- LIBRARY CANDIDATE: append one packed field to an already written low prefix.
theorem storageLocStore_extendPrefix (s : SlotMap) (loc : StorageLoc)
    (value : Value) (word low next : UInt256)
    (hword : valueToWord value = some word) (hbit : loc.bitOffset = none)
    (hlow : low.toNat < 2 ^ (8 * loc.offset.val))
    (hnext : next.toNat = low.toNat + 2 ^ (8 * loc.offset.val) *
      (word.toNat % 2 ^ (8 * loc.size.val))) :
    let old := s.load loc.slot
    storageLocStore (s.store loc.slot (packedPrefixWord old low (8 * loc.offset.val)))
        loc value =
      some (s.store loc.slot
        (packedPrefixWord old next (8 * (loc.offset.val + loc.size.val)))) := by
  dsimp only
  have hb : loc.offset.val + loc.size.val ≤ 32 := by have h := loc.hbound; omega
  have hwidth : 8 * (loc.offset.val + loc.size.val) ≤ 256 := by omega
  have hstart : 8 * loc.offset.val ≤ 8 * (loc.offset.val + loc.size.val) := by omega
  have hfit : next.toNat < 2 ^ (8 * (loc.offset.val + loc.size.val)) := by
    rw [hnext, Nat.mul_add, Nat.pow_add]
    have hp : 0 < 2 ^ (8 * loc.size.val) := by positivity
    have hm := Nat.mod_lt word.toNat hp
    calc
      low.toNat + 2 ^ (8 * loc.offset.val) * (word.toNat % 2 ^ (8 * loc.size.val)) <
          2 ^ (8 * loc.offset.val) +
            2 ^ (8 * loc.offset.val) * (word.toNat % 2 ^ (8 * loc.size.val)) :=
        Nat.add_lt_add_right hlow _
      _ = 2 ^ (8 * loc.offset.val) * (word.toNat % 2 ^ (8 * loc.size.val) + 1) := by ring
      _ ≤ 2 ^ (8 * loc.offset.val) * 2 ^ (8 * loc.size.val) :=
        Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hm)
  have hs := storageLocStore_packed_of_toNat
    (s.store loc.slot (packedPrefixWord (s.load loc.slot) low
      (8 * loc.offset.val))) loc value word
    (packedPrefixWord (s.load loc.slot) next (8 * (loc.offset.val + loc.size.val)))
    hword hbit (by
      rw [packedPrefixWord_toNat _ next _ hwidth hfit, SlotMap.load_store_self]
      simp only [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
      rw [packedPrefixWord_mod _ low _ (hstart.trans hwidth) hlow,
        packedPrefixWord_div _ low _ _ hstart hwidth hlow, hnext])
  rw [hs, SlotMap.store_store_self]

end Benchmarks.UniswapV3.Pool
