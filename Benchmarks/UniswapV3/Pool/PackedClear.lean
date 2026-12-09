import Benchmarks.UniswapV3.Pool.PackedPrefixStore

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
namespace Benchmarks.UniswapV3.Pool

def clearPackedPrefix (s : SlotMap) (slot : UInt256) (bits : Nat) : SlotMap :=
  s.store slot (packedPrefixWord (s.load slot) ⟨0⟩ bits)

theorem clearPackedPrefix_full (s : SlotMap) (slot : UInt256) :
    clearPackedPrefix s slot 256 = s.store slot ⟨0⟩ := by
  have hw : packedPrefixWord (s.load slot) ⟨0⟩ 256 = (⟨0⟩ : UInt256) := by
    unfold packedPrefixWord
    have hb := (s.load slot).val.isLt
    change (s.load slot).toNat < 2 ^ 256 at hb
    rw [Nat.div_eq_of_lt hb]
    rfl
  exact congrArg (s.store slot) hw

-- LIBRARY CANDIDATE: clearing the first packed field starts a zero prefix.
theorem storageLocStore_clearLow (s : SlotMap) (loc : StorageLoc)
    (hoff : loc.offset.val = 0) (hbit : loc.bitOffset = none) :
    storageLocStore s loc (.int 0) = some (clearPackedPrefix s loc.slot (8 * loc.size.val)) := by
  apply storageLocStore_packed_of_toNat s loc (.int 0) ⟨0⟩ _ rfl hbit
  rw [packedPrefixWord_toNat _ ⟨0⟩ _ (by have h := loc.size.isLt; omega)
    (by change 0 < 2 ^ (8 * loc.size.val); positivity)]
  simp only [hoff, show (⟨0⟩ : UInt256).toNat = 0 from rfl, pow_zero,
    Nat.mod_one, Nat.zero_mod, Nat.one_mul, Nat.zero_add, Nat.add_zero,
    show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]

-- LIBRARY CANDIDATE: clearing an adjacent field extends a zero prefix.
theorem storageLocStore_clearMore (s : SlotMap) (loc : StorageLoc)
    (hbit : loc.bitOffset = none) :
    storageLocStore (clearPackedPrefix s loc.slot (8 * loc.offset.val)) loc (.int 0) =
      some (clearPackedPrefix s loc.slot (8 * (loc.offset.val + loc.size.val))) := by
  apply storageLocStore_extendPrefix s loc (.int 0) ⟨0⟩ ⟨0⟩ ⟨0⟩ rfl hbit
  · change 0 < 2 ^ (8 * loc.offset.val)
    positivity
  · simp only [show (⟨0⟩ : UInt256).toNat = 0 from rfl, Nat.zero_mod, Nat.mul_zero,
      Nat.zero_add]

-- GENERALIZES the fixed-type clear lemmas in Reasoning.PackedStorage.
theorem solidityClearStorage_elem {layout : StorageLayout} {s s' : SlotMap}
    {er : EvaledStorageRef} {ty : ABI.ElemType} {loc : StorageLoc}
    (hloc : layout er = some (.leaf loc))
    (hstore : storageLocStore s loc (.int 0) = some s') :
    solidityClearStorage? layout s er (.elem ty) = .ok s' := by
  simp only [solidityClearStorage?, solidityLeafLoc?_of_leaf hloc, hstore,
    EvalResult.ofOption, bind, EvalResult.bind]

end Benchmarks.UniswapV3.Pool
