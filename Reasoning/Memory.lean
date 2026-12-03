import Reasoning.EVMWord
import Reasoning.Stepping
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Digits.Lemmas

variable {fork : Ethereum.Fork}

/-!
# Memory — reusable EVM memory / `ByteArray` lemmas

The EVM `MSTORE`/`MLOAD`/`RETURN`, `ByteArray.zeroes`, `KEC`, and the `UInt256.toByteArray` word
encoding are computable `ByteArray` operations, unlike genuinely opaque bytecode facts such as
`D_J`.  This module proves the generic, contract-agnostic memory lemmas: the big-endian
byte round-trip, `fromByteArrayBigEndian ∘ toByteArray = toNat`, the
`MSTORE`-then-`MLOAD`/`RETURN` round-trip, and the `toByteArray`/`toBytesBE` bridge.  ABI-level
encode/decode reasoning lives in `Reasoning.ABI` (which imports this module).
-/

open Ethereum Ethereum.EVM Stele ABI

set_option maxRecDepth 8000

namespace Reasoning.Theory

/-- `ByteArray.zeroes` yields zero bytes. -/
theorem byteArray_zeroes_toList (n : Nat) :
    (ByteArray.zeroes n).data.toList = List.replicate n 0 := by
  simp [ByteArray.zeroes]

/-- Keccak-256 returns a 32-byte digest. -/
theorem keccak_size (b : ByteArray) : (KEC b).size = 32 := by
  exact Ethereum.Crypto.Keccak256.hash_size_eq_32 b

/-! ## 1. Little-endian byte arithmetic (`fromBytes'` / `toBytes'`) -/

theorem fromBytes'_replicate_zero (k : ℕ) : fromBytes' (List.replicate k (0 : UInt8)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate, fromBytes']; rw [ih]; rfl

/-- Appending high-order zero bytes does not change the little-endian value. -/
theorem fromBytes'_append_zeros (l : List UInt8) (k : ℕ) :
    fromBytes' (l ++ List.replicate k 0) = fromBytes' l := by
  induction l with
  | nil => simpa using fromBytes'_replicate_zero k
  | cons b bs ih => simp only [List.cons_append, fromBytes']; rw [ih]

/-- The little-endian round-trip `fromBytes' (toBytes' x) = x` (evmlean's version is `private`,
    so it is proved here). -/
theorem fromBytes'_toBytes' (x : ℕ) : fromBytes' (toBytes' x) = x := by
  match x with
  | .zero => simp [toBytes', fromBytes']
  | .succ n =>
    unfold toBytes' fromBytes'
    simp [UInt8.size]
    exact Nat.mod_add_div _ _

/-- Nonnegative integers are embedded as their natural-value EVM word. -/
theorem wordOfInt_nonneg (i : Int) (h0 : 0 ≤ i) :
    EVM.wordOfInt i = EVM.word i.toNat := by
  rw [EVM.wordOfInt, if_neg (by omega)]

/-- A nonnegative integer built from a word's natural value round-trips to that word. -/
theorem wordOfInt_ofNat_toNat (a : UInt256) :
    EVM.wordOfInt (Int.ofNat a.toNat) = a := by
  rw [EVM.wordOfInt, if_neg (by simp)]
  apply u256_inj
  rw [show (Int.ofNat a.toNat).toNat = a.toNat from rfl]
  show a.toNat % EVM.twoPow 256 = a.toNat
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le a.val.isLt (by decide))

/-- Little-endian word-byte round-trip for `EVM.Word.toBytesLEWithSizeProof`. -/
theorem fromBytes'_toBytesLEWithSizeProof (w : UInt256) :
    fromBytes' (EVM.Word.toBytesLEWithSizeProof w).1 = w.toNat := by
  show fromBytes' (toBytes' w.val ++ List.replicate (32 - (toBytes' w.val).length) 0) = w.toNat
  rw [fromBytes'_append_zeros, fromBytes'_toBytes']
  rfl

/-! ## 1a. Digit views of little-endian word slices -/

theorem fromBytes'_eq_ofDigits (bs : List UInt8) :
    fromBytes' bs = Nat.ofDigits 256 (bs.map (fun b => b.toNat)) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [fromBytes', Nat.ofDigits, ih]

theorem fromBytes'_take_wordLE (w : UInt256) (n : Nat) :
    fromBytes' ((EVM.Word.toBytesLEWithSizeProof w).1.take n) = w.toNat % 256 ^ n := by
  let bs := (EVM.Word.toBytesLEWithSizeProof w).1
  have hfull : Nat.ofDigits 256 (bs.map (fun b : UInt8 => b.toNat)) = w.toNat := by
    rw [← fromBytes'_eq_ofDigits bs]
    exact fromBytes'_toBytesLEWithSizeProof w
  have hlt : ∀ l ∈ bs.map (fun b : UInt8 => b.toNat), l < 256 := by
    intro l hl
    simp only [List.mem_map] at hl
    rcases hl with ⟨b, _hb, rfl⟩
    exact b.toFin.isLt
  have htake := Nat.ofDigits_mod_pow_eq_ofDigits_take (p := 256) n (by decide)
    (bs.map (fun b : UInt8 => b.toNat)) hlt
  rw [fromBytes'_eq_ofDigits (bs.take n), List.map_take]
  rw [← htake, hfull]

theorem fromBytes'_drop_wordLE (w : UInt256) (n : Nat) :
    fromBytes' ((EVM.Word.toBytesLEWithSizeProof w).1.drop n) = w.toNat / 256 ^ n := by
  let bs := (EVM.Word.toBytesLEWithSizeProof w).1
  have hfull : Nat.ofDigits 256 (bs.map (fun b : UInt8 => b.toNat)) = w.toNat := by
    rw [← fromBytes'_eq_ofDigits bs]
    exact fromBytes'_toBytesLEWithSizeProof w
  have hlt : ∀ l ∈ bs.map (fun b : UInt8 => b.toNat), l < 256 := by
    intro l hl
    simp only [List.mem_map] at hl
    rcases hl with ⟨b, _hb, rfl⟩
    exact b.toFin.isLt
  have hdrop := Nat.ofDigits_div_pow_eq_ofDigits_drop (p := 256) n (by decide)
    (bs.map (fun b : UInt8 => b.toNat)) hlt
  rw [fromBytes'_eq_ofDigits (bs.drop n), List.map_drop]
  rw [← hdrop, hfull]

theorem fromBytes'_take_wordLE_land_mask (w : UInt256) (n : Nat) (hbits : 8 * n ≤ 256) :
    fromBytes' ((EVM.Word.toBytesLEWithSizeProof w).1.take n) =
      (UInt256.land w (UInt256.ofNat (2 ^ (8 * n) - 1))).toNat := by
  rw [fromBytes'_take_wordLE]
  show w.toNat % 256 ^ n =
    Nat.land w.toNat (UInt256.ofNat (2 ^ (8 * n) - 1)).toNat % UInt256.size
  have hmaskLt : 2 ^ (8 * n) - 1 < UInt256.size := by
    have hpow : (2 : Nat) ^ (8 * n) ≤ 2 ^ 256 :=
      Nat.pow_le_pow_right (by norm_num : 0 < (2 : Nat)) hbits
    have hpos : 0 < (2 : Nat) ^ (8 * n) := by positivity
    change 2 ^ (8 * n) - 1 < 2 ^ 256
    omega
  rw [ulit_toNat' _ hmaskLt]
  rw [show 256 ^ n = 2 ^ (8 * n) by
    rw [show (256 : Nat) = 2 ^ 8 by norm_num, ← Nat.pow_mul]]
  rw [nat_land_mask_eq_mod]
  have hsmall : w.toNat % 2 ^ (8 * n) < UInt256.size := by
    exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity : 0 < (2 : Nat) ^ (8 * n))) (by
      simpa [UInt256.size] using
        Nat.pow_le_pow_right (by norm_num : 0 < (2 : Nat)) hbits)
  conv_rhs => rw [Nat.mod_eq_of_lt hsmall]

/-! ## 2. `ByteArray.toList` = `data.toList`, and the `fromByteArrayBigEndian ∘ toByteArray` round-trip -/

/-- `ByteArray.toList` (the reversing `loop`) equals `data.toList`. -/
theorem byteArray_toList_eq (b : ByteArray) : b.toList = b.data.toList := by
  show ByteArray.toList.loop b 0 [] = _
  suffices h : ∀ i r, ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i by
    simpa using h 0 []
  intro i r
  induction i, r using ByteArray.toList.loop.induct (bs := b) with
  | case1 i r hlt ih =>
    rw [ByteArray.toList.loop, if_pos hlt, ih, List.reverse_cons, List.append_assoc]
    congr 1
    have hi : i < b.data.size := hlt
    have hlen : i < b.data.toList.length := by rw [Array.length_toList]; exact hi
    have hget : b.get! i = b.data.toList[i]'hlen := by
      rw [Array.getElem_toList]; exact getElem!_pos b.data i hi
    rw [hget, List.singleton_append, List.getElem_cons_drop]
  | case2 i r hge =>
    rw [ByteArray.toList.loop, if_neg hge]
    have : b.data.toList.length ≤ i := by rw [Array.length_toList]; exact Nat.le_of_not_lt hge
    rw [List.drop_eq_nil_of_le this, List.append_nil]

/-- Size of the internal accumulator used by `List.toByteArray`. -/
theorem list_toByteArray_loop_size (xs : List UInt8) (acc : ByteArray) :
    (List.toByteArray.loop xs acc).size = acc.size + xs.length := by
  induction xs generalizing acc with
  | nil => simp [List.toByteArray.loop]
  | cons x xs ih =>
    rw [List.toByteArray.loop]
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (acc.push x)

/-- Turning a byte list into a `ByteArray` preserves length. -/
theorem list_toByteArray_size (xs : List UInt8) : xs.toByteArray.size = xs.length := by
  simpa [List.toByteArray] using list_toByteArray_loop_size xs ByteArray.empty

/-- `List.toByteArray` preserves append structure. -/
theorem list_toByteArray_append (xs ys : List UInt8) :
    (xs ++ ys).toByteArray = xs.toByteArray ++ ys.toByteArray := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [ByteArray.data_append, Array.toList_append]
  simp

/-- **MLOAD round-trip.**  Big-endian-decoding the 32-byte encoding of `v` recovers `v.toNat`.
    The leading `ByteArray.zeroes` padding cancels because it is zero. -/
theorem fromByteArrayBigEndian_toByteArray (v : UInt256) :
    fromByteArrayBigEndian (UInt256.toByteArray v) = v.toNat := by
  unfold fromByteArrayBigEndian UInt256.toByteArray BE
  rw [byteArray_toList_eq]
  simp only [fromBytesBigEndian, Function.comp, ByteArray.toList_data_append,
    byteArray_zeroes_toList, List.toList_data_toByteArray, List.reverse_append,
    List.reverse_replicate, toBytesBigEndian, List.reverse_reverse]
  rw [fromBytes'_append_zeros, fromBytes'_toBytes']

/-! ## 3. `MSTORE` write / `MLOAD`-`RETURN` read -/

/-- A 32-byte word's `toByteArray` has size 32. -/
theorem toByteArray_size (v : UInt256) : (UInt256.toByteArray v).size = 32 :=
  (UInt256.toByteArrayWithSizeProof v).2

theorem toByteArray_extract_all (v : UInt256) :
    (UInt256.toByteArray v).extract 0 32 = UInt256.toByteArray v := by
  apply ByteArray.ext
  rw [ByteArray.data_extract]
  exact Array.extract_eq_self_of_le (Nat.le_of_eq (toByteArray_size v))

/-- Reading the appended tail back. -/
theorem extract_append_right (A B : ByteArray) :
    (A ++ B).extract A.size (A.size + B.size) = B := by
  apply ByteArray.ext
  rw [ByteArray.data_extract, ByteArray.data_append]
  show (A.data ++ B.data).extract A.data.size (A.data.size + B.data.size) = B.data
  rw [Array.extract_append_right]; simp

/-- Extracting the whole bytearray returns it unchanged. -/
theorem byteArray_extract_self (b : ByteArray) : b.extract 0 b.size = b := by
  apply ByteArray.ext
  rw [ByteArray.data_extract, Array.extract_eq_self_of_le]
  exact le_rfl

/-- A `ByteArray` of size zero is empty. -/
theorem byteArray_eq_empty_of_size_eq_zero (b : ByteArray) (h : b.size = 0) :
    b = ByteArray.empty := by
  apply ByteArray.ext
  exact Array.eq_empty_of_size_eq_zero (by simpa using h)

/-- Writing zero bytes leaves the destination bytearray unchanged. -/
theorem byteArray_write_len_zero (src base : ByteArray) (srcOff dstOff : ℕ) :
    src.write srcOff base dstOff 0 = base := by
  unfold ByteArray.write
  simp

/-- `ByteArray.zeroes` of a `toNat`-zero size is the empty array. -/
theorem zeroes_zero {n : Nat} (hn : n = 0) : ByteArray.zeroes n = ByteArray.empty := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [byteArray_zeroes_toList, hn]; rfl

theorem zero_toByteArray_eq_zeroes32 :
    UInt256.toByteArray (⟨0⟩ : UInt256) = ByteArray.zeroes 32 := by
  have empty : BE 0 = ByteArray.empty := by
    simp [BE, toBytesBigEndian, toBytes', List.toByteArray, List.toByteArray.loop]
  change ByteArray.zeroes (32 - (BE 0).size) ++ BE 0 = ByteArray.zeroes 32
  rw [empty]
  apply ByteArray.ext
  simp

/-- Reading zero bytes with padding returns the empty bytearray. -/
theorem byteArray_readWithPadding_zero (mem : ByteArray) (addr : ℕ) :
    mem.readWithPadding addr 0 = ByteArray.empty := by
  unfold ByteArray.readWithPadding ByteArray.readWithoutPadding
  by_cases h : addr ≥ mem.size
  · simp [h]
    exact zeroes_zero (n := 0) (by rfl)
  · simp [h]
    exact zeroes_zero (n := 0) (by rfl)

theorem empty_readWithPadding_word_zero :
    uInt256OfByteArray (ByteArray.empty.readWithPadding 0 32) = (⟨0⟩ : UInt256) := by
  unfold ByteArray.readWithPadding ByteArray.readWithoutPadding
  simp [byteArray_zeroes_toList, uInt256OfByteArray]
  rfl

/-- **MSTORE write.**  Storing a 32-byte word `v` at offset `off ≥ mem.size` appends it past a
    zero gap: `mem ++ zeroes (off - mem.size) ++ v.toByteArray`.  (Generic, contract-agnostic.) -/
theorem toByteArray_write_eq (v : UInt256) (mem : ByteArray) (off : ℕ)
    (hoff : mem.size ≤ off) (_hb : off - mem.size < USize.size) :
    (UInt256.toByteArray v).write 0 mem off 32
      = mem ++ ByteArray.zeroes (off - mem.size) ++ UInt256.toByteArray v := by
  have hsz : (UInt256.toByteArray v).data.size = 32 := UInt256.toByteArrayWithSizeProof v |>.2
  have hpz : (ByteArray.zeroes (off - mem.size)).data.size = off - mem.size := by
    rw [show (ByteArray.zeroes (off - mem.size)).data.size
          = (ByteArray.zeroes (off - mem.size)).size from rfl,
        ByteArray_zeroes_size]
  apply ByteArray.ext
  unfold ByteArray.write
  rw [if_neg (by decide : ¬ ((32:ℕ) = 0)),
      if_neg (show ¬ (0 ≥ (UInt256.toByteArray v).size) from by
                rw [show (UInt256.toByteArray v).size = 32 from hsz]; omega)]
  simp only [ByteArray.data_copySlice, ByteArray.data_append]
  have hv : v.toByteArray.size = 32 := hsz
  have hDsz : (mem.data ++ (ByteArray.zeroes (off - mem.size)).data).size = off := by
    rw [Array.size_append, hpz]; show mem.size + (off - mem.size) = off; omega
  rw [hv, show (min 32 (32 - 0) : ℕ) = 32 from rfl,
      show min mem.size (off + 32) - (off + 32) = 0 from by omega,
      show (ByteArray.zeroes 0).data = (#[] : Array UInt8) from by
        rw [zeroes_zero (n := 0) (by rfl)]; rfl]
  rw [Array.append_empty]
  rw [Array.extract_eq_self_of_le (by rw [hDsz]),
      Array.extract_eq_self_of_le (show v.toByteArray.data.size ≤ 0 + (32 + 0) from by rw [hsz]),
      Array.extract_eq_empty_of_le (by rw [hDsz]; omega),
      Array.append_empty]

/-- **Partial-overwrite write.**  Storing a 32-byte slice of `src` (its first word) at offset
    `destAddr ≤ base.size` splits `base` into `base[0..destAddr] ++ src[0..32] ++ base[destAddr+32..]`
    (the trailing piece is empty when the write reaches/extends the end).  Unlike `toByteArray_write_eq`
    this covers `destAddr < base.size`, the partial-overwrite case the post-call calldata buffer uses. -/
theorem write32_eq (src base : ByteArray) (destAddr : ℕ)
    (hsrc : 32 ≤ src.size) (hlo : destAddr ≤ base.size) :
    src.write 0 base destAddr 32
      = base.extract 0 destAddr ++ src.extract 0 32 ++ base.extract (destAddr + 32) base.size := by
  apply ByteArray.ext
  unfold ByteArray.write
  rw [if_neg (by decide : ¬ (32:ℕ) = 0),
      if_neg (show ¬ (0 ≥ src.size) from by omega)]
  have hsize : src.data.size = src.size := rfl
  have hpL : min 32 (src.size - 0) = 32 := by omega
  have hsp : min base.size (destAddr + 32) - (destAddr + 32) = 0 :=
    Nat.sub_eq_zero_of_le (Nat.min_le_right _ _)
  have hdp : destAddr - base.size = 0 := Nat.sub_eq_zero_of_le hlo
  have hz0 : ByteArray.zeroes 0 = ByteArray.empty :=
    zeroes_zero (by rfl)
  simp only [hdp, hz0, ByteArray.data_copySlice, ByteArray.data_append, ByteArray.data_extract,
    show (ByteArray.empty).data = (#[] : Array UInt8) from rfl, Array.append_empty,
    hsize, hpL, hsp, Nat.zero_add, show base.data.size = base.size from rfl]

/-- A 32-byte word write grows memory far enough to cover its written word, whether it overwrites
    existing memory or extends by a zero gap. -/
theorem toByteArray_write_size_ge_off_add32 (b : UInt256) (mem : ByteArray) (off : ℕ)
    (hgap : off - mem.size < USize.size) :
    off + 32 ≤ ((UInt256.toByteArray b).write 0 mem off 32).size := by
  by_cases hle : off ≤ mem.size
  · rw [write32_eq _ _ off (by rw [toByteArray_size]) hle]
    rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
      ByteArray.size_extract]
    rw [toByteArray_size]
    rw [Nat.min_eq_left hle]
    norm_num
  · have hge : mem.size ≤ off := by omega
    rw [toByteArray_write_eq _ _ off hge hgap]
    rw [ByteArray.size_append, ByteArray.size_append, ByteArray_zeroes_size,
      toByteArray_size]
    omega

/-- Size of an in-bounds or partially-overwriting 32-byte word write. -/
theorem toByteArray_write32_size_of_le
    (base : ByteArray) (word : UInt256) (off baseSize finalSize : Nat)
    (hbase : base.size = baseSize) (hoff : off ≤ base.size)
    (hfinal : max baseSize (off + 32) = finalSize) :
    ((UInt256.toByteArray word).write 0 base off 32).size = finalSize := by
  rw [write32_eq _ _ off (by rw [toByteArray_size]) hoff, ByteArray.size_append,
    ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract,
    ByteArray.size_extract, hbase, toByteArray_size]
  rw [← hfinal]
  omega

/-- Size of a 32-byte word write at or after the end of memory, with a bounded zero gap. -/
theorem toByteArray_write32_size_of_ge
    (base : ByteArray) (word : UInt256) (off baseSize finalSize : Nat)
    (hbase : base.size = baseSize) (hoff : baseSize ≤ off)
    (hgap : off - baseSize < USize.size) (hfinal : off + 32 = finalSize) :
    ((UInt256.toByteArray word).write 0 base off 32).size = finalSize := by
  rw [toByteArray_write_eq word base off (by rw [hbase]; exact hoff) (by rwa [hbase]),
    ByteArray.size_append, ByteArray.size_append, ByteArray_zeroes_size,
    hbase, toByteArray_size]
  omega

/-- Extracting a window `[i,j)` from a prefix `b[0..n]` (with `j ≤ n`) is the same as extracting it
    from `b` directly. -/
theorem extract_prefix (b : ByteArray) (n i j : ℕ) (hjn : j ≤ n) :
    (b.extract 0 n).extract i j = b.extract i j := by
  apply ByteArray.ext
  simp only [ByteArray.data_extract, Array.extract_extract, Nat.zero_add]
  congr 1
  omega

/-- Reading the head of an append when the window fits in the left component. -/
theorem extract_append_left (A B : ByteArray) (i j : ℕ) (h : j ≤ A.size) :
    (A ++ B).extract i j = A.extract i j := by
  apply ByteArray.ext
  rw [ByteArray.data_extract, ByteArray.data_append, ByteArray.data_extract,
      Array.extract_append_of_stop_le_size_left (by rwa [← ByteArray.size_data] at h)]

/-- Extracting the first two 32-byte chunks of `A ++ B ++ C` returns `A ++ B`. -/
theorem byteArray_extract_two_chunks_0 (A B C : ByteArray) (hA : A.size = 32)
    (hB : B.size = 32) :
    (A ++ B ++ C).extract 0 64 = A ++ B := by
  rw [extract_append_left (A ++ B) C 0 64 (by rw [ByteArray.size_append, hA, hB])]
  rw [show 64 = (A ++ B).size by rw [ByteArray.size_append, hA, hB]]
  exact byteArray_extract_self _

/-- `empty ++ A = A`. -/
theorem empty_append (A : ByteArray) : ByteArray.empty ++ A = A := by
  apply ByteArray.ext
  rw [ByteArray.data_append]; show #[] ++ A.data = A.data; rw [Array.empty_append]

/-- A `< 2^32` natural is below `USize.size` on every supported platform. -/
theorem lt_usize (n : ℕ) (h : n < 2 ^ 32) : n < USize.size := by
  rcases System.Platform.numBits_eq with he | he <;> rw [USize.size, he] <;> omega

/-- The size of a `zeroes` block. -/
theorem zeroes_ofNat_size (n : ℕ) (_h : n < 2 ^ 32) :
    (ByteArray.zeroes n).size = n := by
  rw [ByteArray_zeroes_size]

-- `zeroes` used to be an `opaque` extern in evmlean, i.e. an unfolding WALL during defeq.  It is
-- now a plain def (`Array.replicate`), and letting defeq descend into it makes large state
-- comparisons stack-overflow. Re-erect the wall: reason about
-- `zeroes` only through the equations above (`ByteArray_zeroes_size`, `zeroes_zero`, …).
set_option allowUnsafeReducibility true in
attribute [irreducible] ByteArray.zeroes

theorem zeroes32_extract_zeroes (n : Nat) (hn : n ≤ 32) :
    (ByteArray.zeroes 32).extract 0 n =
      ByteArray.zeroes n := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [ByteArray.data_extract, Array.toList_extract]
  rw [byteArray_zeroes_toList, byteArray_zeroes_toList]
  rw [List.extract_eq_take_drop, List.drop_zero, List.take_replicate,
    show min (n - 0) 32 = n by omega]

/-- `extract` at explicit (size-matched) bounds reads the right append component. -/
theorem extract_append_right' (A B : ByteArray) (i j : ℕ)
    (hi : i = A.size) (hj : j = A.size + B.size) : (A ++ B).extract i j = B := by
  subst hi; subst hj; exact extract_append_right A B

/-- The large-index fallback of `extract'` computes the same slice as `extract`. -/
theorem byteArray_extract'_eq_extract (a : ByteArray) (i j : Nat) :
    a.extract' i j = a.extract i j := by
  unfold ByteArray.extract'
  split
  · rfl
  · apply ByteArray.ext
    apply Array.toList_inj.mp
    simp [byteArray_toList_eq, List.extract_eq_take_drop]

theorem readWithoutPadding_eq_extract_total (source : ByteArray) (addr len : Nat) :
    source.readWithoutPadding addr len = source.extract addr (addr + len) := by
  unfold ByteArray.readWithoutPadding
  split
  · rename_i h
    apply ByteArray.ext
    simp [ByteArray.data_extract, h]
  · apply ByteArray.ext
    apply Array.ext
    · simp only [ByteArray.data_extract, Array.size_extract, ← ByteArray.size_data]
      omega
    · intro i hi hj
      simp

/-- Padded reads preserve the entire available slice, then append the missing zero bytes. -/
theorem readWithPadding_eq_padded_extract' (source : ByteArray) (addr len : Nat) :
    source.readWithPadding addr len =
      source.extract' addr (addr + len) ++
        ByteArray.zeroes (len - (source.extract' addr (addr + len)).size) := by
  simp only [ByteArray.readWithPadding, readWithoutPadding_eq_extract_total,
    byteArray_extract'_eq_extract]

theorem readWithPadding_eq_of_extract'_eq {a b : ByteArray} {addr len : Nat}
    (h : a.extract' addr (addr + len) = b.extract' addr (addr + len)) :
    a.readWithPadding addr len = b.readWithPadding addr len := by
  simp only [readWithPadding_eq_padded_extract', h]

/-- `readWithoutPadding` of a window that fits is exactly the slice. -/
theorem readWithoutPadding_eq_extract (source : ByteArray) (addr : ℕ)
    (h : addr + 32 ≤ source.size) :
    source.readWithoutPadding addr 32 = source.extract addr (addr + 32) := by
  unfold ByteArray.readWithoutPadding
  rw [if_neg (by omega : ¬ (addr ≥ source.size))]
  simp only [show min 32 source.size = 32 from by omega]

/-- **`MLOAD`/`RETURN` read of a 32-byte aligned window.**  When `[addr, addr+32)` lies inside
    `source`, `readWithPadding addr 32` is exactly that slice (no trailing pad). -/
theorem readWithPadding_eq_extract (source : ByteArray) (addr : ℕ)
    (h : addr + 32 ≤ source.size) :
    source.readWithPadding addr 32 = source.extract addr (addr + 32) := by
  have hsz : (source.extract addr (addr + 32)).size = 32 := by
    rw [ByteArray.size_extract]; omega
  unfold ByteArray.readWithPadding
  rw [readWithoutPadding_eq_extract source addr h]
  simp only []
  rw [hsz]
  rw [zeroes_zero (n := 32 - 32) (by rfl)]
  apply ByteArray.ext; rw [ByteArray.data_append]; show _ ++ #[] = _; rw [Array.append_empty]

/-- `readWithoutPadding` of an in-bounds window of arbitrary length is exactly the slice. -/
theorem readWithoutPadding_eq_extract' (source : ByteArray) (addr len : ℕ)
    (hpos : 0 < len) (h : addr + len ≤ source.size) :
    source.readWithoutPadding addr len = source.extract addr (addr + len) := by
  unfold ByteArray.readWithoutPadding
  rw [if_neg (by omega : ¬ (addr ≥ source.size))]
  simp only [show min len source.size = len from by omega]

/-- **In-bounds read of an arbitrary-length window.**  When `[addr, addr+len)` lies inside
    `source` (and `len < 2⁶⁴`), `readWithPadding addr len` is exactly that slice (no trailing pad). -/
theorem readWithPadding_eq_extract' (source : ByteArray) (addr len : ℕ)
    (hpos : 0 < len) (hlen : len < 2 ^ 64) (h : addr + len ≤ source.size) :
    source.readWithPadding addr len = source.extract addr (addr + len) := by
  have hsz : (source.extract addr (addr + len)).size = len := by
    rw [ByteArray.size_extract]; omega
  unfold ByteArray.readWithPadding
  rw [readWithoutPadding_eq_extract' source addr len hpos h]
  simp only []
  rw [hsz]
  rw [zeroes_zero (n := len - len) (by omega)]
  apply ByteArray.ext; rw [ByteArray.data_append]; show _ ++ #[] = _; rw [Array.append_empty]

/-- An in-bounds padded read is the corresponding slice, for any positive length. -/
theorem readWithPadding_eq_extract_unbounded (source : ByteArray) (addr len : ℕ)
    (hpos : 0 < len) (h : addr + len ≤ source.size) :
    source.readWithPadding addr len = source.extract addr (addr + len) := by
  have hsz : (source.extract addr (addr + len)).size = len := by
    rw [ByteArray.size_extract]; omega
  unfold ByteArray.readWithPadding
  rw [readWithoutPadding_eq_extract' source addr len hpos h]
  simp only []
  rw [hsz]
  rw [zeroes_zero (n := len - len) (by omega)]
  apply ByteArray.ext; rw [ByteArray.data_append]; show _ ++ #[] = _; rw [Array.append_empty]

/-- Split an in-bounds padded read into adjacent pieces. -/
theorem byteArray_readWithPadding_split (source : ByteArray) (addr len₁ len₂ : Nat)
    (hpos₁ : 0 < len₁) (hpos₂ : 0 < len₂)
    (hlen₁ : len₁ < 2 ^ 64) (hlen₂ : len₂ < 2 ^ 64)
    (hsum : len₁ + len₂ < 2 ^ 64)
    (hin : addr + len₁ + len₂ ≤ source.size) :
    source.readWithPadding addr (len₁ + len₂) =
      source.readWithPadding addr len₁ ++ source.readWithPadding (addr + len₁) len₂ := by
  rw [readWithPadding_eq_extract' source addr (len₁ + len₂) (by omega) hsum (by omega)]
  rw [readWithPadding_eq_extract' source addr len₁ hpos₁ hlen₁ (by omega)]
  rw [readWithPadding_eq_extract' source (addr + len₁) len₂ hpos₂ hlen₂ (by omega)]
  symm
  rw [ByteArray.extract_append_extract]
  congr <;> omega

/-- Split an in-bounds padded read without a 64-bit length restriction. -/
theorem byteArray_readWithPadding_split_unbounded (source : ByteArray) (addr len₁ len₂ : Nat)
    (hpos₁ : 0 < len₁) (hpos₂ : 0 < len₂)
    (hin : addr + len₁ + len₂ ≤ source.size) :
    source.readWithPadding addr (len₁ + len₂) =
      source.readWithPadding addr len₁ ++ source.readWithPadding (addr + len₁) len₂ := by
  rw [readWithPadding_eq_extract_unbounded source addr (len₁ + len₂) (by omega) (by omega)]
  rw [readWithPadding_eq_extract_unbounded source addr len₁ hpos₁ (by omega)]
  rw [readWithPadding_eq_extract_unbounded source (addr + len₁) len₂ hpos₂ (by omega)]
  symm
  rw [ByteArray.extract_append_extract]
  congr <;> omega

/-- **Non-overlap read below a write.**  A 32-byte read at `readAddr` strictly below the write
    region `[destAddr, destAddr+32)` is unaffected by the write. -/
theorem write32_read_below (src base : ByteArray) (destAddr readAddr : ℕ)
    (hsrc : 32 ≤ src.size) (hlo : destAddr ≤ base.size) (hbelow : readAddr + 32 ≤ destAddr) :
    (src.write 0 base destAddr 32).readWithPadding readAddr 32 = base.readWithPadding readAddr 32 := by
  have hbsz : (base.extract 0 destAddr).size = destAddr := by rw [ByteArray.size_extract]; omega
  have hsz32 : (src.extract 0 32).size = 32 := by rw [ByteArray.size_extract]; omega
  rw [write32_eq src base destAddr hsrc hlo,
      readWithPadding_eq_extract _ readAddr
        (by rw [ByteArray.size_append, ByteArray.size_append, hbsz, hsz32]; omega),
      extract_append_left _ _ _ _ (by rw [ByteArray.size_append, hbsz, hsz32]; omega),
      extract_append_left _ _ _ _ (by rw [hbsz]; omega),
      extract_prefix _ _ _ _ (by omega),
      ← readWithPadding_eq_extract _ readAddr (by omega)]

/-- **`write` of an arbitrary length, in bounds.**  When the destination window `[destAddr,
    destAddr+len)` lies inside `base` (and `0 < len ≤ src.size`), `write` splices `src`'s first
    `len` bytes into `base`. -/
theorem write_eq_gen (src base : ByteArray) (destAddr len : ℕ)
    (hlen : len ≠ 0) (hsrc : len ≤ src.size) (hin : destAddr + len ≤ base.size) :
    src.write 0 base destAddr len
      = base.extract 0 destAddr ++ src.extract 0 len ++ base.extract (destAddr + len) base.size := by
  apply ByteArray.ext
  unfold ByteArray.write
  rw [if_neg hlen, if_neg (show ¬ (0 ≥ src.size) from by omega)]
  have hsize : src.data.size = src.size := rfl
  have hpL : min len (src.size - 0) = len := by omega
  have hsp : min base.size (destAddr + len) - (destAddr + len) = 0 :=
    Nat.sub_eq_zero_of_le (Nat.min_le_right _ _)
  have hdp : destAddr - base.size = 0 := Nat.sub_eq_zero_of_le (by omega)
  have hz0 : ByteArray.zeroes 0 = ByteArray.empty := zeroes_zero (by rfl)
  simp only [hdp, hz0, ByteArray.data_copySlice, ByteArray.data_append, ByteArray.data_extract,
    show (ByteArray.empty).data = (#[] : Array UInt8) from rfl, Array.append_empty,
    hsize, hpL, hsp, Nat.add_zero, Nat.zero_add, show base.data.size = base.size from rfl]

/-- **`write` of an arbitrary length, extending memory.**  When the destination starts inside
    `base` but reaches past its end, `write` keeps the prefix and appends the source prefix. -/
theorem write_eq_gen_extend (src base : ByteArray) (destAddr len : ℕ)
    (hlen : len ≠ 0) (hsrc : len ≤ src.size) (hdest : destAddr ≤ base.size)
    (hext : base.size < destAddr + len) :
    src.write 0 base destAddr len =
      base.extract 0 destAddr ++ src.extract 0 len := by
  apply ByteArray.ext
  unfold ByteArray.write
  rw [if_neg hlen, if_neg (show ¬ (0 ≥ src.size) from by omega)]
  have hsize : src.data.size = src.size := rfl
  have hpL : min len (src.size - 0) = len := by omega
  have hsp : min base.size (destAddr + len) - (destAddr + len) = 0 := by
    rw [Nat.min_eq_left (by omega)]
    omega
  have hdp : destAddr - base.size = 0 := Nat.sub_eq_zero_of_le hdest
  have hz0 : ByteArray.zeroes 0 = ByteArray.empty :=
    zeroes_zero (by rfl)
  simp only [hdp, hz0, ByteArray.data_copySlice, ByteArray.data_append,
    ByteArray.data_extract, show (ByteArray.empty).data = (#[] : Array UInt8) from rfl,
    Array.append_empty, hsize, hpL, hsp, Nat.add_zero, Nat.zero_add,
    show base.data.size = base.size from rfl]
  have htail : base.data.extract (destAddr + len) base.size = #[] :=
    Array.extract_eq_empty_of_le (by omega)
  rw [htail, Array.append_empty]

/-- **`write` of an arbitrary source window, in bounds.**  This is `write_eq_gen` with a nonzero
    source offset. -/
theorem write_eq_gen_from (src base : ByteArray) (srcAddr destAddr len : ℕ)
    (hlen : len ≠ 0) (hsrc : srcAddr + len ≤ src.size) (hin : destAddr + len ≤ base.size) :
    src.write srcAddr base destAddr len
      = base.extract 0 destAddr ++ src.extract srcAddr (srcAddr + len)
          ++ base.extract (destAddr + len) base.size := by
  apply ByteArray.ext
  unfold ByteArray.write
  rw [if_neg hlen, if_neg (show ¬ (srcAddr ≥ src.size) from by omega)]
  have hsize : src.data.size = src.size := rfl
  have hpL : min len (src.size - srcAddr) = len := by omega
  have hsp : min base.size (destAddr + len) - (destAddr + len) = 0 :=
    Nat.sub_eq_zero_of_le (Nat.min_le_right _ _)
  have hdp : destAddr - base.size = 0 := Nat.sub_eq_zero_of_le (by omega)
  have hz0 : ByteArray.zeroes 0 = ByteArray.empty := zeroes_zero (by rfl)
  simp only [hdp, hz0, ByteArray.data_copySlice, ByteArray.data_append, ByteArray.data_extract,
    show (ByteArray.empty).data = (#[] : Array UInt8) from rfl, Array.append_empty,
    hsize, hpL, hsp, Nat.add_zero, show base.data.size = base.size from rfl]

/-- Data shape of a write to destination offset `0` that may extend the destination. -/
theorem write0_data (src base : ByteArray) (len : ℕ)
    (hlen : len ≠ 0) (hsrc : len ≤ src.size) :
    (src.write 0 base 0 len).data = src.data.extract 0 len ++ base.data.extract len base.data.size := by
  unfold ByteArray.write
  rw [if_neg hlen, if_neg (show ¬ (0 ≥ src.size) from by omega)]
  simp only [show min len (src.size - 0) = len from by omega,
    show min base.size (0 + len) - (0 + len) = 0 from by omega,
    show 0 - base.size = 0 from by omega]
  have hz : (ByteArray.zeroes 0).data = (#[] : Array UInt8) := by
    rw [zeroes_zero (n := 0) (by rfl)]
    rfl
  simp only [ByteArray.data_copySlice, ByteArray.data_append, hz, Array.append_empty, Nat.zero_add]
  rw [show min (len + 0) (src.data.size - 0) = len from by
    have : src.data.size = src.size := rfl
    omega]
  simp only [Nat.add_zero]
  rw [Array.extract_eq_empty_of_le (by omega), Array.empty_append]

/-- Data shape of a write from an arbitrary source offset to destination offset `0`,
    possibly extending the destination. -/
theorem write0_data_from (src base : ByteArray) (srcAddr len : ℕ)
    (hlen : len ≠ 0) (hsrc : srcAddr + len ≤ src.size) :
    (src.write srcAddr base 0 len).data =
      src.data.extract srcAddr (srcAddr + len) ++ base.data.extract len base.data.size := by
  unfold ByteArray.write
  rw [if_neg hlen, if_neg (show ¬ (srcAddr ≥ src.size) from by omega)]
  simp only [show min len (src.size - srcAddr) = len from by omega,
    show min base.size (0 + len) - (0 + len) = 0 from by omega,
    show 0 - base.size = 0 from by omega]
  have hz : (ByteArray.zeroes 0).data = (#[] : Array UInt8) := by
    rw [zeroes_zero (n := 0) (by rfl)]
    rfl
  simp only [ByteArray.data_copySlice, ByteArray.data_append, hz, Array.append_empty, Nat.zero_add]
  rw [show min (len + 0) (src.data.size - srcAddr) = len from by
    have : src.data.size = src.size := rfl
    omega]
  simp only [Nat.add_zero]
  rw [Array.extract_eq_empty_of_le (by omega), Array.empty_append]

/-- Read back a write at destination offset `0`, even when the write extends the destination. -/
theorem write0_read_back_gen (src base : ByteArray) (len : ℕ)
    (hlen : len ≠ 0) (hsrc : len ≤ src.size) (hlen64 : len < 2 ^ 64) :
    (src.write 0 base 0 len).readWithPadding 0 len = src.extract 0 len := by
  apply ByteArray.ext
  unfold ByteArray.readWithPadding ByteArray.readWithoutPadding
  have hdata := write0_data src base len hlen hsrc
  have hsize : (src.write 0 base 0 len).size ≥ len := by
    show (src.write 0 base 0 len).data.size ≥ len
    rw [hdata, Array.size_append]
    have : (src.data.extract 0 len).size = len := by
      rw [Array.size_extract]
      have : src.data.size = src.size := rfl
      omega
    omega
  rw [if_neg (by omega : ¬ 0 ≥ (src.write 0 base 0 len).size)]
  simp only [show min len (src.write 0 base 0 len).size = len from by omega, Nat.zero_add]
  have hextract_size : ((src.write 0 base 0 len).extract 0 len).size = len := by
    rw [ByteArray.size_extract]
    omega
  rw [ByteArray.data_append]
  rw [show (ByteArray.zeroes (len - ((src.write 0 base 0 len).extract 0 len).size)).data
      = (#[] : Array UInt8) from by
    rw [zeroes_zero (n := len - ((src.write 0 base 0 len).extract 0 len).size)
      (by rw [hextract_size]; omega)]
    rfl]
  simp only [ByteArray.data_extract, Array.append_empty]
  rw [hdata]
  rw [Array.extract_append_of_stop_le_size_left]
  · rw [Array.extract_extract]
    simp
  · rw [Array.size_extract]
    have : src.data.size = src.size := rfl
    omega

/-- Read back a destination-0 write from an arbitrary source offset, even when the write extends
    the destination. -/
theorem write0_read_back_from_gen (src base : ByteArray) (srcAddr len : ℕ)
    (hlen : len ≠ 0) (hsrc : srcAddr + len ≤ src.size) (hlen64 : len < 2 ^ 64) :
    (src.write srcAddr base 0 len).readWithPadding 0 len = src.extract srcAddr (srcAddr + len) := by
  apply ByteArray.ext
  unfold ByteArray.readWithPadding ByteArray.readWithoutPadding
  have hdata := write0_data_from src base srcAddr len hlen hsrc
  have hsize : (src.write srcAddr base 0 len).size ≥ len := by
    show (src.write srcAddr base 0 len).data.size ≥ len
    rw [hdata, Array.size_append]
    have : (src.data.extract srcAddr (srcAddr + len)).size = len := by
      rw [Array.size_extract]
      have : src.data.size = src.size := rfl
      omega
    omega
  rw [if_neg (by omega : ¬ 0 ≥ (src.write srcAddr base 0 len).size)]
  simp only [show min len (src.write srcAddr base 0 len).size = len from by omega, Nat.zero_add]
  have hextract_size : ((src.write srcAddr base 0 len).extract 0 len).size = len := by
    rw [ByteArray.size_extract]
    omega
  rw [ByteArray.data_append]
  rw [show (ByteArray.zeroes (len - ((src.write srcAddr base 0 len).extract 0 len).size)).data
      = (#[] : Array UInt8) from by
    rw [zeroes_zero (n := len - ((src.write srcAddr base 0 len).extract 0 len).size)
      (by rw [hextract_size]; omega)]
    rfl]
  simp only [ByteArray.data_extract, Array.append_empty]
  rw [hdata]
  rw [Array.extract_append_of_stop_le_size_left]
  · rw [Array.extract_extract]
    simp
  · rw [Array.size_extract]
    have : src.data.size = src.size := rfl
    omega

/-- **Read below an arbitrary-length write.**  A 32-byte read strictly below an in-bounds write of
    any length is unaffected. -/
theorem write_read_below_gen (src base : ByteArray) (destAddr len readAddr : ℕ)
    (hlen : len ≠ 0) (hsrc : len ≤ src.size) (hin : destAddr + len ≤ base.size)
    (hbelow : readAddr + 32 ≤ destAddr) :
    (src.write 0 base destAddr len).readWithPadding readAddr 32 = base.readWithPadding readAddr 32 := by
  have hbsz : (base.extract 0 destAddr).size = destAddr := by rw [ByteArray.size_extract]; omega
  have hszl : (src.extract 0 len).size = len := by rw [ByteArray.size_extract]; omega
  rw [write_eq_gen src base destAddr len hlen hsrc hin,
      readWithPadding_eq_extract _ readAddr
        (by rw [ByteArray.size_append, ByteArray.size_append, hbsz, hszl]; omega),
      extract_append_left _ _ _ _ (by rw [ByteArray.size_append, hbsz, hszl]; omega),
      extract_append_left _ _ _ _ (by rw [hbsz]; omega),
      extract_prefix _ _ _ _ (by omega),
      ← readWithPadding_eq_extract _ readAddr (by omega)]

/-- **Read below an arbitrary-length write, allowing extension.**  A 32-byte read strictly below
    `[destAddr, destAddr+len)` is unaffected even when the write extends past `base.size`. -/
theorem write_read_below_gen_extend (src base : ByteArray) (destAddr len readAddr : ℕ)
    (hlen : len ≠ 0) (hsrc : len ≤ src.size) (hdest : destAddr ≤ base.size)
    (hbelow : readAddr + 32 ≤ destAddr) :
    (src.write 0 base destAddr len).readWithPadding readAddr 32 =
      base.readWithPadding readAddr 32 := by
  by_cases hin : destAddr + len ≤ base.size
  · exact write_read_below_gen src base destAddr len readAddr hlen hsrc hin hbelow
  · have hext : base.size < destAddr + len := Nat.lt_of_not_ge hin
    rw [write_eq_gen_extend src base destAddr len hlen hsrc hdest hext]
    have hbasePrefix : (base.extract 0 destAddr).size = destAddr := by
      rw [ByteArray.size_extract]
      omega
    have hsrcPrefix : (src.extract 0 len).size = len := by
      rw [ByteArray.size_extract]
      omega
    rw [readWithPadding_eq_extract _ readAddr (by
      rw [ByteArray.size_append, hbasePrefix, hsrcPrefix]
      omega)]
    rw [extract_append_left _ _ _ _ (by rw [hbasePrefix]; omega)]
    rw [extract_prefix _ destAddr readAddr (readAddr + 32) hbelow]
    rw [← readWithPadding_eq_extract base readAddr (by omega)]

/-- **Readback of a write.**  Reading the 32-byte window just written returns the source's first
    word. -/
theorem write32_read_back (src base : ByteArray) (destAddr : ℕ)
    (hsrc : 32 ≤ src.size) (hlo : destAddr ≤ base.size) :
    (src.write 0 base destAddr 32).readWithPadding destAddr 32 = src.extract 0 32 := by
  have hbsz : (base.extract 0 destAddr).size = destAddr := by rw [ByteArray.size_extract]; omega
  have hsz32 : (src.extract 0 32).size = 32 := by rw [ByteArray.size_extract]; omega
  rw [write32_eq src base destAddr hsrc hlo,
      readWithPadding_eq_extract _ destAddr
        (by rw [ByteArray.size_append, ByteArray.size_append, hbsz, hsz32]; omega),
      extract_append_left _ _ _ _ (by rw [ByteArray.size_append, hbsz, hsz32]),
      extract_append_right' _ _ _ _ hbsz.symm (by rw [hbsz, hsz32])]

/-- Reading back a just-written `UInt256.toByteArray` word returns the whole word. -/
theorem toByteArray_write32_read_back
    (base : ByteArray) (word : UInt256) (off : Nat) (hoff : off ≤ base.size) :
    ((UInt256.toByteArray word).write 0 base off 32).readWithPadding off 32 =
      UInt256.toByteArray word := by
  rw [write32_read_back _ _ off (by rw [toByteArray_size]) hoff]
  rw [toByteArray_extract_all]

/-- `extract` of the right component of an append, for a window past the left component. -/
theorem extract_append_right_window (A B : ByteArray) (i j : ℕ) (h : A.size ≤ i) :
    (A ++ B).extract i j = B.extract (i - A.size) (j - A.size) := by
  apply ByteArray.ext
  simp only [ByteArray.data_extract, ByteArray.data_append,
    Array.extract_append_of_size_left_le_start h, show A.data.size = A.size from rfl]

/-- **Boundary-spanning extract of an append.**  A window `[i, j)` with `i ≤ |A| ≤ j` reads the
    tail of `A` followed by the head of `B`. -/
theorem extract_append_span (A B : ByteArray) (i j : ℕ) (hi : i ≤ A.size) (hj : A.size ≤ j) :
    (A ++ B).extract i j = A.extract i A.size ++ B.extract 0 (j - A.size) := by
  apply ByteArray.ext
  simp only [ByteArray.data_extract, ByteArray.data_append]
  rw [Array.extract_append]
  congr 1
  · exact Array.extract_eq_of_size_le_stop hj
  · rw [show A.data.size = A.size from rfl]; congr 1; omega

/-- `extract` composition for `ByteArray` (lifts `Array.extract_extract`). -/
theorem extract_extract_BA (b : ByteArray) (s e s' e' : ℕ) :
    (b.extract s e).extract s' e' = b.extract (s + s') (min (s + e') e) := by
  apply ByteArray.ext; simp only [ByteArray.data_extract, Array.extract_extract]

/-- **Non-overlap read above a write.**  A 32-byte read at `readAddr ≥ destAddr+32` (within bounds)
    is unaffected by a write at `destAddr`. -/
theorem write32_read_above (src base : ByteArray) (destAddr readAddr : ℕ)
    (hsrc : 32 ≤ src.size) (hlo : destAddr ≤ base.size)
    (habove : destAddr + 32 ≤ readAddr) (hin : readAddr + 32 ≤ base.size) :
    (src.write 0 base destAddr 32).readWithPadding readAddr 32 = base.readWithPadding readAddr 32 := by
  have hbsz : (base.extract 0 destAddr).size = destAddr := by rw [ByteArray.size_extract]; omega
  have hsz32 : (src.extract 0 32).size = 32 := by rw [ByteArray.size_extract]; omega
  have hcsz : (base.extract (destAddr + 32) base.size).size = base.size - (destAddr + 32) := by
    rw [ByteArray.size_extract]; omega
  have habsz : (base.extract 0 destAddr ++ src.extract 0 32).size = destAddr + 32 := by
    rw [ByteArray.size_append, hbsz, hsz32]
  rw [write32_eq src base destAddr hsrc hlo,
      readWithPadding_eq_extract _ readAddr
        (by rw [ByteArray.size_append, habsz, hcsz]; omega),
      readWithPadding_eq_extract _ readAddr (by omega),
      extract_append_right_window _ _ _ _ (by rw [habsz]; omega), habsz,
      extract_extract_BA,
      show destAddr + 32 + (readAddr - (destAddr + 32)) = readAddr from by omega,
      show min (destAddr + 32 + (readAddr + 32 - (destAddr + 32))) base.size = readAddr + 32 from by
        omega]

/-- Read back a prefix of a 32-byte write. -/
theorem write32_read_prefix_len (src base : ByteArray) (dest len : Nat)
    (hsrc : 32 ≤ src.size) (hlo : dest ≤ base.size) (hlen : len ≤ 32)
    (hpos : 0 < len) (hlen64 : len < 2 ^ 64) :
    (src.write 0 base dest 32).readWithPadding dest len = src.extract 0 len := by
  have hbsz : (base.extract 0 dest).size = dest := by rw [ByteArray.size_extract]; omega
  have hsz32 : (src.extract 0 32).size = 32 := by rw [ByteArray.size_extract]; omega
  rw [write32_eq src base dest hsrc hlo]
  rw [readWithPadding_eq_extract' _ dest len hpos hlen64 (by
    rw [ByteArray.size_append, ByteArray.size_append, hbsz, hsz32]
    omega)]
  rw [extract_append_left _ _ _ _ (by rw [ByteArray.size_append, hbsz, hsz32]; omega)]
  rw [extract_append_right_window _ _ _ _ (by rw [hbsz])]
  rw [hbsz]
  rw [show dest - dest = 0 by omega, show dest + len - dest = len by omega]
  rw [extract_extract_BA]
  rw [show 0 + 0 = 0 by omega, show min (0 + len) 32 = len by omega]

/-- A variable-length read below a 32-byte write is unaffected. -/
theorem write32_read_below_len (src base : ByteArray) (dest read len : Nat)
    (hsrc : 32 ≤ src.size) (hlo : dest ≤ base.size)
    (hbelow : read + len ≤ dest) (hin : read + len ≤ base.size)
    (hpos : 0 < len) (hlen64 : len < 2 ^ 64) :
    (src.write 0 base dest 32).readWithPadding read len = base.readWithPadding read len := by
  have hbsz : (base.extract 0 dest).size = dest := by rw [ByteArray.size_extract]; omega
  have hsz32 : (src.extract 0 32).size = 32 := by rw [ByteArray.size_extract]; omega
  rw [write32_eq src base dest hsrc hlo]
  rw [readWithPadding_eq_extract' _ read len hpos hlen64 (by
    rw [ByteArray.size_append, ByteArray.size_append, hbsz, hsz32]
    omega)]
  rw [extract_append_left _ _ _ _ (by rw [ByteArray.size_append, hbsz, hsz32]; omega)]
  rw [extract_append_left _ _ _ _ (by rw [hbsz]; omega)]
  rw [extract_prefix _ _ _ _ (by omega)]
  rw [← readWithPadding_eq_extract' base read len hpos hlen64 hin]

/-- A variable-length in-bounds read below a 32-byte write is unaffected. -/
theorem write32_read_below_len_unbounded (src base : ByteArray) (dest read len : Nat)
    (hsrc : 32 ≤ src.size) (hlo : dest ≤ base.size)
    (hbelow : read + len ≤ dest) (hin : read + len ≤ base.size)
    (hpos : 0 < len) :
    (src.write 0 base dest 32).readWithPadding read len = base.readWithPadding read len := by
  have hbsz : (base.extract 0 dest).size = dest := by rw [ByteArray.size_extract]; omega
  have hsz32 : (src.extract 0 32).size = 32 := by rw [ByteArray.size_extract]; omega
  rw [write32_eq src base dest hsrc hlo]
  rw [readWithPadding_eq_extract_unbounded _ read len hpos (by
    rw [ByteArray.size_append, ByteArray.size_append, hbsz, hsz32]
    omega)]
  rw [extract_append_left _ _ _ _ (by rw [ByteArray.size_append, hbsz, hsz32]; omega)]
  rw [extract_append_left _ _ _ _ (by rw [hbsz]; omega)]
  rw [extract_prefix _ _ _ _ (by omega)]
  rw [← readWithPadding_eq_extract_unbounded base read len hpos hin]

/-- A variable-length read above a 32-byte write is unaffected. -/
theorem write32_read_above_len (src base : ByteArray) (dest read len : Nat)
    (hsrc : 32 ≤ src.size) (hlo : dest ≤ base.size)
    (habove : dest + 32 ≤ read) (hin : read + len ≤ base.size)
    (hpos : 0 < len) (hlen64 : len < 2 ^ 64) :
    (src.write 0 base dest 32).readWithPadding read len = base.readWithPadding read len := by
  have hbsz : (base.extract 0 dest).size = dest := by rw [ByteArray.size_extract]; omega
  have hsz32 : (src.extract 0 32).size = 32 := by rw [ByteArray.size_extract]; omega
  have hcsz : (base.extract (dest + 32) base.size).size = base.size - (dest + 32) := by
    rw [ByteArray.size_extract]; omega
  have habsz : (base.extract 0 dest ++ src.extract 0 32).size = dest + 32 := by
    rw [ByteArray.size_append, hbsz, hsz32]
  rw [write32_eq src base dest hsrc hlo]
  rw [readWithPadding_eq_extract' _ read len hpos hlen64 (by
    rw [ByteArray.size_append, habsz, hcsz]
    omega)]
  rw [readWithPadding_eq_extract' base read len hpos hlen64 hin]
  rw [extract_append_right_window _ _ _ _ (by rw [habsz]; omega), habsz]
  rw [extract_extract_BA]
  rw [show dest + 32 + (read - (dest + 32)) = read by omega]
  rw [show min (dest + 32 + (read + len - (dest + 32))) base.size = read + len by omega]

/-- **Append-shaped write at memory end.**  A nonempty write from source offset `0` to
    destination offset `base.size` appends the requested source prefix. -/
theorem write_at_end_eq (src base : ByteArray) (len : ℕ)
    (hlen : len ≠ 0) (hsrc : len ≤ src.size) :
    src.write 0 base base.size len = base ++ src.extract 0 len := by
  apply ByteArray.ext
  unfold ByteArray.write
  rw [if_neg hlen, if_neg (show ¬ (0 ≥ src.size) from by omega)]
  simp only [ByteArray.data_copySlice, ByteArray.data_append, ByteArray.data_extract]
  have hcopy : min len (src.size - 0) = len := by omega
  have htail : min base.size (base.size + len) - (base.size + len) = 0 := by omega
  have hgap : base.size - base.size = 0 := by omega
  rw [hcopy, htail, hgap]
  rw [show (ByteArray.zeroes 0).data = (#[] : Array UInt8) from by
    rw [zeroes_zero (n := 0) (by rfl)]
    rfl]
  simp only [Array.append_empty, Nat.add_zero]
  rw [Array.extract_eq_self_of_le (by rfl : base.data.size ≤ base.size)]
  have hcopy2 : min len (src.data.size - 0) = len := by
    have : src.data.size = src.size := rfl
    omega
  rw [hcopy2]
  rw [show base.data.extract (base.size + len) = #[] from by
    apply Array.extract_eq_empty_of_le
    rw [show base.data.size = base.size from rfl]
    omega]
  simp

theorem write_at_end_eq_from (src base : ByteArray) (srcAddr len : ℕ)
    (hlen : len ≠ 0) (hsrc : srcAddr + len ≤ src.size) :
    src.write srcAddr base base.size len = base ++ src.extract srcAddr (srcAddr + len) := by
  apply ByteArray.ext
  unfold ByteArray.write
  rw [if_neg hlen, if_neg (show ¬ srcAddr ≥ src.size from by omega)]
  simp only [ByteArray.data_copySlice, ByteArray.data_append, ByteArray.data_extract]
  have hcopy : min len (src.size - srcAddr) = len := by omega
  have htail : min base.size (base.size + len) - (base.size + len) = 0 := by omega
  have hgap : base.size - base.size = 0 := by omega
  rw [hcopy, htail, hgap]
  rw [show (ByteArray.zeroes 0).data = (#[] : Array UInt8) from by
    rw [zeroes_zero (n := 0) (by rfl)]
    rfl]
  simp only [Array.append_empty, Nat.add_zero]
  rw [Array.extract_eq_self_of_le (by rfl : base.data.size ≤ base.size)]
  have hcopyData : min len (src.data.size - srcAddr) = len := by
    have : src.data.size = src.size := rfl
    omega
  rw [hcopyData]
  rw [show base.data.extract (base.size + len) = #[] from by
    apply Array.extract_eq_empty_of_le
    rw [show base.data.size = base.size from rfl]
    omega]
  simp

theorem write_end_size_from (src base : ByteArray) (srcAddr len : ℕ)
    (hlen : len ≠ 0) (hsrc : srcAddr + len ≤ src.size) :
    (src.write srcAddr base base.size len).size = base.size + len := by
  rw [write_at_end_eq_from src base srcAddr len hlen hsrc, ByteArray.size_append,
    ByteArray.size_extract]
  omega

theorem write_read_below_end_from (src base : ByteArray) (srcAddr len readAddr : ℕ)
    (hlen : len ≠ 0) (hsrc : srcAddr + len ≤ src.size) (hbelow : readAddr + 32 ≤ base.size) :
    (src.write srcAddr base base.size len).readWithPadding readAddr 32 =
      base.readWithPadding readAddr 32 := by
  rw [write_at_end_eq_from src base srcAddr len hlen hsrc]
  rw [readWithPadding_eq_extract _ readAddr (by rw [ByteArray.size_append, ByteArray.size_extract]; omega)]
  rw [extract_append_left _ _ _ _ (by omega)]
  exact (readWithPadding_eq_extract _ readAddr hbelow).symm

theorem write_end_extract_tail_from (src base : ByteArray) (srcAddr len : ℕ)
    (hlen : len ≠ 0) (hsrc : srcAddr + len ≤ src.size) :
    (src.write srcAddr base base.size len).extract base.size (base.size + len) =
      src.extract srcAddr (srcAddr + len) := by
  rw [write_at_end_eq_from src base srcAddr len hlen hsrc]
  rw [show base.size + len = base.size + (src.extract srcAddr (srcAddr + len)).size by
    rw [ByteArray.size_extract]
    omega]
  rw [extract_append_right]

theorem write32_read_span_end (src base : ByteArray) (readAddr : ℕ)
    (hsrc : src.size = 32) (hstart : readAddr ≤ base.size) (hspan : base.size ≤ readAddr + 32) :
    (src.write 0 base base.size 32).readWithPadding readAddr 32 =
      base.extract readAddr base.size ++ src.extract 0 (readAddr + 32 - base.size) := by
  rw [write_at_end_eq src base 32 (by decide) (by omega)]
  rw [readWithPadding_eq_extract _ readAddr (by
    rw [ByteArray.size_append, ByteArray.size_extract]
    omega)]
  rw [extract_append_span _ _ _ _ hstart hspan]
  rw [extract_extract_BA]
  rw [show min (0 + (readAddr + 32 - base.size)) 32 =
      readAddr + 32 - base.size by omega]

/-- Reading back a 32-byte word write, allowing the write to extend memory by a zero gap. -/
theorem toByteArray_write_read_back_of_gap (b : UInt256) (mem : ByteArray) (off : ℕ)
    (hgap : off - mem.size < USize.size) :
    ((UInt256.toByteArray b).write 0 mem off 32).readWithPadding off 32 =
      UInt256.toByteArray b := by
  by_cases hle : off ≤ mem.size
  · rw [write32_read_back _ _ off (by rw [toByteArray_size]) hle]
    rw [show 32 = (UInt256.toByteArray b).size by rw [toByteArray_size]]
    exact byteArray_extract_self _
  · have hge : mem.size ≤ off := by omega
    rw [toByteArray_write_eq _ _ off hge hgap]
    rw [readWithPadding_eq_extract _ off (by
      rw [ByteArray.size_append, ByteArray.size_append, ByteArray_zeroes_size,
        toByteArray_size]
      omega)]
    rw [extract_append_right_window
      (mem ++ ByteArray.zeroes (off - mem.size))
      (UInt256.toByteArray b) off (off + 32) (by
        rw [ByteArray.size_append, ByteArray_zeroes_size]
        omega)]
    rw [ByteArray.size_append, ByteArray_zeroes_size]
    rw [show off - (mem.size + (off - mem.size)) = 0 by omega,
      show off + 32 - (mem.size + (off - mem.size)) = 32 by omega]
    rw [show (UInt256.toByteArray b).extract 0 32 = UInt256.toByteArray b from by
      rw [show 32 = (UInt256.toByteArray b).size by rw [toByteArray_size]]
      exact byteArray_extract_self _]

/-- Reading below a 32-byte word write, allowing the write to extend memory by a zero gap. -/
theorem toByteArray_write_read_below_of_gap
    (b : UInt256) (mem : ByteArray) (off read : ℕ)
    (hread : read + 32 ≤ mem.size) (hbelow : read + 32 ≤ off)
    (hgap : off - mem.size < USize.size) :
    ((UInt256.toByteArray b).write 0 mem off 32).readWithPadding read 32 =
      mem.readWithPadding read 32 := by
  by_cases hle : off ≤ mem.size
  · exact write32_read_below _ _ off read (by rw [toByteArray_size]) hle hbelow
  · have hge : mem.size ≤ off := by omega
    rw [toByteArray_write_eq _ _ off hge hgap]
    rw [readWithPadding_eq_extract _ read (by
      rw [ByteArray.size_append, ByteArray.size_append, ByteArray_zeroes_size,
        toByteArray_size]
      omega)]
    rw [extract_append_left _ _ _ _ (by
      rw [ByteArray.size_append, ByteArray_zeroes_size]
      omega)]
    rw [extract_append_left _ _ _ _ hread]
    exact (readWithPadding_eq_extract _ read hread).symm

/-- Reading an arbitrary in-bounds window below a 32-byte word write is unaffected, even when
    the write extends memory by a zero gap. -/
theorem toByteArray_write_read_below_len_of_gap
    (b : UInt256) (mem : ByteArray) (off read len : ℕ)
    (hread : read + len ≤ mem.size) (hbelow : read + len ≤ off)
    (hpos : 0 < len) (hlen64 : len < 2 ^ 64)
    (hgap : off - mem.size < USize.size) :
    ((UInt256.toByteArray b).write 0 mem off 32).readWithPadding read len =
      mem.readWithPadding read len := by
  by_cases hle : off ≤ mem.size
  · exact write32_read_below_len _ _ off read len (by rw [toByteArray_size]) hle
      hbelow hread hpos hlen64
  · have hge : mem.size ≤ off := by omega
    rw [toByteArray_write_eq _ _ off hge hgap]
    rw [readWithPadding_eq_extract' _ read len hpos hlen64 (by
      rw [ByteArray.size_append, ByteArray.size_append, ByteArray_zeroes_size,
        toByteArray_size]
      omega)]
    rw [extract_append_left _ _ _ _ (by
      rw [ByteArray.size_append, ByteArray_zeroes_size]
      omega)]
    rw [extract_append_left _ _ _ _ hread]
    exact (readWithPadding_eq_extract' _ read len hpos hlen64 hread).symm

/-- An in-bounds read below a word write is unaffected for arbitrary read length. -/
theorem toByteArray_write_read_below_len_of_gap_unbounded
    (b : UInt256) (mem : ByteArray) (off read len : ℕ)
    (hread : read + len ≤ mem.size) (hbelow : read + len ≤ off)
    (hpos : 0 < len) (hgap : off - mem.size < USize.size) :
    ((UInt256.toByteArray b).write 0 mem off 32).readWithPadding read len =
      mem.readWithPadding read len := by
  by_cases hle : off ≤ mem.size
  · exact write32_read_below_len_unbounded _ _ off read len (by rw [toByteArray_size]) hle
      hbelow hread hpos
  · have hge : mem.size ≤ off := by omega
    rw [toByteArray_write_eq _ _ off hge hgap]
    rw [readWithPadding_eq_extract_unbounded _ read len hpos (by
      rw [ByteArray.size_append, ByteArray.size_append, ByteArray_zeroes_size,
        toByteArray_size]
      omega)]
    rw [extract_append_left _ _ _ _ (by
      rw [ByteArray.size_append, ByteArray_zeroes_size]
      omega)]
    rw [extract_append_left _ _ _ _ hread]
    exact (readWithPadding_eq_extract_unbounded _ read len hpos hread).symm

/-- Reading a window inside a 32-byte word write, allowing the write to extend memory by a zero
    gap. -/
theorem toByteArray_write_read_window_of_gap
    (b : UInt256) (mem : ByteArray) (off start len : Nat)
    (hwithin : start + len ≤ 32) (hpos : 0 < len) (hlen64 : len < 2 ^ 64)
    (hgap : off - mem.size < USize.size) :
    ((UInt256.toByteArray b).write 0 mem off 32).readWithPadding (off + start) len =
      (UInt256.toByteArray b).extract start (start + len) := by
  by_cases hle : off ≤ mem.size
  · have hprefix : (mem.extract 0 off).size = off := by
      rw [ByteArray.size_extract]
      omega
    have hword : ((UInt256.toByteArray b).extract 0 32).size = 32 := by
      rw [ByteArray.size_extract, toByteArray_size]
      omega
    rw [write32_eq _ _ off (by rw [toByteArray_size]) hle]
    rw [readWithPadding_eq_extract' _ (off + start) len hpos hlen64 (by
      rw [ByteArray.size_append, ByteArray.size_append, hprefix, hword]
      omega)]
    rw [extract_append_left _ _ _ _ (by rw [ByteArray.size_append, hprefix, hword]; omega)]
    rw [extract_append_right_window _ _ _ _ (by rw [hprefix]; omega), hprefix]
    rw [show off + start - off = start by omega,
      show off + start + len - off = start + len by omega]
    rw [extract_extract_BA]
    rw [show 0 + start = start by omega,
      show min (0 + (start + len)) 32 = start + len by omega]
  · have hge : mem.size ≤ off := by omega
    rw [toByteArray_write_eq _ _ off hge hgap]
    have hprefix :
        (mem ++ ByteArray.zeroes (off - mem.size)).size = off := by
      rw [ByteArray.size_append, ByteArray_zeroes_size]
      omega
    rw [readWithPadding_eq_extract' _ (off + start) len hpos hlen64 (by
      rw [ByteArray.size_append, hprefix, toByteArray_size]
      omega)]
    rw [extract_append_right_window _ _ _ _ (by rw [hprefix]; omega), hprefix]
    rw [show off + start - off = start by omega,
      show off + start + len - off = start + len by omega]

/-! ## 4. Two-word scratch memory for mapping-slot hashes -/

def wordAt0Mem (word : UInt256) (mem : ByteArray) : ByteArray :=
  (UInt256.toByteArray word).write 0 mem 0 32

def wordAt32Mem (word : UInt256) (mem : ByteArray) : ByteArray :=
  (UInt256.toByteArray word).write 0 mem 32 32

def twoWordHashMem (key slot : UInt256) (mem : ByteArray) : ByteArray :=
  wordAt32Mem slot (wordAt0Mem key mem)

theorem wordAt0Mem_read0 (word : UInt256) (mem : ByteArray) :
    (wordAt0Mem word mem).readWithPadding 0 32 = UInt256.toByteArray word := by
  unfold wordAt0Mem
  rw [write0_read_back_gen (UInt256.toByteArray word) mem 32
    (by norm_num)
    (by rw [toByteArray_size])
    (by norm_num)]
  rw [toByteArray_extract_all]

theorem wordAt0Mem_keccak_word (word : UInt256) (mem : ByteArray) :
    UInt256.ofNat
      (fromByteArrayBigEndian (KEC ((wordAt0Mem word mem).readWithPadding 0 32))) =
    UInt256.ofNat (fromByteArrayBigEndian (KEC (UInt256.toByteArray word))) := by
  rw [wordAt0Mem_read0]

theorem writeWord_size_of_96 (base : ByteArray) (w : UInt256) (dest : ℕ)
    (hbase : base.size = 96) (hdest : dest + 32 ≤ 96) :
    ((UInt256.toByteArray w).write 0 base dest 32).size = 96 := by
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by rw [hbase]; omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
    ByteArray.size_extract, ByteArray.size_extract, hbase, toByteArray_size]
  omega

theorem wordAt0Mem_size_96 {mem : ByteArray} (word : UInt256) (hmem : mem.size = 96) :
    (wordAt0Mem word mem).size = 96 := by
  unfold wordAt0Mem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by rw [hmem]; omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
    ByteArray.size_extract, ByteArray.size_extract, hmem, toByteArray_size]
  omega

theorem wordAt32Mem_size_96 {mem : ByteArray} (word : UInt256) (hmem : mem.size = 96) :
    (wordAt32Mem word mem).size = 96 := by
  unfold wordAt32Mem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by rw [hmem]; omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
    ByteArray.size_extract, ByteArray.size_extract, hmem, toByteArray_size]
  omega

theorem twoWordHashMem_size_96 {mem : ByteArray} (key slot : UInt256)
    (hmem : mem.size = 96) :
    (twoWordHashMem key slot mem).size = 96 := by
  unfold twoWordHashMem
  exact wordAt32Mem_size_96 slot (wordAt0Mem_size_96 key hmem)

theorem twoWordHashMem_read0 {mem : ByteArray} (key slot : UInt256)
    (hmem : mem.size = 96) :
    (twoWordHashMem key slot mem).readWithPadding 0 32 =
      UInt256.toByteArray key := by
  unfold twoWordHashMem wordAt32Mem
  rw [write32_read_below _ _ 32 0 (by rw [toByteArray_size])
      (by rw [wordAt0Mem_size_96 key hmem]; omega) (by omega)]
  unfold wordAt0Mem
  rw [write32_read_back _ _ _ (by rw [toByteArray_size]) (by rw [hmem]; omega)]
  apply ByteArray.ext
  rw [ByteArray.data_extract]
  exact Array.extract_eq_self_of_le (by
    change (UInt256.toByteArray key).size ≤ 32
    rw [toByteArray_size])

theorem twoWordHashMem_read32 {mem : ByteArray} (key slot : UInt256)
    (hmem : mem.size = 96) :
    (twoWordHashMem key slot mem).readWithPadding 32 32 =
      UInt256.toByteArray slot := by
  unfold twoWordHashMem wordAt32Mem
  rw [write32_read_back _ _ _ (by rw [toByteArray_size])
      (by rw [wordAt0Mem_size_96 key hmem]; omega)]
  apply ByteArray.ext
  rw [ByteArray.data_extract]
  exact Array.extract_eq_self_of_le (by
    change (UInt256.toByteArray slot).size ≤ 32
    rw [toByteArray_size])

theorem twoWordHashMem_read64 {mem : ByteArray} (key slot : UInt256)
    (hmem : mem.size = 96)
    (hread64 : mem.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩) :
    (twoWordHashMem key slot mem).readWithPadding 64 32 =
      UInt256.toByteArray ⟨128⟩ := by
  unfold twoWordHashMem wordAt32Mem
  rw [write32_read_above _ _ 32 64 (by rw [toByteArray_size])
      (by rw [wordAt0Mem_size_96 key hmem]; omega) (by omega)
      (by rw [wordAt0Mem_size_96 key hmem])]
  unfold wordAt0Mem
  rw [write32_read_above _ _ 0 64 (by rw [toByteArray_size]) (by rw [hmem]; omega)
      (by omega) (by rw [hmem])]
  exact hread64

set_option maxHeartbeats 800000 in
theorem twoWordHashMem_read0_64 {mem : ByteArray} (key slot : UInt256)
    (hmem : mem.size = 96) :
    (twoWordHashMem key slot mem).readWithPadding 0 64 =
      UInt256.toByteArray key ++ UInt256.toByteArray slot := by
  rw [readWithPadding_eq_extract' _ 0 64 (by norm_num) (by norm_num)
      (by rw [twoWordHashMem_size_96 key slot hmem]; omega)]
  have hleft :
      (twoWordHashMem key slot mem).extract 0 32 = UInt256.toByteArray key := by
    rw [← readWithPadding_eq_extract _ 0
        (by rw [twoWordHashMem_size_96 key slot hmem]; omega),
      twoWordHashMem_read0 key slot hmem]
  have hright :
      (twoWordHashMem key slot mem).extract 32 64 = UInt256.toByteArray slot := by
    rw [← readWithPadding_eq_extract _ 32
        (by rw [twoWordHashMem_size_96 key slot hmem]; omega),
      twoWordHashMem_read32 key slot hmem]
  rw [show (twoWordHashMem key slot mem).extract 0 64 =
      (twoWordHashMem key slot mem).extract 0 32 ++
        (twoWordHashMem key slot mem).extract 32 64 by
      rw [ByteArray.extract_append_extract]
      norm_num]
  rw [hleft, hright]

/-! ## 5. `RETURN`/ABI encoding: `UInt256.toByteArray` as the big-endian word list -/

/-- **`toByteArray` is the 32-byte big-endian list.**  `UInt256.toByteArray v` (the EVM
    `MSTORE`/`RETURN` word, with the `ByteArray.zeroes` leading pad) equals the *concrete*
    `EVM.Word.toBytesBE v` (`List.replicate`-padded), as `ByteArray`s.  The bridge between the
    memory and pure-ABI worlds; the leading zero padding cancels. -/
theorem toByteArray_eq_toBytesBE (v : UInt256) :
    UInt256.toByteArray v = ⟨(EVM.Word.toBytesBE v).toArray⟩ := by
  have hb : (BE v.toNat).size ≤ 32 := by
    apply BE_le; have := v.val.isLt; simp [UInt256.size, UInt256.toNat]
  apply ByteArray.ext; apply Array.toList_inj.mp
  rw [show (((EVM.Word.toBytesBE v).toArray).toList) = EVM.Word.toBytesBE v from by simp]
  unfold UInt256.toByteArray EVM.Word.toBytesBE
  rw [ByteArray.data_append, Array.toList_append, byteArray_zeroes_toList,
      show ((BE v.toNat).data.toList) = toBytesBigEndian v.toNat from by simp [BE]]
  rw [show (BE v.toNat).size = (toBytesBigEndian v.toNat).length from by simp [BE]]
  rfl

/-- Turning `EVM.Word.toBytesBE` into a `ByteArray` gives the same 32-byte word encoding as
    `UInt256.toByteArray`. -/
theorem word_toBytesBE_toByteArray_eq_toByteArray (w : UInt256) :
    (EVM.Word.toBytesBE w).toByteArray = UInt256.toByteArray w := by
  rw [toByteArray_eq_toBytesBE]
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp

/-- `EVM.Word.toBytesBE` as a `ByteArray` is 32 bytes. -/
theorem word_toBytesBE_toByteArray_size (w : UInt256) :
    (EVM.Word.toBytesBE w).toByteArray.size = 32 := by
  rw [word_toBytesBE_toByteArray_eq_toByteArray, toByteArray_size]

theorem word_toBytesBE_inj {a b : UInt256}
    (h : EVM.Word.toBytesBE a = EVM.Word.toBytesBE b) : a = b := by
  apply u256_inj
  have ha :
      fromBytesBigEndian (EVM.Word.toBytesBE a) = a.toNat := by
    have hba := congrArg fromByteArrayBigEndian (word_toBytesBE_toByteArray_eq_toByteArray a)
    simpa [fromByteArrayBigEndian, byteArray_toList_eq] using
      hba.trans (fromByteArrayBigEndian_toByteArray a)
  have hb :
      fromBytesBigEndian (EVM.Word.toBytesBE b) = b.toNat := by
    have hbb := congrArg fromByteArrayBigEndian (word_toBytesBE_toByteArray_eq_toByteArray b)
    simpa [fromByteArrayBigEndian, byteArray_toList_eq] using
      hbb.trans (fromByteArrayBigEndian_toByteArray b)
  rw [← ha, ← hb, h]

/-! ## 6. `CALLDATALOAD`/`SHR` selector extraction (reusable byte arithmetic) -/

/-- `fromBytes'` (little-endian) of an append splits at the byte boundary. -/
theorem fromBytes'_append (a b : List UInt8) :
    fromBytes' (a ++ b) = fromBytes' a + 2 ^ (8 * a.length) * fromBytes' b := by
  induction a with
  | nil => simp [fromBytes']
  | cons x xs ih =>
    simp only [List.cons_append, fromBytes', ih, List.length_cons]
    rw [show 8 * (xs.length + 1) = 8 + 8 * xs.length from by ring, pow_add]; ring

theorem fromBytesBigEndian_append_zeros (l : List UInt8) (k : Nat) :
    fromBytesBigEndian (l ++ List.replicate k 0) =
      fromBytesBigEndian l * 2 ^ (8 * k) := by
  unfold fromBytesBigEndian Function.comp
  rw [List.reverse_append, List.reverse_replicate, fromBytes'_append, fromBytes'_replicate_zero]
  simp [Nat.mul_comm]

/-- Big-endian division drops the low `|l2|` bytes. -/
theorem fromBytesBigEndian_append_div (l1 l2 : List UInt8) :
    fromBytesBigEndian (l1 ++ l2) / 2 ^ (8 * l2.length) = fromBytesBigEndian l1 := by
  unfold fromBytesBigEndian Function.comp
  rw [List.reverse_append, fromBytes'_append, List.length_reverse]
  have hlt : fromBytes' l2.reverse < 2 ^ (8 * l2.length) := by
    have := fromBytes'_le (bs := l2.reverse); rwa [List.length_reverse] at this
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]

theorem copySlice32_toList (cd : ByteArray) :
    (cd.copySlice 0 ByteArray.empty 0 32).data.toList = cd.data.toList.take 32 := by
  rw [ByteArray.data_copySlice]; simp [Array.toList_extract, List.extract]
theorem copySlice32_size (cd : ByteArray) :
    (cd.copySlice 0 ByteArray.empty 0 32).size = min 32 cd.size := by
  show (cd.copySlice 0 ByteArray.empty 0 32).data.size = min 32 cd.size
  rw [← Array.length_toList, copySlice32_toList, List.length_take, Array.length_toList]; rfl

/-- `readBytes cd 0 32` is the first 32 bytes of `cd`, right-padded with zeros to length 32. -/
theorem readBytes32_toList (cd : ByteArray) :
    (ByteArray.readBytes cd 0 32).data.toList
      = cd.data.toList.take 32 ++ List.replicate (32 - min 32 cd.size) 0 := by
  unfold ByteArray.readBytes
  rw [if_pos (by decide : (decide (0 < 2 ^ 64) && decide (32 < 2 ^ 64)) = true)]
  rw [ByteArray.toList_data_append, copySlice32_toList, byteArray_zeroes_toList, copySlice32_size]

set_option maxHeartbeats 800000 in
theorem readWithPadding_zero_toList_of_size_lt32 (b : ByteArray)
    (hpos : b.size ≠ 0) (hshort : b.size < 32) :
    (b.readWithPadding 0 32).toList =
      b.toList ++ List.replicate (32 - b.size) 0 := by
  unfold ByteArray.readWithPadding ByteArray.readWithoutPadding
  rw [if_neg (by omega : ¬ (0 : Nat) ≥ b.size)]
  change
    (b.extract 0 (0 + min 32 b.size) ++
        ByteArray.zeroes (32 - (b.extract 0 (0 + min 32 b.size)).size)).toList =
      b.toList ++ List.replicate (32 - b.size) 0
  rw [byteArray_toList_eq (_ ++ _), ByteArray.data_append, Array.toList_append]
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, List.drop_zero,
    min_eq_right (by omega : b.size ≤ 32)]
  rw [byteArray_toList_eq]
  rw [show 0 + b.size - 0 = b.data.toList.length by
    rw [Array.length_toList]
    have hsz : b.size = b.data.size := rfl
    omega]
  rw [List.take_length]
  have hreadSize : (b.extract 0 (0 + b.size)).size = b.size := by
    rw [ByteArray.size_extract]
    omega
  rw [hreadSize]
  rw [byteArray_zeroes_toList]

theorem readBytes32_len (cd : ByteArray) :
    (ByteArray.readBytes cd 0 32).data.toList.length = 32 := by
  rw [readBytes32_toList, List.length_append, List.length_take, List.length_replicate]
  have : min 32 cd.data.toList.length = min 32 cd.size := by rw [Array.length_toList]; rfl
  omega

/-- **EVM selector extraction.**  `(uInt256OfByteArray (readBytes cd 0 32)) >>> 224` — the EVM's
    `CALLDATALOAD; PUSH 0xe0; SHR` — equals the big-endian number of `cd`'s first four bytes
    (for `4 ≤ cd.size`). -/
theorem selector_toNat (cd : ByteArray) (h : 4 ≤ cd.size) :
    (UInt256.shiftRight (uInt256OfByteArray (ByteArray.readBytes cd 0 32)) ⟨224⟩).toNat
      = fromBytesBigEndian (cd.data.toList.take 4) := by
  have hlen := readBytes32_len cd
  have hV : fromBytes' (ByteArray.readBytes cd 0 32).data.toList.reverse < 2 ^ 256 := by
    have := fromBytes'_le (bs := (ByteArray.readBytes cd 0 32).data.toList.reverse)
    rwa [List.length_reverse, hlen] at this
  unfold UInt256.shiftRight uInt256OfByteArray
  rw [if_neg (by decide : ¬ ((⟨224⟩ : UInt256).val ≥ 256))]
  show ((UInt256.ofNat _).val >>> (⟨224⟩ : UInt256).val).val = _
  rw [Fin.shiftRight_val]
  show (UInt256.ofNat _).val.val >>> (224 : ℕ) = _
  rw [Nat.shiftRight_eq_div_pow]
  show (fromBytes' _ % UInt256.size) / 2 ^ 224 = _
  rw [show UInt256.size = 2 ^ 256 from rfl, Nat.mod_eq_of_lt hV]
  show fromBytesBigEndian (ByteArray.readBytes cd 0 32).data.toList / 2 ^ 224 = _
  conv_lhs => rw [← List.take_append_drop 4 (ByteArray.readBytes cd 0 32).data.toList]
  rw [show (224 : ℕ) = 8 * ((ByteArray.readBytes cd 0 32).data.toList.drop 4).length from by
        rw [List.length_drop, hlen], fromBytesBigEndian_append_div]
  congr 1
  have h4 : 4 ≤ cd.data.toList.length := by rw [Array.length_toList]; exact h
  rw [readBytes32_toList, List.take_append_of_le_length (by rw [List.length_take]; omega),
      List.take_take, show min 4 32 = 4 from rfl]

/-! ## 7. Generic `MLOAD` word-value helper -/

/-- Simplify the value pushed by `MLOAD` when the offset is in bounds. -/
theorem mloadValue_eq_readWithPadding_of_lt_size
    (mem : ByteArray) (off : UInt256) (memSize : Nat)
    (hsize : mem.size = memSize) (hmem : off.toNat < memSize) :
    (if off.toNat ≥ mem.size then ⟨0⟩
     else UInt256.ofNat (fromByteArrayBigEndian (mem.readWithPadding off.toNat 32))) =
      UInt256.ofNat (fromByteArrayBigEndian (mem.readWithPadding off.toNat 32)) := by
  rw [if_neg (by rw [hsize]; omega)]

/-- Simplify the value pushed by `MLOAD` when the 32-byte memory read is known. -/
theorem mloadWordValue_of_readWithPadding {mem : ByteArray} {off v : UInt256}
    (hmem : off.toNat < mem.size)
    (hread : mem.readWithPadding off.toNat 32 = UInt256.toByteArray v) :
    (if off.toNat ≥ mem.size then ⟨0⟩
     else UInt256.ofNat (fromByteArrayBigEndian (mem.readWithPadding off.toNat 32))) = v := by
  rw [if_neg (by omega), hread, fromByteArrayBigEndian_toByteArray,
    u256_ofNat_toNat]

/-! ## 8. ABI calldata decode coupling (shared by every contract with arguments) -/

/-- `uInt256OfByteArray` is the big-endian decode then `ofNat`. -/
theorem uInt256OfByteArray_eq (arr : ByteArray) :
    uInt256OfByteArray arr = UInt256.ofNat (fromByteArrayBigEndian arr) := by
  unfold uInt256OfByteArray fromByteArrayBigEndian fromBytesBigEndian
  rw [byteArray_toList_eq]; rfl

theorem uInt256OfByteArray_readWithPadding_zero_low_zero (b : ByteArray)
    (hpos : b.size ≠ 0) (hshort : b.size < 32) :
    (uInt256OfByteArray (b.readWithPadding 0 32)).toNat %
        2 ^ (8 * (32 - b.size)) = 0 := by
  have hlist := readWithPadding_zero_toList_of_size_lt32 b hpos hshort
  have hlen : (b.readWithPadding 0 32).toList.length = 32 := by
    rw [hlist, List.length_append, List.length_replicate]
    rw [byteArray_toList_eq, Array.length_toList]
    have hsz : b.size = b.data.size := rfl
    omega
  rw [uInt256OfByteArray_eq]
  have hlt :
      fromByteArrayBigEndian (b.readWithPadding 0 32) < UInt256.size := by
    unfold fromByteArrayBigEndian fromBytesBigEndian
    have hle := fromBytes'_le (bs := (b.readWithPadding 0 32).data.toList.reverse)
    rw [List.length_reverse, ← byteArray_toList_eq, hlen] at hle
    simpa [UInt256.size] using hle
  rw [ulit_toNat' _ hlt]
  unfold fromByteArrayBigEndian fromBytesBigEndian Function.comp
  rw [hlist]
  rw [List.reverse_append, List.reverse_replicate, fromBytes'_append,
    fromBytes'_replicate_zero]
  simp only [List.length_replicate, zero_add]
  exact Nat.mul_mod_right _ _

theorem fromBytes'_inj_of_length {xs ys : List UInt8}
    (hlen : xs.length = ys.length)
    (h : fromBytes' xs = fromBytes' ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => rfl
      | cons _ _ => simp at hlen
  | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          simp at hlen
          unfold fromBytes' at h
          have hx : x.toFin.val < 2 ^ 8 := x.toFin.isLt
          have hy : y.toFin.val < 2 ^ 8 := y.toFin.isLt
          have hheadNat : x.toFin.val = y.toFin.val := by
            have hmod := congrArg (fun n => n % 2 ^ 8) h
            omega
          have htail : fromBytes' xs = fromBytes' ys := by
            have hdiv := congrArg (fun n => n / 2 ^ 8) h
            omega
          have hxy : x = y := UInt8.toNat_inj.mp hheadNat
          rw [hxy]
          congr
          exact ih hlen htail

theorem fromBytesBigEndian_inj_of_length {xs ys : List UInt8}
    (hlen : xs.length = ys.length)
    (h : fromBytesBigEndian xs = fromBytesBigEndian ys) : xs = ys := by
  unfold fromBytesBigEndian at h
  apply List.reverse_injective
  apply fromBytes'_inj_of_length
  · simp [hlen]
  · exact h

theorem toBytesBE_uInt256OfByteArray_of_size {arr : ByteArray}
    (hsize : arr.size = 32) :
    EVM.Word.toBytesBE (uInt256OfByteArray arr) = arr.toList := by
  apply fromBytesBigEndian_inj_of_length
  · rw [show (EVM.Word.toBytesBE (uInt256OfByteArray arr)).length = 32 by
        simpa using word_toBytesBE_toByteArray_size (uInt256OfByteArray arr)]
    simpa [byteArray_toList_eq] using hsize.symm
  · have hleft :
        fromBytesBigEndian (EVM.Word.toBytesBE (uInt256OfByteArray arr)) =
          (uInt256OfByteArray arr).toNat := by
      have h := congrArg fromByteArrayBigEndian
        (word_toBytesBE_toByteArray_eq_toByteArray (uInt256OfByteArray arr))
      simpa [fromByteArrayBigEndian, byteArray_toList_eq] using
        h.trans (fromByteArrayBigEndian_toByteArray (uInt256OfByteArray arr))
    have hright : (uInt256OfByteArray arr).toNat = fromBytesBigEndian arr.toList := by
      rw [uInt256OfByteArray_eq]
      unfold fromByteArrayBigEndian
      have hlen : arr.toList.length = 32 := by
        simpa [byteArray_toList_eq] using hsize
      have hlt : fromBytesBigEndian arr.toList < UInt256.size := by
        unfold fromBytesBigEndian
        have hle := fromBytes'_le (bs := arr.toList.reverse)
        rw [List.length_reverse, hlen] at hle
        simpa [UInt256.size] using hle
      simpa [fromByteArrayBigEndian, byteArray_toList_eq] using
        (ulit_toNat' (fromBytesBigEndian arr.toList) hlt)
    rw [hleft, hright]

theorem toBytesBE_keccak_uInt256OfByteArray (b : ByteArray) :
    EVM.Word.toBytesBE (uInt256OfByteArray (KEC b)) = (KEC b).toList :=
  toBytesBE_uInt256OfByteArray_of_size (keccak_size b)

/-- `readBytes cd off 32` is `cd`'s bytes `[off, off+32)` when `cd` has at least `off+32` bytes. -/
theorem readBytes_at_toList (cd : ByteArray) (off : ℕ) (hsz : off + 32 ≤ cd.size)
    (hoff : off < 2 ^ 64) :
    (ByteArray.readBytes cd off 32).data.toList = (cd.data.toList.drop off).take 32 := by
  have hcopy : (cd.copySlice off ByteArray.empty 0 32).data = cd.data.extract off (off + 32) := by
    rw [ByteArray.data_copySlice]; simp
  have hcl : (cd.copySlice off ByteArray.empty 0 32).data.toList = (cd.data.toList.drop off).take 32 := by
    rw [hcopy, Array.toList_extract]; rw [List.extract_eq_take_drop]; congr 1; omega
  have hds : cd.data.size = cd.size := rfl
  have hcsize : (cd.copySlice off ByteArray.empty 0 32).size = 32 := by
    show (cd.copySlice off ByteArray.empty 0 32).data.size = 32
    rw [← Array.length_toList, hcl, List.length_take, List.length_drop, Array.length_toList]; omega
  unfold ByteArray.readBytes
  rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hoff, by decide⟩)]
  change (cd.copySlice off ByteArray.empty 0 32 ++
      ByteArray.zeroes (32 - (cd.copySlice off ByteArray.empty 0 32).size)).data.toList =
    (cd.data.toList.drop off).take 32
  rw [ByteArray.data_append, Array.toList_append, hcl, byteArray_zeroes_toList, hcsize]
  simp

theorem readBytes_at_toList_any (cd : ByteArray) (off : ℕ) (hsz : off + 32 ≤ cd.size) :
    (ByteArray.readBytes cd off 32).data.toList = (cd.data.toList.drop off).take 32 := by
  by_cases hoff : off < 2 ^ 64
  · exact readBytes_at_toList cd off hsz hoff
  · unfold ByteArray.readBytes
    rw [if_neg (by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      intro h
      exact hoff h.1)]
    have hlen : ((cd.toList.drop off).take 32).length = 32 := by
      have htlen : cd.toList.length = cd.size := by
        rw [byteArray_toList_eq, Array.length_toList]
        rfl
      rw [List.length_take, List.length_drop, htlen]
      omega
    have hreadSize : (ByteArray.mk ((cd.toList.drop off).take 32).toArray).size = 32 := by
      change ((cd.toList.drop off).take 32).toArray.size = 32
      simp [hlen]
    change ((ByteArray.mk ((cd.toList.drop off).take 32).toArray) ++
        ByteArray.zeroes
          (32 - (ByteArray.mk ((cd.toList.drop off).take 32).toArray).size)).data.toList =
      (cd.data.toList.drop off).take 32
    rw [ByteArray.data_append, Array.toList_append, byteArray_zeroes_toList, hreadSize]
    simp [byteArray_toList_eq]

/-- The Stele decoder's word at byte offset `off` equals the EVM's `uInt256OfByteArray (readBytes off)`. -/
theorem decode_word_at_eq (cd : ByteArray) (off : ℕ) (hsz : off + 32 ≤ cd.size) (hoff : off < 2 ^ 64) :
    ABI.bytesToWord ((cd.toList.drop off).take 32)
      = uInt256OfByteArray (cd.readBytes off 32) := by
  rw [uInt256OfByteArray_eq]
  unfold ABI.bytesToWord fromByteArrayBigEndian
  congr 2
  rw [byteArray_toList_eq (cd.readBytes off 32), readBytes_at_toList _ _ hsz hoff]
  simp [byteArray_toList_eq]

/-- Decoding 32 bytes as an ABI word and writing it back big-endian returns the same 32 bytes. -/
theorem toBytesBE_bytesToWord_of_length {bs : List UInt8}
    (hlen : bs.length = 32) :
    EVM.Word.toBytesBE (ABI.bytesToWord bs) = bs := by
  apply fromBytesBigEndian_inj_of_length
  · rw [show (EVM.Word.toBytesBE (ABI.bytesToWord bs)).length = 32 by
        simpa using word_toBytesBE_toByteArray_size (ABI.bytesToWord bs), hlen]
  · have hleft :
        fromBytesBigEndian (EVM.Word.toBytesBE (ABI.bytesToWord bs)) =
          (ABI.bytesToWord bs).toNat := by
      have h := congrArg fromByteArrayBigEndian
        (word_toBytesBE_toByteArray_eq_toByteArray (ABI.bytesToWord bs))
      simpa [fromByteArrayBigEndian, byteArray_toList_eq] using
        h.trans (fromByteArrayBigEndian_toByteArray (ABI.bytesToWord bs))
    have hright : (ABI.bytesToWord bs).toNat = fromBytesBigEndian bs := by
      unfold ABI.bytesToWord
      have hlt : fromBytesBigEndian bs < UInt256.size := by
        unfold fromBytesBigEndian
        have hle := fromBytes'_le (bs := bs.reverse)
        rw [List.length_reverse, hlen] at hle
        simpa [UInt256.size] using hle
      simpa [fromByteArrayBigEndian, byteArray_toList_eq] using
        (ulit_toNat' (fromBytesBigEndian bs) hlt)
    rw [hleft, hright]

theorem decode_word_at_eq_any (cd : ByteArray) (off : ℕ) (hsz : off + 32 ≤ cd.size) :
    ABI.bytesToWord ((cd.toList.drop off).take 32)
      = uInt256OfByteArray (cd.readBytes off 32) := by
  rw [uInt256OfByteArray_eq]
  unfold ABI.bytesToWord fromByteArrayBigEndian
  congr 2
  rw [byteArray_toList_eq (cd.readBytes off 32), readBytes_at_toList_any _ _ hsz]
  simp [byteArray_toList_eq]

/-! ## 9. Mapping storage-slot and load coupling

Solidity stores `mapping[key]` at base slot `s` in `keccak256(key ‖ s)` (each a 32-byte big-endian
word); the Stele layout (`Stele.SolidityLayout`) computes exactly
`uInt256OfByteArray (KEC (keyWord.toByteArray ++ s.toByteArray))`.  The EVM bytecode writes the key
and slot into scratch memory and runs `KECCAK256`, and `RD.keccak256` pushes
`UInt256.ofNat (fromByteArrayBigEndian (KEC …))`.  These lemmas bridge the two representations so a
mapping `SLOAD`/`SSTORE` at the EVM-computed slot couples to the Stele storage ref's slot, and
`RD.sload`'s pushed value couples to the Stele `storageLoad`.  The byte-preimage (that the scratch
memory reads back as `key ++ slot`) and the partial-slot store decoding are reused from the existing
memory/`storageLocStore` lemmas; these supply the mapping-specific keccak-slot identities. -/

/-- The slot word an EVM `KECCAK256` pushes (`RD.keccak256`'s result — the big-endian decode of the
    hash) is exactly the Stele layout's mapping-slot interpretation `uInt256OfByteArray (KEC …)`. -/
theorem keccakSlot_eq (b : ByteArray) :
    UInt256.ofNat (fromByteArrayBigEndian (KEC b)) = uInt256OfByteArray (KEC b) :=
  (uInt256OfByteArray_eq _).symm

/-- **Single-mapping slot.**  The EVM `KECCAK256` over the 64-byte preimage `key ‖ baseSlot` (both
    32-byte big-endian words) yields the Stele layout slot for `mapping[key]` at base `baseSlot`. -/
theorem mappingSlot_single (key baseSlot : UInt256) :
    UInt256.ofNat (fromByteArrayBigEndian
        (KEC (key.toByteArray ++ baseSlot.toByteArray)))
      = uInt256OfByteArray (KEC (key.toByteArray ++ baseSlot.toByteArray)) :=
  keccakSlot_eq _


def expandedWords (aw offset size : UInt256) : UInt256 :=
  UInt256.ofNat (MachineState.M aw.toNat offset.toNat size.toNat)

def expansionCost (aw offset size : UInt256) : Nat :=
  Cₘ (expandedWords aw offset size) - Cₘ aw

def loadedWord (mem : ByteArray) (offset : UInt256) : UInt256 :=
  if offset.toNat ≥ mem.size then ⟨0⟩ else
    UInt256.ofNat (fromByteArrayBigEndian (mem.readWithPadding offset.toNat 32))

abbrev memoryWordActiveWords (aw offset : UInt256) : UInt256 :=
  UInt256.ofNat (MachineState.M aw.toNat offset.toNat 32)

abbrev memoryWordLoad (mem : ByteArray) (offset : UInt256) : UInt256 :=
  if offset.toNat ≥ mem.size then ⟨0⟩
  else UInt256.ofNat (fromByteArrayBigEndian (mem.readWithPadding offset.toNat 32))

/-- Equal memory suffixes give the same `MLOAD` anywhere in the suffix, even
when the read needs zero padding. -/
theorem memoryWordLoad_eq_of_suffix {a b : ByteArray} {start : Nat} {offset : UInt256}
    (above : start ≤ offset.toNat) (suffix : a.extract start a.size = b.extract start b.size) :
    memoryWordLoad a offset = memoryWordLoad b offset := by
  have sizes := congrArg ByteArray.size suffix
  simp only [ByteArray.size_extract, Nat.min_self] at sizes
  have sameRange : offset.toNat ≥ a.size ↔ offset.toNat ≥ b.size := by omega
  have window (m : ByteArray) :
      (m.extract start m.size).extract (offset.toNat - start) (offset.toNat + 32 - start) =
        m.extract offset.toNat (offset.toNat + 32) := by
    rw [extract_extract_BA, show start + (offset.toNat - start) = offset.toNat by omega,
      show start + (offset.toNat + 32 - start) = offset.toNat + 32 by omega]
    by_cases within : offset.toNat + 32 ≤ m.size
    · rw [min_eq_left within]
    · rw [min_eq_right (by omega)]
      apply ByteArray.ext
      simp only [ByteArray.data_extract]
      exact (Array.extract_eq_of_size_le_stop (by change m.size ≤ offset.toNat + 32; omega)).symm
  have bytes : a.readWithPadding offset.toNat 32 = b.readWithPadding offset.toNat 32 := by
    apply readWithPadding_eq_of_extract'_eq
    simp only [byteArray_extract'_eq_extract]
    rw [← window a, ← window b, suffix]
  simp only [memoryWordLoad, sameRange, bytes]

theorem MachineState_M_mul32_lt_of_bounds {s f l : Nat}
    (hs : s * 32 < UInt256.size) (hf : f + l + 31 < UInt256.size) :
    MachineState.M s f l * 32 < UInt256.size := by
  unfold MachineState.M
  split
  · exact hs
  · by_cases hle : s ≤ (f + l + 31) / 32
    · rw [Nat.max_eq_right hle]
      have hdiv := Nat.div_mul_le_self (f + l + 31) 32
      omega
    · rw [Nat.max_eq_left (Nat.le_of_not_ge hle)]
      exact hs

theorem MachineState_M_ge_left (s f l : Nat) : s ≤ MachineState.M s f l := by
  unfold MachineState.M
  split
  · rfl
  · exact Nat.le_max_left _ _

theorem UInt256_ofNat_M_mul32_lt (aw off : UInt256)
    (haw : aw.toNat * 32 < UInt256.size)
    (hoff : off.toNat + 32 + 31 < UInt256.size) :
    (UInt256.ofNat (MachineState.M aw.toNat off.toNat 32)).toNat * 32 <
      UInt256.size := by
  have hMmul := MachineState_M_mul32_lt_of_bounds haw hoff
  have hMlt : MachineState.M aw.toNat off.toNat 32 < UInt256.size := by
    omega
  rw [UInt256.toNat_ofNat_of_lt hMlt]
  exact hMmul

theorem UInt256_ofNat_M_toNat_ge (aw off : UInt256) {n : Nat}
    (hn : n ≤ aw.toNat)
    (haw : aw.toNat * 32 < UInt256.size)
    (hoff : off.toNat + 32 + 31 < UInt256.size) :
    n ≤ (UInt256.ofNat (MachineState.M aw.toNat off.toNat 32)).toNat := by
  have hMmul := MachineState_M_mul32_lt_of_bounds haw hoff
  have hMlt : MachineState.M aw.toNat off.toNat 32 < UInt256.size := by
    omega
  rw [UInt256.toNat_ofNat_of_lt hMlt]
  exact le_trans hn (MachineState_M_ge_left _ _ _)

theorem UInt256_ofNat_M_covers (aw off : UInt256)
    (haw : aw.toNat * 32 < UInt256.size)
    (hoff : off.toNat + 32 + 31 < UInt256.size) :
    off.toNat + 32 ≤
      (UInt256.ofNat (MachineState.M aw.toNat off.toNat 32)).toNat * 32 := by
  have hMmul := MachineState_M_mul32_lt_of_bounds haw hoff
  have hMlt : MachineState.M aw.toNat off.toNat 32 < UInt256.size := by
    omega
  rw [UInt256.toNat_ofNat_of_lt hMlt]
  unfold MachineState.M
  have hceil : off.toNat + 32 ≤ ((off.toNat + 32 + 31) / 32) * 32 := by
    have hmod := Nat.mod_lt (off.toNat + 32 + 31) (by norm_num : 0 < 32)
    have hdm := Nat.div_add_mod (off.toNat + 32 + 31) 32
    omega
  split
  · omega
  · exact le_trans hceil (Nat.mul_le_mul_right 32 (Nat.le_max_right _ _))

theorem MachineState_M_eq_of_cover (aw off len : Nat) (hcover : off + len ≤ aw * 32) :
    MachineState.M aw off len = aw := by
  unfold MachineState.M
  split
  · rfl
  · rw [Nat.max_eq_left]
    have hdivlt : (off + len + 31) / 32 < aw + 1 := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 32)]
      omega
    omega

theorem UInt256_M_same_of_cover_len (aw off : UInt256) (len : Nat)
    (hcover : off.toNat + len ≤ aw.toNat * 32) :
    UInt256.ofNat (MachineState.M aw.toNat off.toNat len) = aw := by
  rw [MachineState_M_eq_of_cover _ _ _ hcover]
  exact u256_ofNat_toNat aw

theorem UInt256_M_same_of_cover (aw off : UInt256)
    (_haw : aw.toNat * 32 < UInt256.size)
    (hcover : off.toNat + 32 ≤ aw.toNat * 32) :
    UInt256.ofNat (MachineState.M aw.toNat off.toNat 32) = aw :=
  UInt256_M_same_of_cover_len aw off 32 hcover

theorem UInt256_mload_haw_of_cover (aw off : UInt256)
    (haw : aw.toNat * 32 < UInt256.size)
    (hcover : off.toNat + 32 ≤ aw.toNat * 32) :
    ¬ off ≥ aw * ⟨32⟩ := by
  intro h
  have hle : (aw * ⟨32⟩).toNat ≤ off.toNat := h
  rw [u256_mul_op_toNat, show (⟨32⟩ : UInt256).toNat = 32 from by decide,
    Nat.mod_eq_of_lt haw] at hle
  omega

theorem toByteArray_ofNat_fromByteArrayBigEndian_of_size {arr : ByteArray}
    (hsize : arr.size = 32) :
    UInt256.toByteArray (UInt256.ofNat (fromByteArrayBigEndian arr)) = arr := by
  rw [← uInt256OfByteArray_eq arr]
  rw [← word_toBytesBE_toByteArray_eq_toByteArray (uInt256OfByteArray arr)]
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [List.toList_data_toByteArray]
  simpa [byteArray_toList_eq] using toBytesBE_uInt256OfByteArray_of_size hsize

theorem toByteArray_readWord_extract (mem : ByteArray) (off start len : Nat)
    (hfull : off + 32 ≤ mem.size) (hwithin : start + len ≤ 32) (hpos : 0 < len) :
    (UInt256.ofNat (fromByteArrayBigEndian (mem.readWithPadding off 32))).toByteArray.extract start
      (start + len) =
      mem.readWithPadding (off + start) len := by
  have hreadSize : (mem.readWithPadding off 32).size = 32 := by
    rw [readWithPadding_eq_extract mem off hfull, ByteArray.size_extract]
    omega
  rw [toByteArray_ofNat_fromByteArrayBigEndian_of_size hreadSize,
    readWithPadding_eq_extract mem off hfull, extract_extract_BA,
    readWithPadding_eq_extract' mem (off + start) len hpos (by omega) (by omega)]
  congr 1
  omega

def callOutputMem (mem out : ByteArray) (offset size : UInt256) : ByteArray :=
  out.write 0 mem offset.toNat (min size (UInt256.ofNat out.size)).toNat

def callActiveWords (aw inOffset inSize outOffset outSize : UInt256) : UInt256 :=
  UInt256.ofNat (MachineState.M (MachineState.M aw.toNat inOffset.toNat inSize.toNat)
    outOffset.toNat outSize.toNat)

theorem loadedWord_of_read {mem : ByteArray} {off word : UInt256}
    (hmem : off.toNat + 32 ≤ mem.size)
    (hread : mem.readWithPadding off.toNat 32 = word.toByteArray) :
    loadedWord mem off = word := by
  apply mloadWordValue_of_readWithPadding (by omega) hread

theorem writeBytes_size (src mem : ByteArray) (off : Nat)
    (hpos : src.size ≠ 0) (hin : off ≤ mem.size) :
    (src.write 0 mem off src.size).size = max mem.size (off + src.size) := by
  by_cases he : off + src.size ≤ mem.size
  · rw [write_eq_gen src mem off src.size hpos (le_refl _) he]
    simp only [ByteArray.size_append, ByteArray.size_extract]
    omega
  · rw [write_eq_gen_extend src mem off src.size hpos (le_refl _) hin (by omega)]
    simp only [ByteArray.size_append, ByteArray.size_extract]
    omega

theorem callOutputLen32 {out : ByteArray} (hb : out.size < UInt256.size) :
    (min (⟨32⟩ : UInt256) (UInt256.ofNat out.size)).toNat = min 32 out.size := by
  have hn := ulit_toNat' out.size hb
  by_cases hs : 32 ≤ out.size
  · have hw : (⟨32⟩ : UInt256) ≤ UInt256.ofNat out.size := by
      change 32 ≤ (UInt256.ofNat out.size).toNat
      omega
    simp only [min, hw, if_true]
    change 32 = _
    exact (Nat.min_eq_left hs).symm
  · have hw : ¬ (⟨32⟩ : UInt256) ≤ UInt256.ofNat out.size := by
      change ¬ 32 ≤ (UInt256.ofNat out.size).toNat
      omega
    simp only [min, hw, if_false, hn]
    exact (Nat.min_eq_right (by omega)).symm


theorem memoryWords_bounds (aw off size : Nat) (ha : aw ≤ 2 ^ 200)
    (hb : off + size ≤ 2 ^ 200) :
    aw ≤ MachineState.M aw off size ∧ MachineState.M aw off size ≤ 2 ^ 200 := by
  unfold MachineState.M
  split <;> omega

/-! ## Copying in-bounds source windows

The `copyWindow_*` lemmas require a nonempty copy, `srcOff + len ≤ src.size`, and
`dest ≤ mem.size`. The destination may extend past `mem.size`, but its start cannot leave a
gap. The source and destination may be the same buffer: all copied bytes come from the old
source. Preserved-word lemmas also require that the word be fully present in the old destination
and disjoint from the destination window. These byte-array lemmas are not complete `MCOPY`
coverage and do not replace the opcode-specific source bounds on `RETURNDATACOPY`.
-/

theorem copyWindow_eq (src mem : ByteArray) (srcOff dest len : Nat)
    (hpos : len ≠ 0) (hsrc : srcOff + len ≤ src.size) (hdest : dest ≤ mem.size) :
    src.write srcOff mem dest len = mem.extract 0 dest ++ src.extract srcOff (srcOff + len) ++
      mem.extract (dest + len) mem.size := by
  apply ByteArray.ext
  unfold ByteArray.write
  rw [if_neg hpos, if_neg (show ¬ srcOff ≥ src.size by omega)]
  have hsize : src.data.size = src.size := rfl
  have hpL : min len (src.size - srcOff) = len := by omega
  have hsp : min mem.size (dest + len) - (dest + len) = 0 :=
    Nat.sub_eq_zero_of_le (Nat.min_le_right _ _)
  have hdp : dest - mem.size = 0 := Nat.sub_eq_zero_of_le hdest
  have hz0 : ByteArray.zeroes 0 = ByteArray.empty := zeroes_zero (by rfl)
  simp only [hdp, hz0, ByteArray.data_copySlice, ByteArray.data_append, ByteArray.data_extract,
    show (ByteArray.empty).data = (#[] : Array UInt8) from rfl, Array.append_empty,
    hsize, hpL, hsp, Nat.add_zero, show mem.data.size = mem.size from rfl]

theorem copyWindow_size (src mem : ByteArray) (srcOff dest len : Nat)
    (hpos : len ≠ 0) (hsrc : srcOff + len ≤ src.size) (hdest : dest ≤ mem.size) :
    (src.write srcOff mem dest len).size = max mem.size (dest + len) := by
  rw [copyWindow_eq src mem srcOff dest len hpos hsrc hdest]
  simp only [ByteArray.size_append, ByteArray.size_extract]
  omega

theorem copyWindow_extract (src mem : ByteArray) (srcOff dest len off count : Nat)
    (hpos : len ≠ 0) (hsrc : srcOff + len ≤ src.size) (hdest : dest ≤ mem.size)
    (hwithin : off + count ≤ len) :
    (src.write srcOff mem dest len).extract (dest + off) (dest + off + count) =
      src.extract (srcOff + off) (srcOff + off + count) := by
  have hp : (mem.extract 0 dest).size = dest := by rw [ByteArray.size_extract]; omega
  have hs : (src.extract srcOff (srcOff + len)).size = len := by
    rw [ByteArray.size_extract]; omega
  rw [copyWindow_eq src mem srcOff dest len hpos hsrc hdest,
    extract_append_left _ _ _ _ (by rw [ByteArray.size_append, hp, hs]; omega),
    extract_append_right_window _ _ _ _ (by rw [hp]; omega), hp]
  rw [show dest + off - dest = off by omega,
    show dest + off + count - dest = off + count by omega, extract_extract_BA]
  congr 1
  omega

theorem copyWindow_read_word (src mem : ByteArray) (srcOff dest len off : Nat)
    (hpos : len ≠ 0) (hsrc : srcOff + len ≤ src.size) (hdest : dest ≤ mem.size)
    (hwithin : off + 32 ≤ len) :
    (src.write srcOff mem dest len).readWithPadding (dest + off) 32 =
      src.readWithPadding (srcOff + off) 32 := by
  rw [readWithPadding_eq_extract _ _ (by
      rw [copyWindow_size src mem srcOff dest len hpos hsrc hdest]; omega),
    readWithPadding_eq_extract _ _ (by omega),
    copyWindow_extract src mem srcOff dest len off 32 hpos hsrc hdest hwithin]

theorem copyWindow_read_preserved (src mem : ByteArray) (srcOff dest len read : Nat)
    (hpos : len ≠ 0) (hsrc : srcOff + len ≤ src.size) (hdest : dest ≤ mem.size)
    (hin : read + 32 ≤ mem.size) (hdisj : read + 32 ≤ dest ∨ dest + len ≤ read) :
    (src.write srcOff mem dest len).readWithPadding read 32 = mem.readWithPadding read 32 := by
  have hp : (mem.extract 0 dest).size = dest := by rw [ByteArray.size_extract]; omega
  have hs : (src.extract srcOff (srcOff + len)).size = len := by
    rw [ByteArray.size_extract]; omega
  rw [readWithPadding_eq_extract _ _ (by
      rw [copyWindow_size src mem srcOff dest len hpos hsrc hdest]; omega),
    readWithPadding_eq_extract _ _ hin, copyWindow_eq src mem srcOff dest len hpos hsrc hdest]
  rcases hdisj with hlo | hhi
  · rw [extract_append_left _ _ _ _ (by rw [ByteArray.size_append, hp, hs]; omega),
      extract_append_left _ _ _ _ (by rw [hp]; omega), extract_extract_BA]
    congr 1 <;> omega
  · rw [extract_append_right_window _ _ _ _ (by rw [ByteArray.size_append, hp, hs]; omega),
      ByteArray.size_append, hp, hs, extract_extract_BA]
    congr 1 <;> omega

/-- Read a complete word inside the destination of an in-bounds source copy.
The source and destination may be the same buffer, as in `MCOPY`. -/
theorem memoryWordLoad_copyWindow (src mem : ByteArray)
    {srcOff dest len off : Nat} {srcWord destWord : UInt256}
    (source : srcWord.toNat = srcOff + off) (target : destWord.toNat = dest + off)
    (covered : srcOff + len ≤ src.size) (destIn : dest ≤ mem.size)
    (within : off + 32 ≤ len) :
    memoryWordLoad (src.write srcOff mem dest len) destWord = memoryWordLoad src srcWord := by
  have nonempty : len ≠ 0 := by omega
  have size := copyWindow_size src mem srcOff dest len nonempty covered destIn
  have srcIn : ¬ srcWord.toNat ≥ src.size := by omega
  have dstIn : ¬ destWord.toNat ≥ (src.write srcOff mem dest len).size := by omega
  simp only [memoryWordLoad, if_neg srcIn, if_neg dstIn]
  rw [source, target, copyWindow_read_word src mem srcOff dest len off nonempty covered destIn within]

/-- A word entirely outside the destination of an in-bounds source copy is
unchanged when it was already present in the destination memory. -/
theorem memoryWordLoad_copyWindow_preserved (src mem : ByteArray)
    {srcOff dest len : Nat} {word : UInt256}
    (nonempty : len ≠ 0) (covered : srcOff + len ≤ src.size) (destIn : dest ≤ mem.size)
    (wordIn : word.toNat + 32 ≤ mem.size) (disjoint : word.toNat + 32 ≤ dest ∨ dest + len ≤ word.toNat) :
    memoryWordLoad (src.write srcOff mem dest len) word = memoryWordLoad mem word := by
  have size := copyWindow_size src mem srcOff dest len nonempty covered destIn
  have srcIn : ¬ word.toNat ≥ mem.size := by omega
  have dstIn : ¬ word.toNat ≥ (src.write srcOff mem dest len).size := by omega
  simp only [memoryWordLoad, srcIn, dstIn, if_false,
    copyWindow_read_preserved src mem srcOff dest len word.toNat nonempty covered destIn wordIn disjoint]

/-- A full, zero-offset returndata copy reads back exactly its source,
including empty data. No machine-sized length or base-memory bound is needed. -/
theorem readWithPadding_write_full_zero (output mem : ByteArray) :
    (output.write 0 mem 0 output.size).readWithPadding 0 output.size = output := by
  by_cases empty : output.size = 0
  · rw [empty, byteArray_readWithPadding_zero, byteArray_eq_empty_of_size_eq_zero _ empty]
  · have bytes := write0_data output mem output.size empty (Nat.le_refl _)
    rw [Array.extract_eq_self_of_le (show output.data.size ≤ output.size from Nat.le_refl _)] at bytes
    have bound : output.size ≤ (output.write 0 mem 0 output.size).size := by
      change output.data.size ≤ (output.write 0 mem 0 output.size).data.size
      rw [bytes, Array.size_append]
      omega
    rw [readWithPadding_eq_extract_unbounded _ _ _ (by omega) (by simpa using bound)]
    apply ByteArray.ext
    rw [ByteArray.data_extract, bytes, Array.extract_append_of_stop_le_size_left (by simp),
      Array.extract_eq_self_of_le (by simpa only [Nat.zero_add] using Nat.le_refl output.size)]

/-- With the source offset exactly `src.size` and a nonzero length, the pinned `write`
zeroes the requested destination window only where it intersects existing memory; it does not
grow the buffer. A padded read wholly within that window sees zeroes, including beyond the
buffer. This is a byte-array fact, not a way to discharge `RETURNDATACOPY` bounds. -/
theorem readWithPadding_writePastEnd (src mem : ByteArray)
    {dest len off width : Nat} (nonempty : len ≠ 0)
    (hdest : dest ≤ off) (covered : off + width ≤ dest + len) :
    (src.write src.size mem dest len).readWithPadding off width = ByteArray.zeroes width := by
  let d := min dest mem.size
  let n := min len (mem.size - dest)
  let front := mem.extract 0 d ++ ByteArray.zeroes n
  let suffix := mem.extract (d + n) mem.size
  have hd : d ≤ mem.size := Nat.min_le_right ..
  have hn : d + n ≤ mem.size := by dsimp [d, n]; omega
  have frontSize : front.size = d + n := by
    simp only [front, ByteArray.size_append, ByteArray.size_extract, ByteArray_zeroes_size]
    omega
  have size : (front ++ suffix).size = mem.size := by
    simp only [ByteArray.size_append, frontSize, suffix, ByteArray.size_extract]
    omega
  have copy : src.write src.size mem dest len = front ++ suffix := by
    apply ByteArray.ext
    simp only [ByteArray.write, if_neg nonempty, if_pos (Nat.le_refl src.size),
      front, suffix, ByteArray.data_copySlice, ByteArray.data_extract, ByteArray.data_append,
      Nat.zero_add, Nat.sub_zero, show (ByteArray.zeroes (min len (mem.size - dest))).data.size =
        min len (mem.size - dest) from ByteArray_zeroes_size _, Nat.min_self]
    change (mem.data.extract 0 d ++ (ByteArray.zeroes n).data.extract 0 n ++
      mem.data.extract (d + n) mem.size) =
      mem.data.extract 0 d ++ (ByteArray.zeroes n).data ++ mem.data.extract (d + n) mem.size
    rw [show (ByteArray.zeroes n).data.extract 0 n = (ByteArray.zeroes n).data from
      Array.extract_eq_self_of_le (ByteArray_zeroes_size n).le]
  rw [copy, readWithPadding_eq_padded_extract', byteArray_extract'_eq_extract]
  let stop := min (off + width) mem.size
  have bounded : (front ++ suffix).extract off (off + width) =
      (front ++ suffix).extract off stop := by
    dsimp only [stop]
    rcases Nat.le_total (off + width) mem.size with h | h
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right h]
      apply ByteArray.ext
      simp only [ByteArray.data_extract]
      have dataSize : (front ++ suffix).data.size = mem.size := size
      rw [← dataSize]
      exact Array.extract_eq_of_size_le_stop (dataSize.trans_le h)
  have inside : stop ≤ front.size := by
    rw [frontSize]
    dsimp [stop, d, n]
    omega
  rw [bounded, extract_append_left _ _ _ _ inside, show front = _ from rfl,
    extract_append_right_window _ _ _ _ (by
      rw [ByteArray.size_extract]
      exact (Nat.min_le_left ..).trans (Nat.min_le_left dest mem.size |>.trans hdest))]
  have z : (ByteArray.zeroes n).extract (off - (mem.extract 0 d).size)
      (stop - (mem.extract 0 d).size) = ByteArray.zeroes (stop - off) := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [ByteArray.data_extract, Array.toList_extract, byteArray_zeroes_toList,
      byteArray_zeroes_toList, List.extract_eq_take_drop, List.drop_replicate,
      List.take_replicate]
    simp only [ByteArray.size_extract, Nat.min_eq_left hd, Nat.sub_zero]
    have below : d ≤ off := (Nat.min_le_left ..).trans hdest
    have bound : stop ≤ d + n := inside.trans_eq frontSize
    rw [Nat.min_eq_left (by omega), show stop - d - (off - d) = stop - off by omega]
  rw [z, ByteArray_zeroes_size]
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [ByteArray.data_append, Array.toList_append, byteArray_zeroes_toList,
    byteArray_zeroes_toList, byteArray_zeroes_toList, ← List.replicate_add]
  congr 1
  dsimp [stop]
  omega


theorem byteArray_write_size_of_inBounds (src base : ByteArray) (dest len : Nat)
    (hsrc : len ≤ src.size) (hin : dest + len ≤ base.size) :
    (src.write 0 base dest len).size = base.size := by
  by_cases hz : len = 0
  · rw [hz, byteArray_write_len_zero]
  · rw [write_eq_gen src base dest len hz hsrc hin,
      ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
      ByteArray.size_extract, ByteArray.size_extract]
    omega

theorem writeWord_read_gap32 (base : ByteArray) (word : UInt256) :
    (word.toByteArray.write 0 base (base.size + 32) 32).readWithPadding base.size 32 =
      (⟨0⟩ : UInt256).toByteArray := by
  have hgap : base.size + 32 - base.size < USize.size := by
    have hu := lt_usize 32 (by omega)
    simpa using hu
  rw [toByteArray_write_eq word base (base.size + 32) (by omega) hgap]
  rw [show base.size + 32 - base.size = 32 by omega]
  rw [readWithPadding_eq_extract _ _ (by
    rw [ByteArray.size_append, ByteArray.size_append, ByteArray_zeroes_size, toByteArray_size]
    omega)]
  rw [extract_append_left _ _ _ _ (by rw [ByteArray.size_append, ByteArray_zeroes_size]),
    extract_append_right' _ _ _ _ (by omega) (by rw [ByteArray_zeroes_size])]
  exact zero_toByteArray_eq_zeroes32.symm

theorem twoWordHashMem_read_above64 (key slot : UInt256) {mem : ByteArray} (offset : Nat)
    (hlo : 64 ≤ offset) (hin : offset + 32 ≤ mem.size) :
    (twoWordHashMem key slot mem).readWithPadding offset 32 = mem.readWithPadding offset 32 := by
  unfold twoWordHashMem wordAt32Mem wordAt0Mem
  have hsize : (key.toByteArray.write 0 mem 0 32).size = mem.size :=
    toByteArray_write32_size_of_le mem key 0 mem.size mem.size rfl (by omega) (by omega)
  rw [write32_read_above _ _ 32 offset (by rw [toByteArray_size])
    (by rw [hsize]; omega) (by omega) (by rw [hsize]; omega),
    write32_read_above _ _ 0 offset (by rw [toByteArray_size]) (by omega) (by omega) hin]

theorem byteArray_write_from_ge_eq (src base : ByteArray) (srcAddr destAddr len : ℕ)
    (hlen : len ≠ 0) (hsrc : srcAddr + len ≤ src.size)
    (hbase : base.size ≤ destAddr) (hgap : destAddr - base.size < USize.size) :
    src.write srcAddr base destAddr len =
      base ++ ByteArray.zeroes (destAddr - base.size) ++
        src.extract srcAddr (srcAddr + len) := by
  have hsrcNonempty : ¬ srcAddr ≥ src.size := by omega
  have hcopy : min len (src.size - srcAddr) = len := by
    rw [Nat.min_eq_left]
    omega
  have hcopyData : min len (src.data.size - srcAddr) = len := by
    rw [show src.data.size = src.size from rfl]
    exact hcopy
  have htail : min base.size (destAddr + len) - (destAddr + len) = 0 := by
    have hle : min base.size (destAddr + len) ≤ destAddr + len := Nat.min_le_right _ _
    omega
  have hDsz :
      (base.data ++ (ByteArray.zeroes (destAddr - base.size)).data).size =
        destAddr := by
    rw [Array.size_append]
    have hz :
        (ByteArray.zeroes (destAddr - base.size)).data.size =
          destAddr - base.size := by
      rw [show (ByteArray.zeroes (destAddr - base.size)).data.size =
          (ByteArray.zeroes (destAddr - base.size)).size from rfl,
        ByteArray_zeroes_size]
    rw [hz]
    change base.size + (destAddr - base.size) = destAddr
    omega
  apply ByteArray.ext
  unfold ByteArray.write
  rw [if_neg hlen, if_neg hsrcNonempty]
  simp only [ByteArray.data_copySlice, ByteArray.data_append]
  change (base.data ++
          (ByteArray.zeroes (destAddr - base.size)).data).extract 0
          destAddr ++
        (src.data ++
            (ByteArray.zeroes
                  (min base.size (destAddr + len) -
                    (destAddr + min len (src.size - srcAddr)))).data).extract
          srcAddr
          (srcAddr +
            (min len (src.size - srcAddr) +
              (min base.size (destAddr + len) -
                (destAddr + min len (src.size - srcAddr))))) ++
        (base.data ++
          (ByteArray.zeroes (destAddr - base.size)).data).extract
          (destAddr +
            min
              (min len (src.size - srcAddr) +
                (min base.size (destAddr + len) -
                  (destAddr + min len (src.size - srcAddr))))
              ((src.data ++
                    (ByteArray.zeroes
                          (min base.size (destAddr + len) -
                            (destAddr + min len (src.size - srcAddr)))).data).size -
                srcAddr)) =
      base.data ++ (ByteArray.zeroes (destAddr - base.size)).data ++
        (src.extract srcAddr (srcAddr + len)).data
  rw [hcopy, htail]
  rw [show (ByteArray.zeroes (0 : ℕ)).data =
      (#[] : Array UInt8) from by
    rw [zeroes_zero (n := (0 : ℕ)) (by rfl)]
    rfl]
  simp only [Array.append_empty, Nat.add_zero]
  rw [Array.extract_eq_self_of_le (by rw [hDsz])]
  rw [show src.data.extract srcAddr (srcAddr + len) =
      (src.extract srcAddr (srcAddr + len)).data from by rw [ByteArray.data_extract]]
  rw [hcopyData]
  rw [show
      (base.data ++
          (ByteArray.zeroes (destAddr - base.size)).data).extract
        (destAddr + len) = #[] from by
    apply Array.extract_eq_empty_of_le
    rw [hDsz]
    omega]
  simp only [Array.append_empty]

theorem write0_from_size_ge_len (src base : ByteArray) (srcAddr len : ℕ)
    (hlen : len ≠ 0) (hsrc : srcAddr + len ≤ src.size) :
    len ≤ (src.write srcAddr base 0 len).size := by
  show len ≤ (src.write srcAddr base 0 len).data.size
  rw [write0_data_from src base srcAddr len hlen hsrc]
  rw [Array.size_append]
  have hleft : (src.data.extract srcAddr (srcAddr + len)).size = len := by
      rw [Array.size_extract]
      have : src.data.size = src.size := rfl
      omega
  omega

theorem write0_from_size_eq_of_len_le_base (src base : ByteArray) (srcAddr len : ℕ)
    (hlen : len ≠ 0) (hsrc : srcAddr + len ≤ src.size) (hbase : len ≤ base.size) :
    (src.write srcAddr base 0 len).size = base.size := by
  rw [write_eq_gen_from src base srcAddr 0 len hlen hsrc (by simpa using hbase)]
  simp [ByteArray.size_append, ByteArray.size_extract]
  omega

theorem write0_from_read32_above (src base : ByteArray) (srcAddr readAddr : ℕ)
    (hsrc : srcAddr + 32 ≤ src.size) (hbase : 32 ≤ base.size)
    (habove : 32 ≤ readAddr) (hread : readAddr + 32 ≤ base.size) :
    (src.write srcAddr base 0 32).readWithPadding readAddr 32 =
      base.readWithPadding readAddr 32 := by
  have hprefix : (base.extract 0 0).size = 0 := by
    rw [ByteArray.size_extract]
    omega
  have hsrcsz : (src.extract srcAddr (srcAddr + 32)).size = 32 := by
    rw [ByteArray.size_extract]
    omega
  have htail : (base.extract 32 base.size).size = base.size - 32 := by
    rw [ByteArray.size_extract]
    omega
  have habsz : (base.extract 0 0 ++ src.extract srcAddr (srcAddr + 32)).size = 32 := by
    rw [ByteArray.size_append, hprefix, hsrcsz]
  rw [write_eq_gen_from src base srcAddr 0 32 (by decide) hsrc (by omega),
    readWithPadding_eq_extract _ readAddr (by
      rw [ByteArray.size_append, habsz, htail]
      omega),
    readWithPadding_eq_extract _ readAddr hread,
    extract_append_right_window _ _ _ _ (by rw [habsz]; omega), habsz,
    extract_extract_BA,
    show 32 + (readAddr - 32) = readAddr from by omega,
    show min (32 + (readAddr + 32 - 32)) base.size = readAddr + 32 from by omega]

theorem byteArray_mk_toList_toArray (b : ByteArray) :
    ByteArray.mk b.toList.toArray = b := by
  apply ByteArray.ext
  rw [byteArray_toList_eq]

theorem byteArray_toList_append (a b : ByteArray) :
    (a ++ b).toList = a.toList ++ b.toList := by
  rw [byteArray_toList_eq, byteArray_toList_eq, byteArray_toList_eq]
  simp [ByteArray.data_append]

theorem word_toBytesBE_eq_toByteArray_toList (w : UInt256) :
    EVM.Word.toBytesBE w = (UInt256.toByteArray w).toList := by
  have h := congrArg ByteArray.toList (word_toBytesBE_toByteArray_eq_toByteArray w)
  simpa [byteArray_toList_eq] using h

/-- `wordOfInt (Int.ofNat m) = ofNat m` — a nonneg int cast is the natural-value word.
    LIBRARY CANDIDATE: `Reasoning.Memory` (generalizes `wordOfInt_ofNat_toNat`). -/
theorem wordOfInt_ofNat_toNat_gen (m : ℕ) : EVM.wordOfInt (Int.ofNat m) = UInt256.ofNat m := by
  unfold EVM.wordOfInt; rw [if_neg (by simp)]; rfl

/-- `wordOfInt (a + b) = a ⊕ b` (the wrapping `+=` truncation on store). -/
theorem wordOfInt_add_words (a b : UInt256) :
    EVM.wordOfInt (Int.ofNat a.toNat + Int.ofNat b.toNat) = UInt256.add a b := by
  have hcast : (Int.ofNat a.toNat + Int.ofNat b.toNat) = Int.ofNat (a.toNat + b.toNat) := rfl
  rw [hcast, wordOfInt_ofNat_toNat_gen]
  apply u256_inj
  change (UInt256.ofNat (a.toNat + b.toNat)).toNat = (a + b).toNat
  rw [uadd_toNat]; rfl

theorem mloadCost_of_stack {s : State} {aw off : UInt256} {t : List UInt256} {mcost : ℕ}
    (haw : s.machineState.activeWords = aw)
    (hstk : s.machineState.stack = off :: t)
    (hcost : Cₘ (UInt256.ofNat (MachineState.M aw.toNat off.toNat 32)) - Cₘ aw = mcost) :
    memoryExpansionCost s .MLOAD = mcost := by
  simp only [memoryExpansionCost, memoryExpansionCost.μᵢ']
  have htop : s.machineState.stack[0]! = off := by
    rw [hstk]
    rfl
  rw [htop, haw]
  exact hcost

theorem returnCost_of_stack {s : State} {aw off len : UInt256} {t : List UInt256}
    {mcost : ℕ}
    (haw : s.machineState.activeWords = aw)
    (hstk : s.machineState.stack = off :: len :: t)
    (hcost : Cₘ (UInt256.ofNat (MachineState.M aw.toNat off.toNat len.toNat)) - Cₘ aw =
      mcost) :
    memoryExpansionCost s .RETURN = mcost := by
  simp only [memoryExpansionCost, memoryExpansionCost.μᵢ']
  have h0 : s.machineState.stack[0]! = off := by
    rw [hstk]
    rfl
  have h1 : s.machineState.stack[1]! = len := by
    rw [hstk]
    rfl
  rw [h0, h1, haw]
  exact hcost

theorem wordAt0Mem_read64 {mem : ByteArray} (word : UInt256)
    (hmem : mem.size = 96)
    (hread64 : mem.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩) :
    (wordAt0Mem word mem).readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩ := by
  unfold wordAt0Mem
  rw [write32_read_above _ _ 0 64 (by rw [toByteArray_size]) (by rw [hmem]; omega)
    (by omega) (by rw [hmem])]
  exact hread64

theorem wordAt0Mem_size_of_ge_32 {mem : ByteArray} (word : UInt256)
    (hmem : 32 ≤ mem.size) :
    (wordAt0Mem word mem).size = mem.size := by
  unfold wordAt0Mem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
    ByteArray.size_extract, ByteArray.size_extract, toByteArray_size]
  omega

theorem wordAt32Mem_size_of_ge_64 {mem : ByteArray} (word : UInt256)
    (hmem : 64 ≤ mem.size) :
    (wordAt32Mem word mem).size = mem.size := by
  unfold wordAt32Mem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
    ByteArray.size_extract, ByteArray.size_extract, toByteArray_size]
  omega

theorem twoWordHashMem_size_of_ge_64' {mem : ByteArray} (key slot : UInt256)
    (hmem : 64 ≤ mem.size) :
    (twoWordHashMem key slot mem).size = mem.size := by
  unfold twoWordHashMem
  rw [wordAt32Mem_size_of_ge_64 slot]
  exact wordAt0Mem_size_of_ge_32 key (by omega)
  rw [wordAt0Mem_size_of_ge_32 key (by omega)]
  exact hmem

theorem wordAt0Mem_read64_of_ge_96 {mem : ByteArray} (word : UInt256)
    (hmem : 96 ≤ mem.size)
    (hread64 : mem.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩) :
    (wordAt0Mem word mem).readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩ := by
  unfold wordAt0Mem
  rw [write32_read_above _ _ 0 64 (by rw [toByteArray_size]) (by omega)
    (by omega) (by omega)]
  exact hread64

theorem wordAt32Mem_read64_of_ge_96 {mem : ByteArray} (word : UInt256)
    (hmem : 96 ≤ mem.size)
    (hread64 : mem.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩) :
    (wordAt32Mem word mem).readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩ := by
  unfold wordAt32Mem
  rw [write32_read_above _ _ 32 64 (by rw [toByteArray_size]) (by omega)
    (by omega) (by omega)]
  exact hread64

theorem twoWordHashMem_read64_of_ge_96 {mem : ByteArray} (key slot : UInt256)
    (hmem : 96 ≤ mem.size)
    (hread64 : mem.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩) :
    (twoWordHashMem key slot mem).readWithPadding 64 32 =
      UInt256.toByteArray ⟨128⟩ := by
  unfold twoWordHashMem
  exact wordAt32Mem_read64_of_ge_96 slot
    (by rw [wordAt0Mem_size_of_ge_32 key (by omega)]; omega)
    (wordAt0Mem_read64_of_ge_96 key hmem hread64)


theorem scratch96_eq_reads (mem : ByteArray) (hmem : mem.size = 96) :
    mem = mem.readWithPadding 0 32 ++ mem.readWithPadding 32 32 ++
      mem.readWithPadding 64 32 := by
  rw [readWithPadding_eq_extract mem 0 (by omega),
      readWithPadding_eq_extract mem 32 (by omega),
      readWithPadding_eq_extract mem 64 (by omega)]
  conv_lhs => rw [← byteArray_extract_self mem]
  rw [hmem]
  norm_num

theorem twoWordHashMem_eq_of_size_read64_128 {mem mem' : ByteArray} (key slot : UInt256)
    (hmem : mem.size = 96) (hmem' : mem'.size = 96)
    (h64 : mem.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩)
    (h64' : mem'.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩) :
    twoWordHashMem key slot mem = twoWordHashMem key slot mem' := by
  rw [scratch96_eq_reads (twoWordHashMem key slot mem) (twoWordHashMem_size_96 key slot hmem),
      scratch96_eq_reads (twoWordHashMem key slot mem') (twoWordHashMem_size_96 key slot hmem')]
  rw [twoWordHashMem_read0 key slot hmem, twoWordHashMem_read0 key slot hmem',
      twoWordHashMem_read32 key slot hmem, twoWordHashMem_read32 key slot hmem',
      twoWordHashMem_read64 key slot hmem h64, twoWordHashMem_read64 key slot hmem' h64']

theorem wordAt0Mem_read0_of_size_96 {mem : ByteArray} (word : UInt256)
    (hmem : mem.size = 96) :
    (wordAt0Mem word mem).readWithPadding 0 32 = UInt256.toByteArray word := by
  unfold wordAt0Mem
  rw [write32_read_back _ _ _ (by rw [toByteArray_size]) (by rw [hmem]; omega)]
  apply ByteArray.ext
  rw [ByteArray.data_extract]
  exact Array.extract_eq_self_of_le (by
    change (UInt256.toByteArray word).size ≤ 32
    rw [toByteArray_size])

theorem word_toBytesBE_length_32 (w : UInt256) :
    (EVM.Word.toBytesBE w).length = 32 := by
  simpa using word_toBytesBE_toByteArray_size w

theorem byteArray_write_from_ge_eq_no_gap_bound (src base : ByteArray) (srcAddr destAddr len : ℕ)
    (hlen : len ≠ 0) (hsrc : srcAddr + len ≤ src.size)
    (hbase : base.size ≤ destAddr) :
    src.write srcAddr base destAddr len =
      base ++ ByteArray.zeroes (destAddr - base.size) ++
        src.extract srcAddr (srcAddr + len) := by
  have hsrcNonempty : ¬ srcAddr ≥ src.size := by omega
  have hcopy : min len (src.size - srcAddr) = len := by
    rw [Nat.min_eq_left]
    omega
  have hcopyData : min len (src.data.size - srcAddr) = len := by
    rw [show src.data.size = src.size from rfl]
    exact hcopy
  have htail : min base.size (destAddr + len) - (destAddr + len) = 0 := by
    have hle : min base.size (destAddr + len) ≤ destAddr + len := Nat.min_le_right _ _
    omega
  have hDsz :
      (base.data ++ (ByteArray.zeroes (destAddr - base.size)).data).size =
        destAddr := by
    rw [Array.size_append]
    have hz :
        (ByteArray.zeroes (destAddr - base.size)).data.size =
          destAddr - base.size := by
      rw [show (ByteArray.zeroes (destAddr - base.size)).data.size =
          (ByteArray.zeroes (destAddr - base.size)).size from rfl,
        ByteArray_zeroes_size]
    rw [hz]
    change base.size + (destAddr - base.size) = destAddr
    omega
  apply ByteArray.ext
  unfold ByteArray.write
  rw [if_neg hlen, if_neg hsrcNonempty]
  simp only [ByteArray.data_copySlice, ByteArray.data_append]
  change (base.data ++
          (ByteArray.zeroes (destAddr - base.size)).data).extract 0
          destAddr ++
        (src.data ++
            (ByteArray.zeroes
              (min base.size (destAddr + len) -
                (destAddr + min len (src.size - srcAddr)))).data).extract
          srcAddr
          (srcAddr +
            (min len (src.size - srcAddr) +
              (min base.size (destAddr + len) -
                (destAddr + min len (src.size - srcAddr))))) ++
        (base.data ++
          (ByteArray.zeroes (destAddr - base.size)).data).extract
          (destAddr +
            min
              (min len (src.size - srcAddr) +
                (min base.size (destAddr + len) -
                  (destAddr + min len (src.size - srcAddr))))
              ((src.data ++
                    (ByteArray.zeroes
                      (min base.size (destAddr + len) -
                        (destAddr + min len (src.size - srcAddr)))).data).size -
                srcAddr)) =
      base.data ++ (ByteArray.zeroes (destAddr - base.size)).data ++
        (src.extract srcAddr (srcAddr + len)).data
  rw [hcopy, htail]
  rw [show (ByteArray.zeroes 0).data =
      (#[] : Array UInt8) from by
    rw [zeroes_zero (n := 0) (by rfl)]
    rfl]
  simp only [Array.append_empty, Nat.add_zero]
  rw [Array.extract_eq_self_of_le (by rw [hDsz])]
  rw [show src.data.extract srcAddr (srcAddr + len) =
      (src.extract srcAddr (srcAddr + len)).data from by rw [ByteArray.data_extract]]
  rw [hcopyData]
  rw [show
      (base.data ++
          (ByteArray.zeroes (destAddr - base.size)).data).extract
        (destAddr + len) = #[] from by
    apply Array.extract_eq_empty_of_le
    rw [hDsz]
    omega]
  simp only [Array.append_empty]

end Reasoning.Theory

/-! ## Memory expansion, byte-array bounds, and word copies -/

namespace Reasoning.Theory

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory

set_option autoImplicit false
set_option maxRecDepth 2000000
set_option maxHeartbeats 2000000

theorem callOutputMem_zero (mem out : ByteArray) (off : UInt256) :
    callOutputMem mem out off ⟨0⟩ = mem := by
  unfold callOutputMem
  have hmin : min (⟨0⟩ : UInt256) (UInt256.ofNat out.size) = ⟨0⟩ := by
    have hle : (⟨0⟩ : UInt256) ≤ UInt256.ofNat out.size := by
      change (0 : Nat) ≤ _
      omega
    simp [min, hle]
  rw [hmin]
  exact byteArray_write_len_zero _ _ _ _

theorem callActiveWords_zero (aw inOff outOff : UInt256) :
    callActiveWords aw inOff ⟨0⟩ outOff ⟨0⟩ = aw := by
  exact u256_ofNat_toNat aw

/-- `MachineState.M` (Nat form): a memory touch of `sz` bytes at `off` inside the active window
(`off + sz ≤ a·32`) does not grow the active words. Needed to rewrite the *inner* `M` of a nested
post-`CALL` active-words expression `M (M a inOff inSize) outOff outSize`. -/
theorem machineState_M_eq_of_cover (a off sz : Nat) (h : off + sz ≤ a * 32) : MachineState.M a off
    sz = a := by
  rcases sz with _ | l
  · simp [MachineState.M]
  · show max a ((off + (l + 1) + 31) / 32) = a
    rw [max_eq_left]; omega

/-- Generalisation of the frozen `awInv32` to an arbitrary access size (`ofNat` form): reusable for
every call's post-`CALL` active-words invariance (`awInv32` only covers `sz = 32`; the calls copy
`68`/`196`/… bytes). -/
theorem activeWords_eq_of_cover (aw : UInt256) (off sz : Nat) (h : off + sz ≤ aw.toNat * 32) :
    UInt256.ofNat (MachineState.M aw.toNat off sz) = aw := by
  apply u256_inj
  rw [machineState_M_eq_of_cover aw.toNat off sz h]
  exact congrArg UInt256.toNat (u256_ofNat_toNat aw)

theorem machineState_M_32_lt_size (a : UInt256) (o : ℕ) (ho : o + 32 < UInt256.size) :
    MachineState.M a.toNat o 32 < UInt256.size := by
  simp only [MachineState.M]
  have ha : a.toNat < UInt256.size := a.val.isLt
  omega

theorem activeWords_expand32_collapse (a : UInt256) (o1 o2 : ℕ) (hle : o1 ≤ o2)
    (hb : MachineState.M a.toNat o1 32 < UInt256.size) :
    UInt256.ofNat (MachineState.M (UInt256.ofNat (MachineState.M a.toNat o1 32)).toNat o2 32)
      = UInt256.ofNat (MachineState.M a.toNat o2 32) := by
  rw [UInt256.toNat_ofNat_of_lt hb]
  congr 1
  simp only [MachineState.M]
  rw [Nat.max_assoc]
  congr 1
  exact Nat.max_eq_right (by omega)

theorem wordWrite_size_of_le (base : ByteArray) (w : UInt256) (off : Nat)
    (h : off + 32 ≤ base.size) : ((UInt256.toByteArray w).write 0 base off 32).size = base.size :=
      by
  rw [toByteArray_write32_size_of_le base w off base.size base.size rfl (by omega) (by omega)]

/-- Writing five words within `[p, p + 160)` preserves a buffer that already covers that range. -/
theorem fiveWordWrite_size (base : ByteArray) (p v1 v2 v3 v4 v5 : UInt256)
    (_hp96 : 96 ≤ p.toNat) (hbase : p.toNat + 160 ≤ base.size)
      (hpsz : p.toNat + 160 < UInt256.size) :
    ((UInt256.toByteArray v5).write 0
      ((UInt256.toByteArray v4).write 0 ((UInt256.toByteArray v3).write 0
      ((UInt256.toByteArray v2).write 0 ((UInt256.toByteArray v1).write 0 base p.toNat 32)
        (p + ⟨32⟩).toNat 32) (p + ⟨64⟩).toNat 32) (p + ⟨96⟩).toNat 32) (p + ⟨128⟩).toNat 32).size
      = base.size := by
  have f32 : (p + ⟨32⟩).toNat = p.toNat + 32 := by
    rw [uadd_toNat, show (⟨32⟩ : UInt256).toNat = 32 from by decide, Nat.mod_eq_of_lt (by omega)]
  have f64 : (p + ⟨64⟩).toNat = p.toNat + 64 := by
    rw [uadd_toNat, show (⟨64⟩ : UInt256).toNat = 64 from by decide, Nat.mod_eq_of_lt (by omega)]
  have f96 : (p + ⟨96⟩).toNat = p.toNat + 96 := by
    rw [uadd_toNat, show (⟨96⟩ : UInt256).toNat = 96 from by decide, Nat.mod_eq_of_lt (by omega)]
  have f128 : (p + ⟨128⟩).toNat = p.toNat + 128 := by
    rw [uadd_toNat, show (⟨128⟩ : UInt256).toNat = 128 from by decide, Nat.mod_eq_of_lt (by omega)]
  rw [f32, f64, f96, f128]
  have s1 := wordWrite_size_of_le base v1 p.toNat (by omega)
  have s2 : ((UInt256.toByteArray v2).write 0 ((UInt256.toByteArray v1).write 0 base p.toNat 32)
      (p.toNat + 32) 32).size = base.size := by
        rw [wordWrite_size_of_le _ v2 (p.toNat + 32) (by rw [s1]; omega)]; exact s1
  have s3 : ((UInt256.toByteArray v3).write 0 ((UInt256.toByteArray v2).write 0
      ((UInt256.toByteArray v1).write 0 base p.toNat 32) (p.toNat + 32) 32) (p.toNat + 64) 32).size
        = base.size := by
          rw [wordWrite_size_of_le _ v3 (p.toNat + 64) (by rw [s2]; omega)]; exact s2
  have s4 : ((UInt256.toByteArray v4).write 0 ((UInt256.toByteArray v3).write 0
      ((UInt256.toByteArray v2).write 0 ((UInt256.toByteArray v1).write 0 base p.toNat 32)
        (p.toNat + 32) 32)
        (p.toNat + 64) 32) (p.toNat + 96) 32).size = base.size := by
    rw [wordWrite_size_of_le _ v4 (p.toNat + 96) (by rw [s3]; omega)]; exact s3
  rw [wordWrite_size_of_le _ v5 (p.toNat + 128) (by rw [s4]; omega)]; exact s4

theorem wordWrite_read64_of_ge96 (base : ByteArray) (w : UInt256) (off : Nat)
    (hoff : 96 ≤ off) (h : off + 32 ≤ base.size) :
    ((UInt256.toByteArray w).write 0 base off 32).readWithPadding 64 32 = base.readWithPadding 64
      32 :=
  write32_read_below_len (UInt256.toByteArray w) base off 64 32 (by rw [toByteArray_size])
    (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Writing five words at `p`, with `96 ≤ p`, preserves the word at offset 64. -/
theorem fiveWordWrite_read64 (base : ByteArray) (p v1 v2 v3 v4 v5 : UInt256)
    (hp96 : 96 ≤ p.toNat) (hbase : p.toNat + 160 ≤ base.size) (hpsz : p.toNat + 160 < UInt256.size)
      :
    ((UInt256.toByteArray v5).write 0
      ((UInt256.toByteArray v4).write 0 ((UInt256.toByteArray v3).write 0
      ((UInt256.toByteArray v2).write 0 ((UInt256.toByteArray v1).write 0 base p.toNat 32)
        (p + ⟨32⟩).toNat 32) (p + ⟨64⟩).toNat 32) (p + ⟨96⟩).toNat 32) (p + ⟨128⟩).toNat
          32).readWithPadding 64 32
      = base.readWithPadding 64 32 := by
  have f32 : (p + ⟨32⟩).toNat = p.toNat + 32 := by
    rw [uadd_toNat, show (⟨32⟩ : UInt256).toNat = 32 from by decide, Nat.mod_eq_of_lt (by omega)]
  have f64 : (p + ⟨64⟩).toNat = p.toNat + 64 := by
    rw [uadd_toNat, show (⟨64⟩ : UInt256).toNat = 64 from by decide, Nat.mod_eq_of_lt (by omega)]
  have f96 : (p + ⟨96⟩).toNat = p.toNat + 96 := by
    rw [uadd_toNat, show (⟨96⟩ : UInt256).toNat = 96 from by decide, Nat.mod_eq_of_lt (by omega)]
  have f128 : (p + ⟨128⟩).toNat = p.toNat + 128 := by
    rw [uadd_toNat, show (⟨128⟩ : UInt256).toNat = 128 from by decide, Nat.mod_eq_of_lt (by omega)]
  rw [f32, f64, f96, f128]
  have s1 := wordWrite_size_of_le base v1 p.toNat (by omega)
  have s2 : ((UInt256.toByteArray v2).write 0 ((UInt256.toByteArray v1).write 0 base p.toNat 32)
      (p.toNat + 32) 32).size = base.size := by
        rw [wordWrite_size_of_le _ v2 (p.toNat + 32) (by rw [s1]; omega)]; exact s1
  have s3 : ((UInt256.toByteArray v3).write 0 ((UInt256.toByteArray v2).write 0
      ((UInt256.toByteArray v1).write 0 base p.toNat 32) (p.toNat + 32) 32) (p.toNat + 64) 32).size
        = base.size := by
          rw [wordWrite_size_of_le _ v3 (p.toNat + 64) (by rw [s2]; omega)]; exact s2
  have s4 : ((UInt256.toByteArray v4).write 0 ((UInt256.toByteArray v3).write 0
      ((UInt256.toByteArray v2).write 0 ((UInt256.toByteArray v1).write 0 base p.toNat 32)
        (p.toNat + 32) 32)
        (p.toNat + 64) 32) (p.toNat + 96) 32).size = base.size := by
    rw [wordWrite_size_of_le _ v4 (p.toNat + 96) (by rw [s3]; omega)]; exact s3
  rw [wordWrite_read64_of_ge96 _ v5 (p.toNat + 128) (by omega) (by rw [s4]; omega),
    wordWrite_read64_of_ge96 _ v4 (p.toNat + 96) (by omega) (by rw [s3]; omega),
    wordWrite_read64_of_ge96 _ v3 (p.toNat + 64) (by omega) (by rw [s2]; omega),
    wordWrite_read64_of_ge96 _ v2 (p.toNat + 32) (by omega) (by rw [s1]; omega),
    wordWrite_read64_of_ge96 _ v1 p.toNat (by omega) (by omega)]

/-- The `min 32 |o|` return-copy length collapses to `32` once `32 ≤ |o|`. -/
theorem callWriteLen32_eq_of_size_ge (o : ByteArray) (ho32 : 32 ≤ o.size)
    (hout : o.size < UInt256.size) :
    (min (⟨32⟩ : UInt256) (UInt256.ofNat o.size)).toNat = 32 :=
  umin_ofNat_right_toNat_of_ge (c := 32) (n := o.size) (by decide) ho32 hout

theorem callWriteLen64_eq_of_size_ge (o : ByteArray) (hlo : 64 ≤ o.size)
    (hout : o.size < UInt256.size) :
    (min (⟨64⟩ : UInt256) (UInt256.ofNat o.size)).toNat = 64 :=
  umin_ofNat_right_toNat_of_ge (c := 64) (n := o.size) (by decide) hlo hout

theorem byteArray_toList_take32_length {o : ByteArray} {start : Nat} (h : start + 32 ≤ o.size) :
    ((o.toList.drop start).take 32).length = 32 := by
  have hlen : o.toList.length = o.size := by rw [byteArray_toList_eq, Array.length_toList]; rfl
  rw [List.length_take, List.length_drop, hlen]; omega

/-- **Return-data-copy span read.**  An EVM `STATICCALL`/`CALL` return copy is modeled as
    `o.write 0 base destAddr len` (copy `o[0,len)` into `base` at byte offset `destAddr`, extending
    `base` if it runs past the end).  A 32-byte read at an offset inside the copied region
    `[destAddr, destAddr+len)` returns the corresponding slice of `o`.

    (Hypothesis `destAddr ≤ base.size` added: without it the extending write uses `USize` gap
    arithmetic that can wrap, so the identity is not clean; `destAddr ≤ base.size` covers both the
    in-bounds and the memory-extending cases.) -/
theorem writeReturnCopy_read32 (o base : ByteArray) (destAddr len readAddr : ℕ)
    (hlen : len ≤ o.size)
    (hdest : destAddr ≤ base.size)
    (hlo : destAddr ≤ readAddr)
    (hhi : readAddr + 32 ≤ destAddr + len) :
    (o.write 0 base destAddr len).readWithPadding readAddr 32
      = o.extract (readAddr - destAddr) (readAddr - destAddr + 32) := by
  have hlne : len ≠ 0 := by omega
  have hPsz : (base.extract 0 destAddr).size = destAddr := by rw [ByteArray.size_extract]; omega
  have hMsz : (o.extract 0 len).size = len := by rw [ByteArray.size_extract]; omega
  have hPMsz : (base.extract 0 destAddr ++ o.extract 0 len).size = destAddr + len := by
    rw [ByteArray.size_append, hPsz, hMsz]
  -- The read lands inside the copied middle segment `o.extract 0 len`.
  have key : (base.extract 0 destAddr ++ o.extract 0 len).extract readAddr (readAddr + 32)
      = o.extract (readAddr - destAddr) (readAddr - destAddr + 32) := by
    rw [extract_append_right_window _ _ _ _ (by rw [hPsz]; omega), hPsz, extract_extract_BA,
      show 0 + (readAddr - destAddr) = readAddr - destAddr from by omega,
      show min (0 + (readAddr + 32 - destAddr)) len = readAddr - destAddr + 32 from by omega]
  by_cases hb : destAddr + len ≤ base.size
  · -- in-bounds splice: base[0,destAddr) ++ o[0,len) ++ base[destAddr+len, size)
    rw [write_eq_gen o base destAddr len hlne hlen hb]
    rw [readWithPadding_eq_extract _ readAddr
      (by rw [ByteArray.size_append, hPMsz, ByteArray.size_extract]; omega)]
    rw [extract_append_left _ _ _ _ (by rw [hPMsz]; omega)]
    exact key
  · -- extending splice: base[0,destAddr) ++ o[0,len)
    rw [write_eq_gen_extend o base destAddr len hlne hlen hdest (by omega)]
    rw [readWithPadding_eq_extract _ readAddr (by rw [hPMsz]; omega)]
    exact key

/-- **Word roundtrip.**  Reading 32 in-bounds bytes and big-endian decoding-then-re-encoding is the
    identity: the read equals `toByteArray` of its decoded word. -/
theorem readWithPadding_eq_toByteArray_ofNat (o : ByteArray) (readAddr : ℕ)
    (h : readAddr + 32 ≤ o.size) :
    o.readWithPadding readAddr 32 =
      UInt256.toByteArray
        (UInt256.ofNat (fromByteArrayBigEndian (o.extract readAddr (readAddr + 32)))) := by
  have hsize : (o.extract readAddr (readAddr + 32)).size = 32 := by
    rw [ByteArray.size_extract]; omega
  rw [readWithPadding_eq_extract o readAddr h]
  symm
  rw [← uInt256OfByteArray_eq (o.extract readAddr (readAddr + 32))]
  rw [← word_toBytesBE_toByteArray_eq_toByteArray
    (uInt256OfByteArray (o.extract readAddr (readAddr + 32)))]
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [List.toList_data_toByteArray]
  simpa [byteArray_toList_eq] using toBytesBE_uInt256OfByteArray_of_size hsize

theorem awInv32 (aw : UInt256) {off : Nat}
    (h : off + 32 ≤ aw.toNat * 32) :
    UInt256.ofNat (MachineState.M aw.toNat off 32) = aw := by
  apply u256_inj
  have hM : MachineState.M aw.toNat off 32 = aw.toNat := by
    simp only [MachineState.M]; rw [max_eq_left]; omega
  rw [hM]; exact congrArg UInt256.toNat (u256_ofNat_toNat aw)

theorem awInv64 (aw : UInt256) {off : Nat}
    (h : off + 64 ≤ aw.toNat * 32) :
    UInt256.ofNat (MachineState.M aw.toNat off 64) = aw := by
  apply u256_inj
  have hM : MachineState.M aw.toNat off 64 = aw.toNat := by
    simp only [MachineState.M]; rw [max_eq_left]; omega
  rw [hM]; exact congrArg UInt256.toNat (u256_ofNat_toNat aw)

theorem awInv160 (aw : UInt256) {off : Nat} (h : off + 160 ≤ aw.toNat * 32) :
    UInt256.ofNat (MachineState.M aw.toNat off 160) = aw := by
  apply u256_inj
  have hM : MachineState.M aw.toNat off 160 = aw.toNat := by
    simp only [MachineState.M]; rw [max_eq_left]; omega
  rw [hM]; exact congrArg UInt256.toNat (u256_ofNat_toNat aw)

theorem zeroes32_size : (ByteArray.zeroes 32).size = 32 := by
  rw [ByteArray_zeroes_size]

/-- `twoWordHashMem` read of `[0,64)` = `key ++ slot`, for any base of size ≥ 64 (the size-96
    library lemma is too specific for the 164-byte post-call buffer). -/
theorem twoWordHashMem_read0_64_of_ge64' (key slot : UInt256) {base : ByteArray}
    (hb : 64 ≤ base.size) :
    (twoWordHashMem key slot base).readWithPadding 0 64 =
      UInt256.toByteArray key ++ UInt256.toByteArray slot := by
  have hinner : ((UInt256.toByteArray key).write 0 base 0 32).size = base.size := by
    rw [write32_eq (UInt256.toByteArray key) base 0 (by rw [toByteArray_size]) (by omega),
      ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract,
      ByteArray.size_extract, toByteArray_size]
    omega
  unfold twoWordHashMem wordAt32Mem wordAt0Mem
  rw [readWithPadding_eq_extract' _ 0 64 (by norm_num) (by norm_num)
      (by rw [write32_eq _ _ 32 (by rw [toByteArray_size]) (by rw [hinner]; omega),
        ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
        ByteArray.size_extract, ByteArray.size_extract, hinner, toByteArray_size]; omega)]
  have hleft :
      ((UInt256.toByteArray slot).write 0 ((UInt256.toByteArray key).write 0 base 0 32) 32
        32).extract
        0 32 = UInt256.toByteArray key := by
    rw [← readWithPadding_eq_extract _ 0
        (by rw [write32_eq _ _ 32 (by rw [toByteArray_size]) (by rw [hinner]; omega),
          ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
          ByteArray.size_extract, ByteArray.size_extract, hinner, toByteArray_size]; omega),
      write32_read_below_len _ _ 32 0 32 (by rw [toByteArray_size]) (by rw [hinner]; omega)
        (by omega) (by rw [hinner]; omega) (by norm_num) (by norm_num),
      write32_read_prefix_len _ _ 0 32 (by rw [toByteArray_size]) (by omega) (by norm_num)
        (by norm_num) (by norm_num)]
    have h := @ByteArray.extract_zero_size (UInt256.toByteArray key)
    rwa [toByteArray_size] at h
  have hright :
      ((UInt256.toByteArray slot).write 0 ((UInt256.toByteArray key).write 0 base 0 32) 32
        32).extract
        32 64 = UInt256.toByteArray slot := by
    rw [← readWithPadding_eq_extract' _ 32 32 (by norm_num) (by norm_num)
        (by rw [write32_eq _ _ 32 (by rw [toByteArray_size]) (by rw [hinner]; omega),
          ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
          ByteArray.size_extract, ByteArray.size_extract, hinner, toByteArray_size]; omega),
      write32_read_prefix_len _ _ 32 32 (by rw [toByteArray_size]) (by rw [hinner]; omega)
        (by norm_num) (by norm_num) (by norm_num)]
    have h := @ByteArray.extract_zero_size (UInt256.toByteArray slot)
    rwa [toByteArray_size] at h
  rw [show ((UInt256.toByteArray slot).write 0 ((UInt256.toByteArray key).write 0 base 0 32) 32
    32).extract
      0 64 =
      ((UInt256.toByteArray slot).write 0 ((UInt256.toByteArray key).write 0 base 0 32) 32
        32).extract
        0 32 ++
      ((UInt256.toByteArray slot).write 0 ((UInt256.toByteArray key).write 0 base 0 32) 32
        32).extract
        32 64 by rw [ByteArray.extract_append_extract]; norm_num,
    hleft, hright]

theorem list_toByteArray_toList (xs : List UInt8) : xs.toByteArray.toList = xs := by
  rw [byteArray_toList_eq]
  simp

theorem byteArray_toList_toByteArray (b : ByteArray) : b.toList.toByteArray = b := by
  apply ByteArray.ext
  rw [List.data_toByteArray, byteArray_toList_eq]

theorem write0_eq_extract_from_of_base_le (src base : ByteArray)
    (srcAddr len : Nat) (hlen : len ≠ 0) (hsrc : srcAddr + len ≤ src.size)
    (hbase : base.size ≤ len) :
    src.write srcAddr base 0 len = src.extract srcAddr (srcAddr + len) := by
  apply ByteArray.ext
  rw [write0_data_from src base srcAddr len hlen hsrc]
  rw [show base.data.extract len base.data.size = (#[] : Array UInt8) from by
    apply Array.extract_eq_empty_of_le
    rw [show base.data.size = base.size from rfl]
    simpa using hbase]
  simp

theorem word_toBytesBE_array_eq_toByteArray (w : UInt256) :
    (ByteArray.mk (EVM.Word.toBytesBE w).toArray) = UInt256.toByteArray w := by
  rw [← word_toBytesBE_toByteArray_eq_toByteArray]
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [List.toList_data_toByteArray]

theorem byteArray_write_read_first_word_back (src base : ByteArray)
    (destAddr len : ℕ) (hlen : len ≠ 0) (hsrc : len ≤ src.size)
    (hword : 32 ≤ len) (hin : destAddr + len ≤ base.size) :
    (src.write 0 base destAddr len).readWithPadding destAddr 32 =
      src.extract 0 32 := by
  rw [write_eq_gen src base destAddr len hlen hsrc hin]
  have hprefix : (base.extract 0 destAddr).size = destAddr := by
    rw [ByteArray.size_extract]
    omega
  have hsrcPrefix : (src.extract 0 len).size = len := by
    rw [ByteArray.size_extract]
    omega
  have htail : (base.extract (destAddr + len) base.size).size = base.size - (destAddr + len) := by
    rw [ByteArray.size_extract]
    omega
  rw [readWithPadding_eq_extract _ destAddr (by
    rw [ByteArray.append_assoc, ByteArray.size_append, ByteArray.size_append, hprefix,
      hsrcPrefix, htail]
    omega)]
  rw [ByteArray.append_assoc]
  rw [extract_append_right_window (base.extract 0 destAddr)
    (src.extract 0 len ++ base.extract (destAddr + len) base.size)
    destAddr (destAddr + 32) (by rw [hprefix])]
  rw [show destAddr - (base.extract 0 destAddr).size = 0 by rw [hprefix]; omega]
  rw [show destAddr + 32 - (base.extract 0 destAddr).size = 32 by
    rw [hprefix]; omega]
  rw [extract_append_left (src.extract 0 len)
    (base.extract (destAddr + len) base.size) 0 32 (by rw [hsrcPrefix]; omega)]
  exact extract_prefix src len 0 32 hword

theorem byteArray_write_read_second_word_back (src base : ByteArray)
    (destAddr len : ℕ) (hlen : len ≠ 0) (hsrc : len ≤ src.size)
    (hword : 64 ≤ len) (hin : destAddr + len ≤ base.size) :
    (src.write 0 base destAddr len).readWithPadding (destAddr + 32) 32 =
      src.extract 32 64 := by
  rw [write_eq_gen src base destAddr len hlen hsrc hin]
  have hprefix : (base.extract 0 destAddr).size = destAddr := by
    rw [ByteArray.size_extract]
    omega
  have hsrcPrefix : (src.extract 0 len).size = len := by
    rw [ByteArray.size_extract]
    omega
  have htail : (base.extract (destAddr + len) base.size).size = base.size - (destAddr + len) := by
    rw [ByteArray.size_extract]
    omega
  rw [readWithPadding_eq_extract _ (destAddr + 32) (by
    rw [ByteArray.append_assoc, ByteArray.size_append, ByteArray.size_append, hprefix,
      hsrcPrefix, htail]
    omega)]
  rw [ByteArray.append_assoc]
  rw [extract_append_right_window (base.extract 0 destAddr)
    (src.extract 0 len ++ base.extract (destAddr + len) base.size)
    (destAddr + 32) (destAddr + 32 + 32) (by rw [hprefix]; omega)]
  rw [show destAddr + 32 - (base.extract 0 destAddr).size = 32 by
    rw [hprefix]; omega]
  rw [show destAddr + 32 + 32 - (base.extract 0 destAddr).size = 64 by
    rw [hprefix]; omega]
  rw [extract_append_left (src.extract 0 len)
    (base.extract (destAddr + len) base.size) 32 64 (by rw [hsrcPrefix]; omega)]
  exact extract_prefix src len 32 64 hword

theorem byteArray_write_extend_read_first_word_back (src base : ByteArray)
    (destAddr len : Nat) (hlen : len ≠ 0) (hsrc : len ≤ src.size)
    (hword : 32 ≤ len) (hdest : destAddr ≤ base.size)
    (hext : base.size < destAddr + len) :
    (src.write 0 base destAddr len).readWithPadding destAddr 32 =
      src.extract 0 32 := by
  rw [write_eq_gen_extend src base destAddr len hlen hsrc hdest hext]
  have hprefix : (base.extract 0 destAddr).size = destAddr := by
    rw [ByteArray.size_extract]
    omega
  have hsrcPrefix : (src.extract 0 len).size = len := by
    rw [ByteArray.size_extract]
    omega
  rw [readWithPadding_eq_extract _ destAddr (by
    rw [ByteArray.size_append, hprefix, hsrcPrefix]
    omega)]
  rw [extract_append_right_window (base.extract 0 destAddr) (src.extract 0 len)
    destAddr (destAddr + 32) (by rw [hprefix])]
  rw [show destAddr - (base.extract 0 destAddr).size = 0 by rw [hprefix]; omega]
  rw [show destAddr + 32 - (base.extract 0 destAddr).size = 32 by
    rw [hprefix]; omega]
  exact extract_prefix src len 0 32 hword

theorem mk_toArray_eq (l : List UInt8) : (⟨l.toArray⟩ : ByteArray) = l.toByteArray := by
  rw [← List.data_toByteArray]

theorem zeroBytes_toByteArray (n : Nat) (hn : n ≤ 32) :
    (ABI.zeroBytes n).toByteArray =
      (UInt256.toByteArray ⟨0⟩).extract 0 n := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
    toByteArray_eq_toBytesBE]
  have hz : EVM.Word.toBytesBE (⟨0⟩ : UInt256) = List.replicate 32 0 := by
    decide +kernel
  rw [show ((EVM.Word.toBytesBE (⟨0⟩ : UInt256)).toArray).toList =
      EVM.Word.toBytesBE (⟨0⟩ : UInt256) by simp, hz]
  rw [List.toList_data_toByteArray]
  simp only [ABI.zeroBytes, Nat.sub_zero, List.drop_zero]
  change List.replicate n 0 = (List.replicate 32 0).take n
  rw [List.take_replicate, Nat.min_eq_left hn]

theorem zeroReturndataWrite_eq (out mem : ByteArray) :
    out.write 0 mem 128 (min (⟨0⟩ : UInt256) (UInt256.ofNat out.size)).toNat = mem := by
  have hmin :
      (min (⟨0⟩ : UInt256) (UInt256.ofNat out.size)).toNat = 0 := by
    have hle : (⟨0⟩ : UInt256) ≤ UInt256.ofNat out.size := by
      show (0 : Nat) ≤ (UInt256.ofNat out.size).val.val
      exact Nat.zero_le _
    simp [min, hle]
  simp [hmin, byteArray_write_len_zero]

theorem write32_size_of_end_le (mem : ByteArray) (word : UInt256)
    (off : Nat) (hend : off + 32 ≤ mem.size) :
    ((UInt256.toByteArray word).write 0 mem off 32).size = mem.size := by
  exact toByteArray_write32_size_of_le mem word off mem.size mem.size rfl
    (by omega) (max_eq_left hend)

theorem bytesToWord_drop_take32_eq_extract (out : ByteArray) (start : Nat) :
    ABI.bytesToWord ((out.toList.drop start).take 32) =
      UInt256.ofNat (fromByteArrayBigEndian (out.extract start (start + 32))) := by
  unfold ABI.bytesToWord fromByteArrayBigEndian
  congr 1
  rw [byteArray_toList_eq (out.extract start (start + 32)), ByteArray.data_extract,
    Array.toList_extract, List.extract_eq_take_drop, byteArray_toList_eq]
  simp [byteArray_toList_eq]

theorem machineState_M_endWrite (aw : Nat) :
    MachineState.M aw (32 * aw) 32 = aw + 1 := by
  show max aw ((32 * aw + 32 + 31) / 32) = aw + 1
  rw [show 32 * aw + 32 + 31 = 32 * (aw + 1) + 31 from by ring,
    Nat.mul_add_div (by norm_num), show (31 : Nat) / 32 = 0 from by norm_num]
  omega

/-- A read fully inside memory (`f+l ≤ 32·s`) does not change active words. -/
theorem machineState_M_inBounds {s f l : Nat} (h : f + l ≤ 32 * s) : MachineState.M s f l = s := by
  rcases Nat.eq_zero_or_pos l with hl | hl
  · simp [MachineState.M, hl]
  · obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    show max s ((f + (l' + 1) + 31) / 32) = s
    have hlt : (f + (l' + 1) + 31) / 32 < s + 1 := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]; omega
    omega

theorem byteArray_mk_toArray_eq_toByteArray (xs : List UInt8) :
    ByteArray.mk xs.toArray = xs.toByteArray := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  change xs.toArray.toList = xs.toByteArray.data.toList
  rw [show xs.toArray.toList = xs by simp]
  rw [List.toList_data_toByteArray]

theorem keccak_toList_length (bytes : ByteArray) : (KEC bytes).toList.length = 32 := by
  rw [byteArray_toList_eq, Array.length_toList]
  exact keccak_size bytes

theorem write_from_gap_eq (src base : ByteArray) (srcAddr destAddr len : Nat)
    (hlen : len ≠ 0) (hsrc : srcAddr + len ≤ src.size) (hge : base.size ≤ destAddr)
    (_hgap : destAddr - base.size < USize.size) :
    src.write srcAddr base destAddr len =
      base ++ ByteArray.zeroes (destAddr - base.size) ++
        src.extract srcAddr (srcAddr + len) := by
  apply ByteArray.ext
  unfold ByteArray.write
  rw [if_neg hlen, if_neg (show ¬ srcAddr ≥ src.size from by omega)]
  have hcopy : min len (src.size - srcAddr) = len := by omega
  have htail : min base.size (destAddr + len) - (destAddr + len) = 0 := by omega
  simp only [hcopy, htail, ByteArray.data_copySlice, ByteArray.data_append,
    ByteArray.data_extract]
  have hpz : (ByteArray.zeroes (destAddr - base.size)).data.size =
      destAddr - base.size := by
    rw [show (ByteArray.zeroes (destAddr - base.size)).data.size =
          (ByteArray.zeroes (destAddr - base.size)).size from rfl,
      ByteArray_zeroes_size]
  have hDsz :
      (base.data ++
        (ByteArray.zeroes (destAddr - base.size)).data).size =
        destAddr := by
    rw [Array.size_append, hpz, show base.data.size = base.size from rfl]
    omega
  rw [show (ByteArray.zeroes 0).data = (#[] : Array UInt8) from by
    rw [zeroes_zero (n := 0) (by rfl)]
    rfl]
  simp only [Array.append_empty, Nat.add_zero]
  rw [show min len (src.data.size - srcAddr) = len by
    have : src.data.size = src.size := rfl
    omega]
  rw [Array.extract_eq_self_of_le (by rw [hDsz])]
  rw [show (base.data ++
        (ByteArray.zeroes (destAddr - base.size)).data).extract
          (destAddr + len) = (#[] : Array UInt8) from by
    apply Array.extract_eq_empty_of_le
    rw [hDsz]
    omega]
  simp [Array.append_assoc]

theorem byteArray_extract_empty_of_le (b : ByteArray) {i j : ℕ} (h : j ≤ i) :
    b.extract i j = ByteArray.empty := by
  apply ByteArray.ext
  rw [ByteArray.data_extract]
  exact Array.extract_eq_empty_of_le (le_trans (Nat.min_le_left j b.data.size) h)

theorem bytesToWord_drop_take32_eq_extract' (out : ByteArray) (start : ℕ) :
    ABI.bytesToWord ((out.toList.drop start).take 32) =
      UInt256.ofNat (fromByteArrayBigEndian (out.extract start (start + 32))) := by
  unfold ABI.bytesToWord fromByteArrayBigEndian
  congr 1
  rw [byteArray_toList_eq (out.extract start (start + 32)), ByteArray.data_extract,
    Array.toList_extract, List.extract_eq_take_drop, byteArray_toList_eq]
  rw [byteArray_toList_eq]
  simp

theorem write32_read_above_from (src base : ByteArray) (srcAddr destAddr readAddr : ℕ)
    (hsrc : srcAddr + 32 ≤ src.size) (hinwrite : destAddr + 32 ≤ base.size)
    (habove : destAddr + 32 ≤ readAddr) (hin : readAddr + 32 ≤ base.size) :
    (src.write srcAddr base destAddr 32).readWithPadding readAddr 32 =
      base.readWithPadding readAddr 32 := by
  have hbsz : (base.extract 0 destAddr).size = destAddr := by
    rw [ByteArray.size_extract]
    omega
  have hsz32 : (src.extract srcAddr (srcAddr + 32)).size = 32 := by
    rw [ByteArray.size_extract]
    omega
  have hcsz : (base.extract (destAddr + 32) base.size).size =
      base.size - (destAddr + 32) := by
    rw [ByteArray.size_extract]
    omega
  have habsz :
      (base.extract 0 destAddr ++ src.extract srcAddr (srcAddr + 32)).size =
        destAddr + 32 := by
    rw [ByteArray.size_append, hbsz, hsz32]
  rw [write_eq_gen_from src base srcAddr destAddr 32 (by decide) hsrc hinwrite,
    readWithPadding_eq_extract _ readAddr
      (by rw [ByteArray.size_append, habsz, hcsz]; omega),
    readWithPadding_eq_extract _ readAddr (by omega),
    extract_append_right_window _ _ _ _ (by rw [habsz]; omega), habsz,
    extract_extract_BA,
    show destAddr + 32 + (readAddr - (destAddr + 32)) = readAddr from by omega,
    show min (destAddr + 32 + (readAddr + 32 - (destAddr + 32))) base.size =
      readAddr + 32 from by omega]

theorem byteArray_write_size_ge_base
    (src base : ByteArray) (srcOff destOff len : Nat) :
    base.size ≤ (src.write srcOff base destOff len).size := by
  unfold ByteArray.write
  split
  · simp
  · split
    · change base.data.size ≤
        (ByteArray.copySlice (ByteArray.zeroes (min len (base.size - destOff))) 0 base
          (min destOff base.size) (min len (base.size - destOff)) true).data.size
      rw [ByteArray.data_copySlice]
      simp [Array.size_append, Array.size_extract]
      omega
    · change base.data.size ≤
        (ByteArray.copySlice
          (src ++ ByteArray.zeroes
            (min base.size (destOff + len) - (destOff + min len (src.size - srcOff))))
          srcOff (base ++ ByteArray.zeroes (destOff - base.size)) destOff
          (min len (src.size - srcOff) +
            (min base.size (destOff + len) - (destOff + min len (src.size - srcOff))))
          true).data.size
      rw [ByteArray.data_copySlice]
      simp [Array.size_append, Array.size_extract]
      omega

theorem toByteArray_uInt256OfByteArray_of_size32 {arr : ByteArray}
    (hsize : arr.size = 32) :
    UInt256.toByteArray (uInt256OfByteArray arr) = arr := by
  rw [← word_toBytesBE_toByteArray_eq_toByteArray (uInt256OfByteArray arr),
    toBytesBE_uInt256OfByteArray_of_size hsize, byteArray_toList_toByteArray]

theorem write32_read_above_from' (src base : ByteArray) (srcAddr destAddr readAddr : ℕ)
    (hsrc : srcAddr + 32 ≤ src.size) (hlo : destAddr ≤ base.size)
    (habove : destAddr + 32 ≤ readAddr) (hin : readAddr + 32 ≤ base.size) :
    (src.write srcAddr base destAddr 32).readWithPadding readAddr 32 =
      base.readWithPadding readAddr 32 := by
  have hbsz : (base.extract 0 destAddr).size = destAddr := by
    rw [ByteArray.size_extract]
    omega
  have hsrcsz : (src.extract srcAddr (srcAddr + 32)).size = 32 := by
    rw [ByteArray.size_extract]
    omega
  have hcsz : (base.extract (destAddr + 32) base.size).size =
      base.size - (destAddr + 32) := by
    rw [ByteArray.size_extract]
    omega
  have habsz :
      (base.extract 0 destAddr ++ src.extract srcAddr (srcAddr + 32)).size =
        destAddr + 32 := by
    rw [ByteArray.size_append, hbsz, hsrcsz]
  rw [write_eq_gen_from src base srcAddr destAddr 32 (by decide) hsrc (by omega),
      readWithPadding_eq_extract _ readAddr
        (by rw [ByteArray.size_append, habsz, hcsz]; omega),
      readWithPadding_eq_extract _ readAddr (by omega),
      extract_append_right_window _ _ _ _ (by rw [habsz]; omega), habsz,
      extract_extract_BA,
      show destAddr + 32 + (readAddr - (destAddr + 32)) = readAddr from by omega,
      show min (destAddr + 32 + (readAddr + 32 - (destAddr + 32))) base.size =
          readAddr + 32 from by omega]

theorem awM0_eq (aw : UInt256) (h : 1 ≤ aw.toNat) :
    UInt256.ofNat (MachineState.M aw.toNat 0 32) = aw := by
  apply u256_inj
  have hM : MachineState.M aw.toNat 0 32 = aw.toNat := by
    simp only [MachineState.M]; change max aw.toNat 1 = aw.toNat; exact max_eq_left h
  rw [hM]; exact congrArg UInt256.toNat (u256_ofNat_toNat aw)

theorem awMemPtr_eq (aw : UInt256) (memPtr : Nat)
    (h : memPtr + 32 ≤ aw.toNat * 32) :
    UInt256.ofNat (MachineState.M aw.toNat memPtr 32) = aw := by
  apply u256_inj
  have hM : MachineState.M aw.toNat memPtr 32 = aw.toNat := by
    simp only [MachineState.M]
    rw [max_eq_left]
    omega
  rw [hM]; exact congrArg UInt256.toNat (u256_ofNat_toNat aw)

theorem byteArray_extract0_toList (b : ByteArray) (r : ℕ) :
    (b.extract 0 r).toList = b.toList.take r := by
  rw [byteArray_toList_eq, byteArray_toList_eq, ByteArray.data_extract, Array.toList_extract]; simp

theorem fromBytesBE_word (w : UInt256) : fromBytesBigEndian (EVM.Word.toBytesBE w) = w.toNat := by
  have h := congrArg fromByteArrayBigEndian (word_toBytesBE_toByteArray_eq_toByteArray w)
  simpa [fromByteArrayBigEndian, byteArray_toList_eq] using
    h.trans (fromByteArrayBigEndian_toByteArray w)

theorem bytesBE_extract_high (w : UInt256) (r : ℕ) (hr : r ≤ 32) :
    fromBytesBigEndian ((w.toByteArray.extract 0 r).toList) = w.toNat / 2 ^ (8 * (32 - r)) := by
  have hbs : (w.toByteArray).toList = EVM.Word.toBytesBE w := by
    rw [toByteArray_eq_toBytesBE]; simp [byteArray_toList_eq]
  have hlen : (EVM.Word.toBytesBE w).length = 32 := by
    rw [← hbs, byteArray_toList_eq, Array.length_toList]; exact toByteArray_size w
  rw [byteArray_extract0_toList, hbs]
  have hdroplen : ((EVM.Word.toBytesBE w).drop r).length = 32 - r := by
    rw [List.length_drop, hlen]
  have key := fromBytesBigEndian_append_div ((EVM.Word.toBytesBE w).take r)
    ((EVM.Word.toBytesBE w).drop r)
  rw [List.take_append_drop, hdroplen] at key
  rw [← key, fromBytesBE_word]

/-- **Tail-mask reconciliation (the crux).**  The runtime's masked last data word `~(2^(8·(32-r))-1) &
    w` — clearing the low `8·(32-r)` bytes — equals the ABI's `w`-prefix `extract 0 r` zero-padded to a
    full word.  Shared by the short case (`r = len`) and the long final word (`r = len mod 32`). -/
theorem tailMask_toByteArray (w L : UInt256) (hr : 0 < L.toNat) (hr31 : L.toNat ≤ 31) :
    UInt256.toByteArray (UInt256.land (UInt256.lnot (UInt256.sub
        (UInt256.exp ⟨256⟩ (UInt256.sub ⟨32⟩ L)) ⟨1⟩)) w) =
      ⟨((w.toByteArray.extract 0 L.toNat).toList ++ List.replicate (32 - L.toNat) 0).toArray⟩ := by
  have hr32 : L.toNat ≤ 32 := by omega
  have h32 : (⟨32⟩ : UInt256).toNat = 32 := by decide
  have h1 : (⟨1⟩ : UInt256).toNat = 1 := by decide
  have hwlt : w.toNat < 2 ^ 256 := by
    change w.val.val < 2 ^ 256; simpa [UInt256.size] using w.val.isLt
  have hsubeq : UInt256.sub ⟨32⟩ L = UInt256.ofNat (32 - L.toNat) := by
    apply u256_inj
    rw [usub_toNat (by rw [h32]; exact hr32), h32,
      ulit_toNat' _ (by rw [show UInt256.size = 2 ^ 256 from by decide]; omega)]
  have hexp : (UInt256.exp ⟨256⟩ (UInt256.sub ⟨32⟩ L)).toNat = 2 ^ (8 * (32 - L.toNat)) := by
    rw [hsubeq, exp256_toNat (32 - L.toNat) (by omega),
      show (256 : ℕ) = 2 ^ 8 from by norm_num, ← Nat.pow_mul]
  have h2mpos : 1 ≤ 2 ^ (8 * (32 - L.toNat)) := Nat.one_le_two_pow
  have h2mle : 2 ^ (8 * (32 - L.toNat)) ≤ 2 ^ 256 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hX : (UInt256.sub (UInt256.exp ⟨256⟩ (UInt256.sub ⟨32⟩ L)) ⟨1⟩).toNat
      = 2 ^ (8 * (32 - L.toNat)) - 1 := by
    rw [usub_toNat (by rw [h1, hexp]; exact h2mpos), hexp, h1]
  have hlnotX : (UInt256.lnot (UInt256.sub (UInt256.exp ⟨256⟩ (UInt256.sub ⟨32⟩ L)) ⟨1⟩)).toNat
      = 2 ^ 256 - 2 ^ (8 * (32 - L.toNat)) := by
    rw [lnot_toNat_gen, hX]; omega
  have hlnotXeq : UInt256.lnot (UInt256.sub (UInt256.exp ⟨256⟩ (UInt256.sub ⟨32⟩ L)) ⟨1⟩)
      = UInt256.ofNat (2 ^ 256 - 2 ^ (8 * (32 - L.toNat))) := by
    apply u256_inj
    rw [hlnotX, ulit_toNat' _ (by rw [show UInt256.size = 2 ^ 256 from by decide]; omega)]
  have hmask : (UInt256.land (UInt256.lnot (UInt256.sub
        (UInt256.exp ⟨256⟩ (UInt256.sub ⟨32⟩ L)) ⟨1⟩)) w).toNat
      = w.toNat / 2 ^ (8 * (32 - L.toNat)) * 2 ^ (8 * (32 - L.toNat)) := by
    rw [hlnotXeq]
    exact u256_land_high_mask_toNat w (8 * (32 - L.toNat)) (by omega)
  have hextlen : (w.toByteArray.extract 0 L.toNat).toList.length = L.toNat := by
    rw [byteArray_extract0_toList, List.length_take, byteArray_toList_eq, Array.length_toList]
    have hsz : (w.toByteArray).data.size = 32 := toByteArray_size w
    omega
  have hlist : EVM.Word.toBytesBE (UInt256.land (UInt256.lnot (UInt256.sub
        (UInt256.exp ⟨256⟩ (UInt256.sub ⟨32⟩ L)) ⟨1⟩)) w)
      = (w.toByteArray.extract 0 L.toNat).toList ++ List.replicate (32 - L.toNat) 0 := by
    apply fromBytesBigEndian_inj_of_length
    · rw [word_toBytesBE_length_32, List.length_append, hextlen, List.length_replicate]; omega
    · rw [fromBytesBE_word, hmask, fromBytesBigEndian_append_zeros,
        bytesBE_extract_high w L.toNat hr32]
  rw [toByteArray_eq_toBytesBE, hlist]

theorem bytearray_append_list_eq (X : ByteArray) (Y : List UInt8) :
    X ++ Y.toByteArray = ⟨(X.toList ++ Y).toArray⟩ := by
  rw [mk_toArray_eq, List.toByteArray_append, byteArray_toList_toByteArray]

/-- A 32-byte in-bounds memory read round-trips through `uInt256OfByteArray`: the bytes the copy loop
    re-stores (`MLOAD`'s `ofNat ∘ fromBE`, then `MSTORE`'s `toByteArray`) are exactly the source bytes. -/
theorem read32_roundtrip (mem : ByteArray) (addr : ℕ) (h : addr + 32 ≤ mem.size) :
    mem.readWithPadding addr 32
      = UInt256.toByteArray (uInt256OfByteArray (mem.readWithPadding addr 32)) := by
  have hsz : (mem.readWithPadding addr 32).size = 32 := by
    rw [readWithPadding_eq_extract mem addr h, ByteArray.size_extract]; omega
  rw [← word_toBytesBE_toByteArray_eq_toByteArray,
    toBytesBE_uInt256OfByteArray_of_size hsz]
  apply ByteArray.ext
  apply Array.ext'
  rw [byteArray_toList_eq] at *
  rw [List.toList_data_toByteArray]

theorem write0_size_ge_32 (src base : ByteArray) (srcAddr : ℕ)
    (hsrc : srcAddr + 32 ≤ src.size) :
    32 ≤ (src.write srcAddr base 0 32).size := by
  show 32 ≤ (src.write srcAddr base 0 32).data.size
  rw [write0_data_from src base srcAddr 32 (by decide) hsrc, Array.size_append]
  have hpart : (src.data.extract srcAddr (srcAddr + 32)).size = 32 := by
    rw [Array.size_extract]
    have : src.data.size = src.size := rfl
    omega
  omega

theorem activeWords_call_empty (aw fp : UInt256) :
    UInt256.ofNat
      (MachineState.M (MachineState.M aw.toNat fp.toNat (⟨0⟩ : UInt256).toNat)
        fp.toNat (⟨0⟩ : UInt256).toNat) = aw := by
  simpa [MachineState.M] using (u256_ofNat_toNat aw)

theorem activeWords_mstore0_of_ge3 {aw : UInt256} (haw : 3 ≤ aw.toNat) :
    UInt256.ofNat (MachineState.M aw.toNat 0 32) = aw := by
  apply u256_inj
  simp [MachineState.M]
  rw [UInt256.toNat_ofNat_of_lt]
  · omega
  · exact lt_of_le_of_lt (by omega : max aw.toNat 1 ≤ aw.toNat) aw.val.isLt

theorem activeWords_mstore32_of_ge3 {aw : UInt256} (haw : 3 ≤ aw.toNat) :
    UInt256.ofNat (MachineState.M aw.toNat 32 32) = aw := by
  apply u256_inj
  simp [MachineState.M]
  rw [UInt256.toNat_ofNat_of_lt]
  · omega
  · exact lt_of_le_of_lt (by omega : max aw.toNat 2 ≤ aw.toNat) aw.val.isLt

theorem activeWords_mstore4_of_ge3 {aw : UInt256} (haw : 3 ≤ aw.toNat) :
    UInt256.ofNat (MachineState.M aw.toNat 4 32) = aw := by
  apply u256_inj
  simp [MachineState.M]
  rw [UInt256.toNat_ofNat_of_lt]
  · omega
  · exact lt_of_le_of_lt (by omega : max aw.toNat 2 ≤ aw.toNat) aw.val.isLt

theorem activeWords_keccak64_of_ge3 {aw : UInt256} (haw : 3 ≤ aw.toNat) :
    UInt256.ofNat (MachineState.M aw.toNat 0 64) = aw := by
  apply u256_inj
  simp [MachineState.M]
  rw [UInt256.toNat_ofNat_of_lt]
  · omega
  · exact lt_of_le_of_lt (by omega : max aw.toNat 2 ≤ aw.toNat) aw.val.isLt

theorem activeWords_mload64_of_ge3 {aw : UInt256} (haw : 3 ≤ aw.toNat) :
    UInt256.ofNat (MachineState.M aw.toNat 64 32) = aw := by
  apply u256_inj
  simp [MachineState.M]
  rw [UInt256.toNat_ofNat_of_lt]
  · omega
  · exact lt_of_le_of_lt (by omega : max aw.toNat 3 ≤ aw.toNat) aw.val.isLt

theorem activeWords_expand_ge3 {aw off len : UInt256} (haw : 3 ≤ aw.toNat) :
    3 ≤ (UInt256.ofNat (MachineState.M aw.toNat off.toNat len.toNat)).toNat := by
  unfold MachineState.M
  split
  · have h : UInt256.ofNat aw.toNat = aw := u256_ofNat_toNat aw
    rw [h]
    exact haw
  · have hterm : (off.toNat + len.toNat + 31) / 32 < UInt256.size := by
      apply Nat.div_lt_of_lt_mul
      have hoff : off.toNat < 2 ^ 256 := by
        change off.val.val < 2 ^ 256
        exact off.val.isLt
      have hlen : len.toNat < 2 ^ 256 := by
        change len.val.val < 2 ^ 256
        exact len.val.isLt
      change off.toNat + len.toNat + 31 < 32 * 2 ^ 256
      omega
    have hmax : max aw.toNat ((off.toNat + len.toNat + 31) / 32) < UInt256.size :=
      max_lt aw.val.isLt hterm
    rw [UInt256.toNat_ofNat_of_lt hmax]
    exact le_trans haw (Nat.le_max_left _ _)

theorem activeWords_expand_mul32_lt_size {aw off len : UInt256}
    (hawSmall : aw.toNat * 32 < UInt256.size)
    (hbound : off.toNat + len.toNat + 31 < UInt256.size) :
    (UInt256.ofNat (MachineState.M aw.toNat off.toNat len.toNat)).toNat * 32 <
      UInt256.size := by
  unfold MachineState.M
  split
  · have h : UInt256.ofNat aw.toNat = aw := u256_ofNat_toNat aw
    rw [h]
    exact hawSmall
  · let n := off.toNat + len.toNat + 31
    have hdivMul : (n / 32) * 32 ≤ n := Nat.div_mul_le_self n 32
    have htermSmall : (n / 32) * 32 < UInt256.size := by
      exact lt_of_le_of_lt hdivMul (by simpa [n] using hbound)
    have hmaxSmall : max aw.toNat (n / 32) * 32 < UInt256.size := by
      rw [Nat.max_def]
      split <;> omega
    have hmaxLt : max aw.toNat (n / 32) < UInt256.size := by
      omega
    rw [UInt256.toNat_ofNat_of_lt hmaxLt]
    simpa [n] using hmaxSmall

theorem not_mload_oob_after_M32 {aw off : UInt256}
    (hsmall :
      (UInt256.ofNat (MachineState.M aw.toNat off.toNat 32)).toNat * 32 <
        UInt256.size) :
    ¬ (off ≥ (UInt256.ofNat (MachineState.M aw.toNat off.toNat 32)) * ⟨32⟩) := by
  intro h
  let aw' := UInt256.ofNat (MachineState.M aw.toNat off.toNat 32)
  have hmul : (aw' * (⟨32⟩ : UInt256)).toNat = aw'.toNat * 32 := by
    rw [u256_mul_op_toNat]
    exact Nat.mod_eq_of_lt (by simpa [aw'] using hsmall)
  have hceil : off.toNat < ((off.toNat + 32 + 31) / 32) * 32 := by
    omega
  have htermDivLt : ((off.toNat + 32 + 31) / 32) < UInt256.size := by
    apply Nat.div_lt_of_lt_mul
    have hoff : off.toNat < 2 ^ 256 := by
      change off.val.val < 2 ^ 256
      exact off.val.isLt
    change off.toNat + 32 + 31 < 32 * 2 ^ 256
    omega
  have htermLt : max aw.toNat ((off.toNat + 32 + 31) / 32) < UInt256.size :=
    max_lt aw.val.isLt htermDivLt
  have hcover : off.toNat < aw'.toNat * 32 := by
    dsimp [aw']
    simp [MachineState.M, UInt256.toNat_ofNat_of_lt htermLt]
    exact lt_of_lt_of_le hceil (Nat.mul_le_mul_right 32 (Nat.le_max_right _ _))
  change off.toNat ≥ (aw' * ⟨32⟩ : UInt256).toNat at h
  rw [hmul] at h
  omega

theorem twoWordWrite_read0_64_any (mem : ByteArray) (key slot : UInt256) :
    (((UInt256.toByteArray slot).write 0
      ((UInt256.toByteArray key).write 0 mem 0 32) 32 32).readWithPadding 0 64) =
      UInt256.toByteArray key ++ UInt256.toByteArray slot := by
  let mem1 := (UInt256.toByteArray key).write 0 mem 0 32
  have hmem1size : 32 ≤ mem1.size := by
    dsimp [mem1]
    rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by omega)]
    rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
      ByteArray.size_extract, ByteArray.size_extract, toByteArray_size]
    omega
  have hslotExtract : (UInt256.toByteArray slot).extract 0 32 = UInt256.toByteArray slot := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray slot).size ≤ 32
      rw [toByteArray_size])
  have hkeyExtract : (UInt256.toByteArray key).extract 0 32 = UInt256.toByteArray key := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray key).size ≤ 32
      rw [toByteArray_size])
  have hmem1extract : mem1.extract 0 32 = UInt256.toByteArray key := by
    have hmem1read : mem1.readWithPadding 0 32 = UInt256.toByteArray key := by
      dsimp [mem1]
      rw [write0_read_back_gen _ _ 32 (by decide) (by rw [toByteArray_size])
        (by norm_num)]
      exact hkeyExtract
    rw [← readWithPadding_eq_extract mem1 0 hmem1size]
    exact hmem1read
  rw [show ((UInt256.toByteArray slot).write 0
      ((UInt256.toByteArray key).write 0 mem 0 32) 32 32) =
        (UInt256.toByteArray slot).write 0 mem1 32 32 by rfl]
  rw [readWithPadding_eq_extract' _ 0 64 (by omega) (by norm_num) (by
    rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by omega)]
    rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
      ByteArray.size_extract, ByteArray.size_extract, toByteArray_size]
    omega)]
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by omega)]
  let A := mem1.extract 0 32
  let B := (UInt256.toByteArray slot).extract 0 32
  let C := mem1.extract (32 + 32) mem1.size
  have hAsize : A.size = 32 := by
    dsimp [A]
    rw [ByteArray.size_extract]
    omega
  have hBsize : B.size = 32 := by
    dsimp [B]
    rw [ByteArray.size_extract, toByteArray_size]
    omega
  have hABsize : (A ++ B).size = 64 := by
    rw [ByteArray.size_append, hAsize, hBsize]
  change (A ++ B ++ C).extract 0 (0 + 64) =
    UInt256.toByteArray key ++ UInt256.toByteArray slot
  rw [show 0 + 64 = 64 by omega]
  rw [extract_append_left (A ++ B) C 0 64 (by rw [hABsize])]
  rw [← hABsize, byteArray_extract_self]
  dsimp [A, B]
  rw [hmem1extract, hslotExtract]

theorem readWithPadding_split_32_1_32 (mem : ByteArray) (base : Nat)
    (h : base + 65 ≤ mem.size) :
    mem.readWithPadding base 65 =
      mem.readWithPadding base 32 ++ mem.readWithPadding (base + 32) 1 ++
        mem.readWithPadding (base + 33) 32 := by
  rw [readWithPadding_eq_extract' mem base 65 (by norm_num) (by norm_num) h]
  rw [readWithPadding_eq_extract' mem base 32 (by norm_num) (by norm_num) (by omega)]
  rw [readWithPadding_eq_extract' mem (base + 32) 1 (by norm_num) (by norm_num) (by omega)]
  rw [readWithPadding_eq_extract' mem (base + 33) 32 (by norm_num) (by norm_num) (by omega)]
  rw [show base + 65 = base + 32 + 33 by omega]
  rw [show base + 33 = base + 32 + 1 by omega]
  have hsplit1 :
      mem.extract base (base + 65) =
        mem.extract base (base + 32) ++ mem.extract (base + 32) (base + 65) := by
    symm
    rw [ByteArray.extract_append_extract]
    congr <;> omega
  have hsplit2 :
      mem.extract (base + 32) (base + 65) =
        mem.extract (base + 32) (base + 33) ++ mem.extract (base + 33) (base + 65) := by
    symm
    rw [ByteArray.extract_append_extract]
    congr <;> omega
  rw [hsplit1, hsplit2]
  rw [show base + 32 + 1 = base + 33 by omega]
  rw [show base + 32 + 33 = base + 65 by omega]
  rw [ByteArray.append_assoc]

theorem mload_of_read {mem : ByteArray} {fp packedLen : UInt256}
    (hmem : fp.toNat < mem.size)
    (hread : mem.readWithPadding fp.toNat 32 = UInt256.toByteArray packedLen) :
    (if fp.toNat ≥ mem.size then ⟨0⟩
     else UInt256.ofNat (fromByteArrayBigEndian (mem.readWithPadding fp.toNat 32))) =
      packedLen :=
  mloadWordValue_of_readWithPadding hmem hread

theorem toByteArray_extract0_32 (w : UInt256) :
    (UInt256.toByteArray w).extract 0 32 = UInt256.toByteArray w := by
  apply ByteArray.ext
  rw [ByteArray.data_extract]
  exact Array.extract_eq_self_of_le (by
    change (UInt256.toByteArray w).size ≤ 32
    rw [toByteArray_size])

theorem writeWord_size_ge_mem {mem : ByteArray} {off : Nat} {word : UInt256}
    (hin : off ≤ mem.size) :
    mem.size ≤ (word.toByteArray.write 0 mem off 32).size := by
  rw [write32_eq (UInt256.toByteArray word) mem off
      (by rw [toByteArray_size]) hin]
  have hhead : (mem.extract 0 off).size = off := by
    rw [ByteArray.size_extract]
    omega
  have hword : ((UInt256.toByteArray word).extract 0 32).size = 32 := by
    rw [ByteArray.size_extract, toByteArray_size]
    omega
  by_cases htailIn : off + 32 ≤ mem.size
  · have htail :
        (mem.extract (off + 32) mem.size).size =
          mem.size - (off + 32) := by
      rw [ByteArray.size_extract]
      omega
    rw [ByteArray.size_append, ByteArray.size_append, hhead, hword, htail]
    omega
  · have htail : (mem.extract (off + 32) mem.size).size = 0 := by
      rw [ByteArray.size_extract]
      omega
    rw [ByteArray.size_append, ByteArray.size_append, hhead, hword, htail]
    omega

theorem writeWord_size_gt64_of_mem {mem : ByteArray} {off : Nat} {word : UInt256}
    (hmem : 64 < mem.size) (hin : off ≤ mem.size) :
    64 < (word.toByteArray.write 0 mem off 32).size :=
  lt_of_lt_of_le hmem (writeWord_size_ge_mem (mem := mem) (off := off) (word := word) hin)

theorem wordReturnWrite_preserves_read64 {mem : ByteArray} {len freePtr : UInt256}
    (hptr : 96 ≤ freePtr.toNat) (hin : freePtr.toNat ≤ mem.size)
    (hread : mem.readWithPadding 64 32 = UInt256.toByteArray freePtr) :
    (len.toByteArray.write 0 mem freePtr.toNat 32).readWithPadding 64 32 =
      UInt256.toByteArray freePtr := by
  rw [write32_read_below (UInt256.toByteArray len) mem freePtr.toNat 64
    (by rw [toByteArray_size]) hin (by
      rw [show 64 + 32 = 96 from rfl]
      exact hptr)]
  exact hread

theorem wordReturnWrite_readBack {mem : ByteArray} {len freePtr : UInt256}
    (hin : freePtr.toNat ≤ mem.size) :
    (len.toByteArray.write 0 mem freePtr.toNat 32).readWithPadding freePtr.toNat 32 =
      UInt256.toByteArray len := by
  rw [write32_read_back (UInt256.toByteArray len) mem freePtr.toNat
    (by rw [toByteArray_size]) hin]
  rw [toByteArray_extract_all]

theorem wordReturnWrite_preserves_read64_zero {mem : ByteArray} {len freePtr : UInt256}
    (hptr : 96 ≤ freePtr.toNat) (hin : freePtr.toNat ≤ mem.size)
    (hread : mem.readWithPadding 64 32 = UInt256.toByteArray freePtr) :
    (len.toByteArray.write 0 mem (freePtr + ⟨0⟩).toNat 32).readWithPadding 64 32 =
      UInt256.toByteArray freePtr := by
  simpa [setAddZero_toNat] using
    wordReturnWrite_preserves_read64
      (mem := mem) (len := len) (freePtr := freePtr) hptr hin hread

theorem wordReturnWrite_retBytes {mem : ByteArray} {len freePtr : UInt256}
    (hin : freePtr.toNat ≤ mem.size)
    (hretLen : (UInt256.sub (freePtr + ⟨32⟩) freePtr).toNat = 32) :
    (len.toByteArray.write 0 mem (freePtr + ⟨0⟩).toNat 32).readWithPadding
        freePtr.toNat (UInt256.sub (freePtr + ⟨32⟩) freePtr).toNat =
      UInt256.toByteArray len := by
  rw [hretLen]
  simpa [setAddZero_toNat] using
    wordReturnWrite_readBack (mem := mem) (len := len) (freePtr := freePtr) hin

theorem mload64_of_freePtr_read64 {mem : ByteArray} {freePtr : UInt256}
    (hmem : 64 < mem.size)
    (hread : mem.readWithPadding 64 32 = UInt256.toByteArray freePtr) :
    (if (⟨64⟩ : UInt256).toNat ≥ mem.size then ⟨0⟩
      else UInt256.ofNat
        (fromByteArrayBigEndian (mem.readWithPadding (⟨64⟩ : UInt256).toNat 32))) =
      freePtr := by
  exact mloadWordValue_of_readWithPadding
    (off := (⟨64⟩ : UInt256)) (v := freePtr)
    (by simpa using hmem)
    (by simpa [show (⟨64⟩ : UInt256).toNat = 64 from by decide] using hread)

theorem machineState_M_32_lt_u256_size {s f : ℕ}
    (hs : s < UInt256.size) (hf : f < UInt256.size) :
    MachineState.M s f 32 < UInt256.size := by
  simp only [MachineState.M]
  apply max_lt hs
  apply Nat.div_lt_of_lt_mul
  have hsize : 64 ≤ UInt256.size := by
    norm_num [UInt256.size]
  nlinarith

theorem machineState_M_mul32_lt_of_bounds {s f l : ℕ}
    (hs : s * 32 < UInt256.size)
    (hfl : f + l + 31 < UInt256.size) :
    MachineState.M s f l * 32 < UInt256.size := by
  by_cases hl : l = 0
  · simp [MachineState.M, hl, hs]
  · simp only [MachineState.M]
    let c := (f + l + 31) / 32
    have hceil : ((f + l + 31) / 32) * 32 ≤ f + l + 31 :=
      Nat.div_mul_le_self (f + l + 31) 32
    have hc : c * 32 < UInt256.size := by
      exact lt_of_le_of_lt hceil hfl
    by_cases hsc : s ≤ c
    · rw [max_eq_right hsc]
      exact hc
    · have hcs : c ≤ s := Nat.le_of_not_ge hsc
      rw [max_eq_left hcs]
      exact hs

theorem machineState_M_word_mul32_lt_of_bounds {aw off len : UInt256}
    (haw : aw.toNat * 32 < UInt256.size)
    (hoff : off.toNat + len.toNat + 31 < UInt256.size) :
    (UInt256.ofNat (MachineState.M aw.toNat off.toNat len.toNat)).toNat * 32 <
      UInt256.size := by
  have hM := machineState_M_mul32_lt_of_bounds
    (s := aw.toNat) (f := off.toNat) (l := len.toNat) haw hoff
  have hMSize : MachineState.M aw.toNat off.toNat len.toNat < UInt256.size := by
    have hle : MachineState.M aw.toNat off.toNat len.toNat ≤
        MachineState.M aw.toNat off.toNat len.toNat * 32 := by
      simpa using Nat.mul_le_mul_left
        (MachineState.M aw.toNat off.toNat len.toNat) (by decide : 1 ≤ 32)
    exact lt_of_le_of_lt hle hM
  rw [ulit_toNat' _ hMSize]
  exact hM

theorem machineState_M_ge_left {s f l : Nat} : s ≤ MachineState.M s f l := by
  by_cases hl : l = 0
  · simp [MachineState.M, hl]
  · simp [MachineState.M]

theorem machineState_M_word_ge_aw {aw off len : UInt256}
    (hMSize : MachineState.M aw.toNat off.toNat len.toNat < UInt256.size) :
    aw.toNat ≤ (UInt256.ofNat (MachineState.M aw.toNat off.toNat len.toNat)).toNat := by
  rw [ulit_toNat' _ hMSize]
  exact machineState_M_ge_left

theorem activeWordsMload64_eq_self {aw : UInt256} (hge : 3 ≤ aw.toNat) :
    UInt256.ofNat (MachineState.M aw.toNat (⟨64⟩ : UInt256).toNat 32) = aw := by
  apply u256_inj
  have hM : MachineState.M aw.toNat (⟨64⟩ : UInt256).toNat 32 = aw.toNat := by
    simp only [MachineState.M]
    have hceil : ((⟨64⟩ : UInt256).toNat + 32 + 31) / 32 = 3 := by
      decide
    rw [hceil]
    exact max_eq_left hge
  rw [hM]
  exact congrArg UInt256.toNat (u256_ofNat_toNat aw)

theorem activeWordsMload128_eq_self {aw : UInt256} (hge : 5 ≤ aw.toNat) :
    UInt256.ofNat (MachineState.M aw.toNat (⟨128⟩ : UInt256).toNat 32) = aw := by
  apply u256_inj
  have hM : MachineState.M aw.toNat (⟨128⟩ : UInt256).toNat 32 = aw.toNat := by
    simp only [MachineState.M]
    change max aw.toNat 5 = aw.toNat
    exact max_eq_left hge
  rw [hM]
  exact congrArg UInt256.toNat (u256_ofNat_toNat aw)

theorem activeWordsMstore0_eq_self {aw : UInt256} (hge : 1 ≤ aw.toNat) :
    UInt256.ofNat (MachineState.M aw.toNat 0 32) = aw := by
  apply u256_inj
  have hM : MachineState.M aw.toNat 0 32 = aw.toNat := by
    simp only [MachineState.M]
    change max aw.toNat 1 = aw.toNat
    exact max_eq_left hge
  rw [hM]
  exact congrArg UInt256.toNat (u256_ofNat_toNat aw)

theorem byteArray_write_zero_length (src base : ByteArray) (sa da : Nat) :
    src.write sa base da 0 = base := by
  simp [ByteArray.write]

theorem byteArray_eq_of_toList_eq {a b : ByteArray} (h : a.toList = b.toList) : a = b := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [← byteArray_toList_eq a, ← byteArray_toList_eq b]
  exact h

theorem activeWordsMstore4_eq_self {aw : UInt256} (hge : 2 ≤ aw.toNat) :
    UInt256.ofNat (MachineState.M aw.toNat 4 32) = aw := by
  apply u256_inj
  have hM : MachineState.M aw.toNat 4 32 = aw.toNat := by
    simp only [MachineState.M]
    change max aw.toNat 2 = aw.toNat
    exact max_eq_left hge
  rw [hM]
  exact congrArg UInt256.toNat (u256_ofNat_toNat aw)

theorem activeWordsRevert0_36_eq_self {aw : UInt256} (hge : 2 ≤ aw.toNat) :
    UInt256.ofNat (MachineState.M aw.toNat 0 36) = aw := by
  apply u256_inj
  have hM : MachineState.M aw.toNat 0 36 = aw.toNat := by
    simp only [MachineState.M]
    change max aw.toNat 2 = aw.toNat
    exact max_eq_left hge
  rw [hM]
  exact congrArg UInt256.toNat (u256_ofNat_toNat aw)

theorem byteArray_extract_toList (bytes : ByteArray) (start stop : Nat) :
    (bytes.extract start stop).toList =
      (bytes.toList.drop start).take (stop - start) := by
  rw [byteArray_toList_eq (bytes.extract start stop)]
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
  rw [← byteArray_toList_eq bytes]

theorem byteArray_extract_toList_length_of_le {bytes : ByteArray} {start stop : Nat}
    (hle : stop ≤ bytes.size) :
    (bytes.extract start stop).toList.length = stop - start := by
  rw [byteArray_extract_toList]
  rw [List.length_take, List.length_drop]
  have hlen : bytes.toList.length = bytes.size := by
    rw [byteArray_toList_eq bytes, Array.length_toList]
    rw [ByteArray.size_data]
  rw [hlen]
  omega

theorem readWithPadding_tail32_toList (b : ByteArray) {addr : Nat}
    (hsize32 : 32 ≤ b.size) (haddr : addr < b.size) (htail : b.size < addr + 32) :
    (b.readWithPadding addr 32).toList =
      b.toList.drop addr ++ List.replicate (32 - (b.toList.drop addr).length) 0 := by
  unfold ByteArray.readWithPadding ByteArray.readWithoutPadding
  rw [if_neg (by omega : ¬ addr ≥ b.size)]
  rw [show min 32 b.size = 32 by omega]
  change
    (b.extract addr (addr + 32) ++
        ByteArray.zeroes (32 - (b.extract addr (addr + 32)).size)).toList =
      b.toList.drop addr ++ List.replicate (32 - (b.toList.drop addr).length) 0
  rw [byteArray_toList_eq (_ ++ _), ByteArray.data_append, Array.toList_append]
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
  rw [← byteArray_toList_eq b]
  have hdropLen : (b.toList.drop addr).length = b.size - addr := by
    rw [List.length_drop]
    rw [byteArray_toList_eq b, Array.length_toList, ByteArray.size_data]
  have htake : (b.toList.drop addr).take (addr + 32 - addr) = b.toList.drop addr := by
    rw [show addr + 32 - addr = 32 by omega]
    exact List.take_of_length_le (by rw [hdropLen]; omega)
  rw [htake]
  have hreadSize : (b.extract addr (addr + 32)).size = b.size - addr := by
    rw [ByteArray.size_extract]
    omega
  rw [hreadSize, byteArray_zeroes_toList]
  have pad_toNat : b.size - addr = (List.drop addr b.toList).length := by omega
  rw [pad_toNat]

@[simp] theorem wordBytesBEArray_size (w : UInt256) :
    ({ data := (EVM.Word.toBytesBE w).toArray } : ByteArray).size = 32 := by
  simpa using word_toBytesBE_toByteArray_size w

theorem uInt256OfByteArray_toByteArray (w : UInt256) :
    uInt256OfByteArray (UInt256.toByteArray w) = w := by
  rw [uInt256OfByteArray_eq]
  rw [fromByteArrayBigEndian_toByteArray, u256_ofNat_toNat]

theorem write_from_gap_eq' (src base : ByteArray) (srcAddr destAddr len : Nat)
    (hlen : len ≠ 0) (hsrc : srcAddr + len ≤ src.size)
    (hge : base.size ≤ destAddr) (hgap : destAddr - base.size < USize.size) :
    src.write srcAddr base destAddr len =
      base ++ ByteArray.zeroes (destAddr - base.size) ++
        src.extract srcAddr (srcAddr + len) := by
  apply ByteArray.ext
  unfold ByteArray.write
  rw [if_neg hlen, if_neg (show ¬ srcAddr ≥ src.size from by omega)]
  have hcopy : min len (src.size - srcAddr) = len := by omega
  have htail : min base.size (destAddr + len) - (destAddr + len) = 0 := by omega
  simp only [hcopy, htail, ByteArray.data_copySlice, ByteArray.data_append,
    ByteArray.data_extract, show (destAddr - base.size) =
      destAddr - base.size from rfl]
  have hpz : (ByteArray.zeroes (destAddr - base.size)).data.size =
      destAddr - base.size := by
    rw [show (ByteArray.zeroes (destAddr - base.size)).data.size =
          (ByteArray.zeroes (destAddr - base.size)).size from rfl,
      ByteArray_zeroes_size]
  have hDsz : (base.data ++
        (ByteArray.zeroes (destAddr - base.size)).data).size =
      destAddr := by
    rw [Array.size_append, hpz, show base.data.size = base.size from rfl]
    omega
  rw [show (ByteArray.zeroes 0).data = (#[] : Array UInt8) from by
    rw [zeroes_zero (n := (0)) (by rfl)]
    rfl]
  simp only [Array.append_empty, Nat.add_zero]
  rw [show min len (src.data.size - srcAddr) = len by
    have : src.data.size = src.size := rfl
    omega]
  rw [Array.extract_eq_self_of_le (by rw [hDsz])]
  rw [show (base.data ++
        (ByteArray.zeroes (destAddr - base.size)).data).extract
          (destAddr + len) = (#[] : Array UInt8) from by
    apply Array.extract_eq_empty_of_le
    rw [hDsz]
    omega]
  simp [Array.append_assoc]

theorem callWriteLen32_toNat_min (out : ByteArray) (hout : out.size < UInt256.size) :
    (min (⟨32⟩ : UInt256) (UInt256.ofNat out.size)).toNat = min 32 out.size  := by
  by_cases hle : 32 ≤ out.size
  · rw [Nat.min_eq_left hle]
    exact umin_ofNat_right_toNat_of_ge (c := 32) (n := out.size) (by decide) hle hout
  · rw [Nat.min_eq_right (by omega : out.size ≤ 32)]
    exact umin_ofNat_right_toNat_of_lt (c := 32) (n := out.size) (by decide) (by omega) hout

theorem fromByteArrayBigEndian_readWithPadding0_32_lt (o : ByteArray) :
    fromByteArrayBigEndian (o.readWithPadding 0 32) < UInt256.size := by
  unfold fromByteArrayBigEndian fromBytesBigEndian
  have h := EVM.fromBytes'_le (bs := (o.readWithPadding 0 32).toList.reverse)
  rw [List.length_reverse] at h
  have hlen : (o.readWithPadding 0 32).toList.length = 32 := by
    rw [byteArray_toList_eq, Array.length_toList]
    change (o.readWithPadding 0 32).size = 32
    unfold ByteArray.readWithPadding
    rw [ByteArray.size_append, ByteArray_zeroes_size]
    have hreadLe : (o.readWithoutPadding 0 32).size ≤ 32 := by
      unfold ByteArray.readWithoutPadding
      by_cases h : 0 ≥ o.size
      · rw [if_pos h]
        simp
      · rw [if_neg h]
        rw [ByteArray.size_extract]
        omega
    omega
  rw [hlen] at h
  simpa [UInt256.size] using h

theorem empty_readWithPadding32_eq_zeroWord :
    ByteArray.empty.readWithPadding 0 32 = UInt256.toByteArray (⟨0⟩ : UInt256) := by
  decide +kernel

theorem byteArray_readWithPadding0_short_eq_extract_zero_tail (o : ByteArray)
    (hzero : o.size ≠ 0) (hshort : o.size < 32) :
    o.readWithPadding 0 32 =
      o.extract 0 o.size ++ (UInt256.toByteArray (⟨0⟩ : UInt256)).extract o.size 32 := by
  symm
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [show (o.readWithPadding 0 32).data.toList = (o.readWithPadding 0 32).toList by
    rw [← byteArray_toList_eq]]
  rw [readWithPadding_zero_toList_of_size_lt32 o hzero hshort]
  rw [ByteArray.toList_data_append]
  rw [show (o.extract 0 o.size).data.toList = o.data.toList by
    rw [← byteArray_toList_eq, byteArray_extract_self, byteArray_toList_eq]]
  rw [byteArray_toList_eq]
  rw [zero_toByteArray_eq_zeroes32]
  rw [ByteArray.data_extract, Array.toList_extract, byteArray_zeroes_toList]
  rw [List.extract_eq_take_drop, List.drop_replicate, List.take_replicate]
  congr 1
  rw [min_self]

theorem wordWrite_read_boundary4
    (mem : ByteArray) (leftWord rightWord : UInt256) (writeOff : Nat)
    (hlo : 4 ≤ writeOff) (hmem : mem.size = writeOff)
    (hleft :
      mem.readWithPadding (writeOff - 4) 4 =
        (UInt256.toByteArray leftWord).extract 28 32) :
    ((UInt256.toByteArray rightWord).write 0 mem writeOff 32).readWithPadding
        (writeOff - 4) 32 =
      (UInt256.toByteArray leftWord).extract 28 32 ++
        (UInt256.toByteArray rightWord).extract 0 28 := by
  let out := (UInt256.toByteArray rightWord).write 0 mem writeOff 32
  have hsize : out.size = writeOff + 32 := by
    dsimp [out]
    exact toByteArray_write32_size_of_ge mem rightWord writeOff writeOff
      (writeOff + 32) hmem (by omega)
      (by rw [Nat.sub_self]; exact lt_usize 0 (by norm_num)) rfl
  have hleftExtract :
      out.extract (writeOff - 4) writeOff =
        (UInt256.toByteArray leftWord).extract 28 32 := by
    rw [show out.extract (writeOff - 4) writeOff =
        out.extract (writeOff - 4) ((writeOff - 4) + 4) by
      rw [show (writeOff - 4) + 4 = writeOff by omega]]
    rw [← readWithPadding_eq_extract' out (writeOff - 4) 4 (by norm_num) (by norm_num)
      (by rw [hsize]; omega)]
    dsimp [out]
    rw [write32_read_below_len _ _ writeOff (writeOff - 4) 4 (by rw [toByteArray_size])
      (by rw [hmem]) (by omega) (by rw [hmem]; omega) (by norm_num) (by norm_num)]
    exact hleft
  have hrightExtract :
      out.extract writeOff (writeOff + 28) =
        (UInt256.toByteArray rightWord).extract 0 28 := by
    rw [← readWithPadding_eq_extract' out writeOff 28 (by norm_num) (by norm_num)
      (by rw [hsize]; omega)]
    dsimp [out]
    exact toByteArray_write_read_window_of_gap rightWord mem writeOff 0 28
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [hmem, Nat.sub_self]; exact lt_usize 0 (by norm_num))
  rw [readWithPadding_eq_extract' out (writeOff - 4) 32 (by norm_num) (by norm_num)
    (by rw [hsize]; omega)]
  rw [show (writeOff - 4) + 32 = writeOff + 28 by omega]
  rw [show out.extract (writeOff - 4) (writeOff + 28) =
      out.extract (writeOff - 4) writeOff ++ out.extract writeOff (writeOff + 28) by
    rw [ByteArray.extract_append_extract]
    congr <;> omega]
  rw [hleftExtract, hrightExtract]

theorem fromBytesBigEndian_append (a b : List UInt8) :
    fromBytesBigEndian (a ++ b) =
      fromBytesBigEndian a * 2 ^ (8 * b.length) + fromBytesBigEndian b := by
  unfold fromBytesBigEndian Function.comp
  rw [List.reverse_append, fromBytes'_append, List.length_reverse]
  ring

theorem fromByteArrayBigEndian_append (a b : ByteArray) :
    fromByteArrayBigEndian (a ++ b) =
      fromByteArrayBigEndian a * 2 ^ (8 * b.size) + fromByteArrayBigEndian b := by
  simp [fromByteArrayBigEndian, byteArray_toList_eq, fromBytesBigEndian_append]

theorem toByteArray_extract4_32_toList (w : UInt256) :
    ((UInt256.toByteArray w).extract 4 32).toList =
      (UInt256.toByteArray w).toList.drop 4 := by
  rw [byteArray_toList_eq, byteArray_toList_eq]
  rw [ByteArray.data_extract, Array.toList_extract]
  rw [List.extract_eq_take_drop]
  have hlen : (UInt256.toByteArray w).data.toList.length = 32 := by
    rw [← byteArray_toList_eq]
    have hs := toByteArray_size w
    simpa [byteArray_toList_eq] using congrArg (fun n => n) hs
  rw [List.take_of_length_le]
  rw [List.length_drop, hlen]

theorem fromBytesBigEndian_bound (xs : List UInt8) :
    fromBytesBigEndian xs < 2 ^ (8 * xs.length) := by
  unfold fromBytesBigEndian Function.comp
  simpa [List.length_reverse] using (fromBytes'_le (bs := xs.reverse))

theorem fromByteArrayBigEndian_toByteArray_extract4_32 (w : UInt256) :
    fromByteArrayBigEndian ((UInt256.toByteArray w).extract 4 32) =
      w.toNat % 2 ^ 224 := by
  let xs := (UInt256.toByteArray w).toList
  have hxsLen : xs.length = 32 := by
    dsimp [xs]
    simpa [byteArray_toList_eq] using toByteArray_size w
  have htailLen : (xs.drop 4).length = 28 := by
    rw [List.length_drop, hxsLen]
  have htailBound : fromBytesBigEndian (xs.drop 4) < 2 ^ 224 := by
    have hb := fromBytesBigEndian_bound (xs.drop 4)
    rw [htailLen] at hb
    simpa using hb
  have hfull : fromBytesBigEndian xs = w.toNat := by
    dsimp [xs]
    simpa [fromByteArrayBigEndian] using fromByteArrayBigEndian_toByteArray w
  have hsplit :
      fromBytesBigEndian xs =
        fromBytesBigEndian (xs.take 4) * 2 ^ 224 + fromBytesBigEndian (xs.drop 4) := by
    calc
      fromBytesBigEndian xs = fromBytesBigEndian (xs.take 4 ++ xs.drop 4) := by
        exact congrArg fromBytesBigEndian (List.take_append_drop 4 xs).symm
      _ = fromBytesBigEndian (xs.take 4) * 2 ^ 224 + fromBytesBigEndian (xs.drop 4) := by
        rw [fromBytesBigEndian_append, htailLen]
  have hfull' :
      w.toNat =
        fromBytesBigEndian (xs.take 4) * 2 ^ 224 + fromBytesBigEndian (xs.drop 4) := by
    rw [← hfull, hsplit]
  unfold fromByteArrayBigEndian
  rw [toByteArray_extract4_32_toList]
  dsimp [xs] at htailLen htailBound hfull' ⊢
  rw [hfull']
  change fromBytesBigEndian (List.drop 4 (UInt256.toByteArray w).toList) =
    (fromBytesBigEndian (List.take 4 (UInt256.toByteArray w).toList) * 2 ^ 224 +
      fromBytesBigEndian (List.drop 4 (UInt256.toByteArray w).toList)) % 2 ^ 224
  rw [show fromBytesBigEndian (List.take 4 (UInt256.toByteArray w).toList) * 2 ^ 224 +
        fromBytesBigEndian (List.drop 4 (UInt256.toByteArray w).toList) =
      fromBytesBigEndian (List.drop 4 (UInt256.toByteArray w).toList) +
        2 ^ 224 * fromBytesBigEndian (List.take 4 (UInt256.toByteArray w).toList) by ring]
  rw [Nat.add_mul_mod_self_left]
  exact (Nat.mod_eq_of_lt htailBound).symm

theorem toByteArray_extract0_4_toList (w : UInt256) :
    ((UInt256.toByteArray w).extract 0 4).toList =
      (UInt256.toByteArray w).toList.take 4 := by
  rw [byteArray_toList_eq, byteArray_toList_eq]
  rw [ByteArray.data_extract, Array.toList_extract]
  rw [List.extract_eq_take_drop, List.drop_zero]

theorem fromByteArrayBigEndian_toByteArray_extract0_4 (w : UInt256) :
    fromByteArrayBigEndian ((UInt256.toByteArray w).extract 0 4) =
      w.toNat / 2 ^ 224 := by
  let xs := (UInt256.toByteArray w).toList
  have hxsLen : xs.length = 32 := by
    dsimp [xs]
    simpa [byteArray_toList_eq] using toByteArray_size w
  have htailLen : (xs.drop 4).length = 28 := by
    rw [List.length_drop, hxsLen]
  have hfull : fromBytesBigEndian xs = w.toNat := by
    dsimp [xs]
    simpa [fromByteArrayBigEndian] using fromByteArrayBigEndian_toByteArray w
  have hdiv : fromBytesBigEndian xs / 2 ^ 224 = fromBytesBigEndian (xs.take 4) := by
    conv_lhs => rw [← List.take_append_drop 4 xs]
    rw [show (224 : ℕ) = 8 * (xs.drop 4).length by rw [htailLen],
      fromBytesBigEndian_append_div]
  unfold fromByteArrayBigEndian
  rw [toByteArray_extract0_4_toList]
  dsimp [xs] at hfull hdiv ⊢
  rw [← hdiv, hfull]

theorem byteArray_zeroes_size_le (n : Nat) :
    (ByteArray.zeroes n).size ≤ n :=
  (ByteArray_zeroes_size n).le

theorem byteArray_copySlice_size_le
    (source destination : ByteArray) (sourceOffset destinationOffset length : Nat) :
    (source.copySlice sourceOffset destination destinationOffset length).size ≤
      max destination.size (destinationOffset + length) := by
  rw [ByteArray.copySlice_eq_append, ByteArray.size_append, ByteArray.size_append,
    ByteArray.size_extract, ByteArray.size_extract, ByteArray.size_extract]
  rw [show source.data.size = source.size from rfl,
    show destination.data.size = destination.size from rfl]
  omega

theorem byteArray_write_size_le
    (source destination : ByteArray) (sourceOffset destinationOffset length : Nat) :
    (source.write sourceOffset destination destinationOffset length).size ≤
      max destination.size (destinationOffset + length) := by
  unfold ByteArray.write
  by_cases hlen : length = 0
  · simp [hlen]
  · simp [hlen]
    by_cases hsrc : sourceOffset ≥ source.size
    · simp [hsrc]
      have hcopy := byteArray_copySlice_size_le
        (ByteArray.zeroes
          (min length (destination.size - destinationOffset)))
        destination 0 (min destinationOffset destination.size)
        (min length (destination.size - destinationOffset))
      have hbound :
          max destination.size
              (min destinationOffset destination.size +
                min length (destination.size - destinationOffset)) ≤
            max destination.size (destinationOffset + length) := by
        omega
      exact le_max_iff.mp (le_trans hcopy hbound)
    · simp [hsrc]
      have hpad :
          (ByteArray.zeroes
              (destinationOffset - destination.size)).size ≤
            destinationOffset - destination.size :=
        byteArray_zeroes_size_le _
      have hdest :
          (destination ++ ByteArray.zeroes
              (destinationOffset - destination.size)).size ≤
            max destination.size (destinationOffset + length) := by
        rw [ByteArray.size_append]
        omega
      have hcopy := byteArray_copySlice_size_le
        (source ++ ByteArray.zeroes
          (min destination.size (destinationOffset + length) -
            (destinationOffset + min length (source.size - sourceOffset))))
        (destination ++ ByteArray.zeroes
          (destinationOffset - destination.size))
        sourceOffset destinationOffset
        (min length (source.size - sourceOffset) +
          (min destination.size (destinationOffset + length) -
            (destinationOffset + min length (source.size - sourceOffset))))
      have hwriteEnd :
          destinationOffset +
              (min length (source.size - sourceOffset) +
                (min destination.size (destinationOffset + length) -
                  (destinationOffset + min length (source.size - sourceOffset)))) ≤
            max destination.size (destinationOffset + length) := by
        omega
      exact le_max_iff.mp (le_trans hcopy (max_le hdest hwriteEnd))

theorem machineState_M_same_of_cover_len (s f l : Nat) (hcover : f + l ≤ s * 32) :
    MachineState.M s f l = s := by
  unfold MachineState.M
  cases l with
  | zero => rfl
  | succ l =>
      change max s ((f + (l + 1) + 31) / 32) = s
      rw [Nat.max_eq_left]
      have hdivlt : (f + (l + 1) + 31) / 32 < s + 1 := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 32)]
        omega
      omega

theorem wordOfInt_natCast_pred_of_pos (w : UInt256) (hpos : 0 < w.toNat) :
    EVM.wordOfInt (Int.ofNat w.toNat - 1) = UInt256.ofNat (w.toNat - 1) := by
  have hleNat : 1 ≤ w.toNat := Nat.succ_le_of_lt hpos
  have hle : (1 : Int) ≤ Int.ofNat w.toNat := by
    simpa using (show (1 : Int) ≤ (w.toNat : Int) by exact_mod_cast hleNat)
  have hnonneg : 0 ≤ Int.ofNat w.toNat - 1 := sub_nonneg.mpr hle
  rw [wordOfInt_nonneg (Int.ofNat w.toNat - 1) hnonneg]
  have hto : (Int.ofNat w.toNat - 1).toNat = w.toNat - 1 := by
    have hcast :
        (((Int.ofNat w.toNat - 1).toNat : Nat) : Int) =
          ((w.toNat - 1 : Nat) : Int) := by
      rw [Int.toNat_sub_of_le hle]
      rw [Nat.cast_sub hleNat]
      simp
    exact Int.ofNat.inj hcast
  rw [hto]
  rfl

theorem wordOfInt_natCast_succ (w : UInt256) :
    EVM.wordOfInt (Int.ofNat w.toNat + 1) = w + ⟨1⟩ := by
  have hnonneg : 0 ≤ Int.ofNat w.toNat + 1 :=
    Int.add_nonneg (Int.natCast_nonneg _) (by decide)
  rw [wordOfInt_nonneg (Int.ofNat w.toNat + 1) hnonneg]
  apply u256_inj
  change ((Int.ofNat w.toNat + 1).toNat % UInt256.size) = (w + ⟨1⟩).toNat
  have hto : (Int.ofNat w.toNat + 1).toNat = w.toNat + 1 := by
    have hcast : (((Int.ofNat w.toNat + 1).toNat : Nat) : Int) = w.toNat + 1 := by
      rw [Int.toNat_of_nonneg hnonneg]
      norm_num
    omega
  rw [hto, uadd_toNat]
  rfl

end Reasoning.Theory
