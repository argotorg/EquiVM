import Reasoning.ExternalCall
import Reasoning.Solc
import Reasoning.VyperDispatch

variable {fork : Ethereum.Fork}

/-!
# Typed external calls in Vyper bytecode

Vyper's `extcall`/`staticcall` to an interface function is a `CALL` (value 0) or `STATICCALL`
whose input is the ABI encoding the spec's `externalABI.encode?` produces.  The decode lemmas
below evaluate `decodeReturnValue?` (modern mode) on a `uint256`/`bool` return word.
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach Reasoning.VyperDispatch

namespace Reasoning.VyperCalls

set_option maxRecDepth 2000000

/-! ## Return decoding (modern mode) -/

/-- The first return word. -/
abbrev retWord (out : ByteArray) : UInt256 := uInt256OfByteArray (out.extract 0 32)

theorem bytesToWord_take32_retWord (out : ByteArray) :
    ABI.bytesToWord ((out.toList.drop 0).take 32) = retWord out := by
  rw [List.drop_zero, bytesToWord_take32_eq_extract0_32]
  exact (uInt256OfByteArray_eq _).symm

theorem decodeReturn_uint256_ok (out : ByteArray) (h32 : 32 ≤ out.size) (hbig : out.size < 2 ^ 255) :
    ABI.decodeReturnValue? abiUInt256 out = some (uint256Value (retWord out)) := by
  have htlen : out.toList.length = out.size := by
    rw [byteArray_toList_eq, Array.length_toList]; rfl
  have htake : (out.toList.take 32).length = 32 := by
    rw [List.length_take, htlen]; omega
  have hword := bytesToWord_take32_retWord out
  rw [List.drop_zero] at hword
  unfold ABI.decodeReturnValue?
  rw [decodeReturnValues_scalarWords_eq (by decide), if_neg (by rw [htlen]; omega),
    decodeScalarWords_uint256_ok htake, hword]

theorem decodeReturn_uint256_short (out : ByteArray) (h : out.size < 32) :
    ABI.decodeReturnValue? abiUInt256 out = none := by
  have htlen : out.toList.length = out.size := by
    rw [byteArray_toList_eq, Array.length_toList]; rfl
  unfold ABI.decodeReturnValue?
  rw [decodeReturnValues_scalarWords_eq (by decide), if_neg (by rw [htlen]; omega),
    decodeScalarWords_uint256_none_short (by rw [htlen]; omega)]

theorem decodeReturn_bool_zero (out : ByteArray) (h32 : 32 ≤ out.size) (hbig : out.size < 2 ^ 255)
    (hw : retWord out = ⟨0⟩) :
    ABI.decodeReturnValue? abiBool out = some (.bool false) := by
  have htlen : out.toList.length = out.size := by
    rw [byteArray_toList_eq, Array.length_toList]; rfl
  have htake : ((out.toList.drop 0).take 32).length = 32 := by
    rw [List.drop_zero, List.length_take, htlen]; omega
  have hword := bytesToWord_take32_retWord out
  unfold ABI.decodeReturnValue?
  rw [decodeReturnValues_scalarWords_eq (by decide), if_neg (by rw [htlen]; omega)]
  simp only [decodeScalarWords?]
  rw [decodeScalarWord_bool_ok_zero (start := 0) htake (by rw [hword]; exact hw)]
  rfl

theorem decodeReturn_bool_one (out : ByteArray) (h32 : 32 ≤ out.size) (hbig : out.size < 2 ^ 255)
    (hw : retWord out = ⟨1⟩) :
    ABI.decodeReturnValue? abiBool out = some (.bool true) := by
  have htlen : out.toList.length = out.size := by
    rw [byteArray_toList_eq, Array.length_toList]; rfl
  have htake : ((out.toList.drop 0).take 32).length = 32 := by
    rw [List.drop_zero, List.length_take, htlen]; omega
  have hword := bytesToWord_take32_retWord out
  unfold ABI.decodeReturnValue?
  rw [decodeReturnValues_scalarWords_eq (by decide), if_neg (by rw [htlen]; omega)]
  simp only [decodeScalarWords?]
  rw [decodeScalarWord_bool_ok_one (start := 0) htake (by rw [hword]; exact hw)]
  rfl

theorem decodeReturn_bool_noncanon (out : ByteArray) (h32 : 32 ≤ out.size) (hbig : out.size < 2 ^ 255)
    (hnz : retWord out ≠ ⟨0⟩) (hno : retWord out ≠ ⟨1⟩) :
    ABI.decodeReturnValue? abiBool out = none := by
  have htlen : out.toList.length = out.size := by
    rw [byteArray_toList_eq, Array.length_toList]; rfl
  have htake : ((out.toList.drop 0).take 32).length = 32 := by
    rw [List.drop_zero, List.length_take, htlen]; omega
  have hword := bytesToWord_take32_retWord out
  unfold ABI.decodeReturnValue?
  rw [decodeReturnValues_scalarWords_eq (by decide), if_neg (by rw [htlen]; omega)]
  simp only [decodeScalarWords?]
  rw [decodeScalarWord_bool_none_noncanon (start := 0) htake (by rw [hword]; exact hnz) (by rw [hword]; exact hno)]
  rfl

theorem decodeReturn_bool_short (out : ByteArray) (h : out.size < 32) :
    ABI.decodeReturnValue? abiBool out = none := by
  have htlen : out.toList.length = out.size := by
    rw [byteArray_toList_eq, Array.length_toList]; rfl
  unfold ABI.decodeReturnValue?
  rw [decodeReturnValues_scalarWords_eq (by decide), if_neg (by rw [htlen]; omega)]
  simp only [decodeScalarWords?]
  rw [decodeScalarWord_bool_none_short (start := 0) (by rw [List.drop_zero, List.length_take, htlen]; omega)]
  rfl

/-! ## The output buffer -/

theorem retWord_toByteArray (out : ByteArray) (h32 : 32 ≤ out.size) :
    (retWord out).toByteArray = out.extract 0 32 :=
  toByteArray_uInt256OfByteArray_of_size32 (by rw [ByteArray.size_extract]; omega)

/-- Writing a 32-byte return into memory (in bounds) is writing its first word. -/
theorem write_out_eq_word (out mem : ByteArray) (off : Nat) (h32 : 32 ≤ out.size) (hin : off + 32 ≤ mem.size) :
    out.write 0 mem off 32 = (retWord out).toByteArray.write 0 mem off 32 := by
  rw [write_eq_gen _ _ _ _ (by decide) h32 hin, write_eq_gen _ _ _ _ (by decide) (by rw [toByteArray_size]) hin,
    retWord_toByteArray out h32]
  have hsz : (out.extract 0 32).size = 32 := by rw [ByteArray.size_extract]; omega
  have h2 : (out.extract 0 32).extract 0 32 = out.extract 0 32 := by
    have := byteArray_extract_self (out.extract 0 32)
    rw [hsz] at this
    exact this
  rw [h2]

/-- A call with no output buffer leaves memory unchanged. -/
theorem write_out_zero (out mem : ByteArray) (off : Nat) :
    out.write 0 mem off (min (⟨0⟩ : UInt256) (UInt256.ofNat out.size)).toNat = mem := by
  have hmin : min (⟨0⟩ : UInt256) (UInt256.ofNat out.size) = ⟨0⟩ := by
    have hle : (⟨0⟩ : UInt256) ≤ UInt256.ofNat out.size := by
      change (0 : Nat) ≤ _
      omega
    simp [min, hle]
  rw [hmin]
  exact byteArray_write_len_zero _ _ _ _

/-- The output-buffer length the opcode writes, for a return of at least a word. -/
theorem min32_toNat (n : Nat) (h1 : 32 ≤ n) (h2 : n < UInt256.size) :
    (min (UInt256.ofNat 32) (UInt256.ofNat n)).toNat = 32 := by
  rw [show UInt256.ofNat 32 = (⟨32⟩ : UInt256) from by decide]
  exact u256_min32_ofNat_toNat_of_ge32 n h1 h2

/-- The typed call's target, as the `externalCall` rule spells it. -/
theorem ofUInt256_ofNat_eq_address (a : AccountAddress) :
    AccountAddress.ofUInt256 (UInt256.ofNat a.val) = EVM.address a.val := by
  rw [accountAddress_roundtrip]
  apply Fin.ext
  change a.val = a.val % AccountAddress.size
  exact (Nat.mod_eq_of_lt a.isLt).symm

/-! ## Vyper's multiplication check: `iszero(or(eq(div(mul(x, y), y), x), iszero(y)))` -/

theorem mulCheck_ok (x y : UInt256) (hfit : x.toNat * y.toNat < UInt256.size) :
    UInt256.isZero (UInt256.lor (UInt256.eq (UInt256.div (UInt256.mul x y) y) x) (UInt256.isZero y)) = ⟨0⟩ := by
  by_cases hy : y = ⟨0⟩
  · subst hy
    rw [show UInt256.isZero (⟨0⟩ : UInt256) = ⟨1⟩ from by decide]
    exact isZero_eq_zero_of_ne (u256_lor_ne_zero_right (by decide))
  · rw [u256_mul_div_right_eq_of_noOverflow x y hy hfit, u256_eq_refl]
    exact isZero_eq_zero_of_ne (by rw [u256_lor_comm]; exact u256_lor_ne_zero_right (by decide))

theorem mulCheck_overflow (x y : UInt256) (hover : UInt256.size ≤ x.toNat * y.toNat) :
    UInt256.isZero (UInt256.lor (UInt256.eq (UInt256.div (UInt256.mul x y) y) x) (UInt256.isZero y)) ≠ ⟨0⟩ := by
  have hy : y ≠ ⟨0⟩ := by
    intro h
    subst h
    have : x.toNat * (⟨0⟩ : UInt256).toNat = 0 := by rfl
    rw [this] at hover
    exact absurd hover (by decide)
  rw [u256_eq_of_ne (u256_mul_div_right_overflow_ne x y hover), isZero_eq_zero_of_ne hy, u256_lor_zero]
  decide

/-- A word read from memory, given the bytes it reads. -/
theorem memLoad_of_read (mem : ByteArray) (off : Nat) (w : UInt256) (hoff : off < UInt256.size)
    (hsz : off < mem.size) (hread : mem.readWithPadding off 32 = w.toByteArray) :
    memLoad (UInt256.ofNat off) mem = w := by
  unfold memLoad
  rw [ulit_toNat' off hoff, if_neg (by omega), hread, fromByteArrayBigEndian_toByteArray, u256_ofNat_toNat]

/-! ## Vyper's `returndatasize` check: `gt(b + 32, b + min(returndatasize, 32))` -/

/-- `min(n, 32)` as Vyper computes it: `xor(mul(lt(32, n), xor(n, 32)), n)`. -/
theorem vyperMin32 (n : Nat) (hn : n < UInt256.size) :
    UInt256.xor (UInt256.mul (UInt256.lt (UInt256.ofNat 32) (UInt256.ofNat n))
      (UInt256.xor (UInt256.ofNat n) (UInt256.ofNat 32))) (UInt256.ofNat n) = UInt256.ofNat (min n 32) := by
  by_cases h : 32 < n
  · rw [ult_one (by rw [ulit_toNat' 32 (by decide), ulit_toNat' n hn]; exact h), u256_one_mul, u256_xor_xor_cancel,
      Nat.min_eq_right (by omega)]
  · rw [ult_zero (by rw [ulit_toNat' 32 (by decide), ulit_toNat' n hn]; omega), u256_mul_zero_left, u256_zero_xor,
      Nat.min_eq_left (by omega)]

theorem rdsCheck_short (b c n : Nat) (hc : c = b + 32) (hb : b + 32 < UInt256.size) (hn : n < 32) :
    UInt256.gt (UInt256.ofNat c) (UInt256.ofNat b +
      UInt256.xor (UInt256.mul (UInt256.lt (UInt256.ofNat 32) (UInt256.ofNat n))
        (UInt256.xor (UInt256.ofNat n) (UInt256.ofNat 32))) (UInt256.ofNat n)) ≠ UInt256.ofNat 0 := by
  subst hc
  rw [vyperMin32 n (by omega), Nat.min_eq_left (by omega),
    ugt_one (by
      rw [uadd_toNat, ulit_toNat' b (by omega), ulit_toNat' n (by omega), Nat.mod_eq_of_lt (by omega),
        ulit_toNat' (b + 32) hb]
      omega)]
  decide

theorem rdsCheck_ok (b c n : Nat) (hc : c = b + 32) (hb : b + 32 < UInt256.size) (hn : 32 ≤ n) (hn' : n < UInt256.size) :
    UInt256.gt (UInt256.ofNat c) (UInt256.ofNat b +
      UInt256.xor (UInt256.mul (UInt256.lt (UInt256.ofNat 32) (UInt256.ofNat n))
        (UInt256.xor (UInt256.ofNat n) (UInt256.ofNat 32))) (UInt256.ofNat n)) = UInt256.ofNat 0 := by
  subst hc
  rw [vyperMin32 n hn', Nat.min_eq_right hn]
  exact ugt_zero (by
    rw [uadd_toNat, ulit_toNat' b (by omega), ulit_toNat' 32 (by decide), Nat.mod_eq_of_lt (by omega),
      ulit_toNat' (b + 32) hb])

end Reasoning.VyperCalls
