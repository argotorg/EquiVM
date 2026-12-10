import Reasoning.Reach
import Reasoning.Initcode
import Benchmarks.UniswapV4PoolManager.CreationBytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace poolManagerCreationBlocks

set_option maxRecDepth 10000

private abbrev j := Reasoning.Theory.D_J_contains_append_left Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode

/-- Final stack for bytecode block summary `poolManagerCreation_block_22842`. -/
def poolManagerCreation_block_22842_stack {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftRight x3 (UInt256.ofNat 96)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 22842. -/
theorem poolManagerCreation_block_22842 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains x4 = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 22842) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 x4 (poolManagerCreation_block_22842_stack (x3 := x3) (R := R)) mem aw rdata σ (k + 8) (C + ((24))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.CreationBytecode.decodes_code tail (t := 22842) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 96) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.shr d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.swap1 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.jump d7.head (j tail x4 hvalid) (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManagerCreation_block_22842_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains x4 = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 22842) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 x4 (poolManagerCreation_block_22842_stack (x3 := x3) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManagerCreation_block_22842 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManagerCreation_block_22851_taken`. -/
def poolManagerCreation_block_22851_taken_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.sub (UInt256.mulMod x0 (UInt256.ofNat 79228162514264337593543950336) (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.shiftLeft x0 (UInt256.ofNat 96))) :: (UInt256.lt (UInt256.mulMod x0 (UInt256.ofNat 79228162514264337593543950336) (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.shiftLeft x0 (UInt256.ofNat 96))) :: x0 :: x1 :: (UInt256.shiftLeft x0 (UInt256.ofNat 96)) :: (UInt256.sub (UInt256.sub (UInt256.mulMod x0 (UInt256.ofNat 79228162514264337593543950336) (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.shiftLeft x0 (UInt256.ofNat 96))) (UInt256.lt (UInt256.mulMod x0 (UInt256.ofNat 79228162514264337593543950336) (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.shiftLeft x0 (UInt256.ofNat 96)))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 22851. -/
theorem poolManagerCreation_block_22851_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt x1 (UInt256.sub (UInt256.sub (UInt256.mulMod x0 (UInt256.ofNat 79228162514264337593543950336) (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.shiftLeft x0 (UInt256.ofNat 96))) (UInt256.lt (UInt256.mulMod x0 (UInt256.ofNat 79228162514264337593543950336) (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.shiftLeft x0 (UInt256.ofNat 96)))))) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains (UInt256.ofNat 816) = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 22851) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 816) (poolManagerCreation_block_22851_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 28) (C + ((94))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.CreationBytecode.decodes_code tail (t := 22851) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 96) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shl d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.pushConst (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935) (width := 32) (op := .PUSH32) (by decide) d6.head (by evm_ov)
  have d7 := d6.next (Nat.succ 32) rfl
  have r8 := r7.pushConst (UInt256.ofNat 79228162514264337593543950336) (width := 13) (op := .PUSH13) (by decide) d7.head (by evm_ov)
  have d8 := d7.next (Nat.succ 13) rfl
  have r9 := r8.dup5 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.mulmod d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.swap3 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup3 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.dup1 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup6 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.lt d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.swap5 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.sub d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.swap4 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.dup1 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.dup6 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.sub d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.swap5 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.dup6 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.dup5 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.gt d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.iszero d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.push2 (UInt256.ofNat 816) d26.head (by evm_ov)
  have d27 := d26.next 3 rfl
  have r28 := r27.jumpiT d27.head hcond (j tail (UInt256.ofNat 816) hvalid) (by evm_ov)
  exact RD.normalizeCounters r28 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManagerCreation_block_22851_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt x1 (UInt256.sub (UInt256.sub (UInt256.mulMod x0 (UInt256.ofNat 79228162514264337593543950336) (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.shiftLeft x0 (UInt256.ofNat 96))) (UInt256.lt (UInt256.mulMod x0 (UInt256.ofNat 79228162514264337593543950336) (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.shiftLeft x0 (UInt256.ofNat 96)))))) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains (UInt256.ofNat 816) = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 22851) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 816) (poolManagerCreation_block_22851_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManagerCreation_block_22851_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManagerCreation_block_22851_fallthrough`. -/
def poolManagerCreation_block_22851_fallthrough_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.sub (UInt256.mulMod x0 (UInt256.ofNat 79228162514264337593543950336) (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.shiftLeft x0 (UInt256.ofNat 96))) :: (UInt256.lt (UInt256.mulMod x0 (UInt256.ofNat 79228162514264337593543950336) (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.shiftLeft x0 (UInt256.ofNat 96))) :: x0 :: x1 :: (UInt256.shiftLeft x0 (UInt256.ofNat 96)) :: (UInt256.sub (UInt256.sub (UInt256.mulMod x0 (UInt256.ofNat 79228162514264337593543950336) (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.shiftLeft x0 (UInt256.ofNat 96))) (UInt256.lt (UInt256.mulMod x0 (UInt256.ofNat 79228162514264337593543950336) (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.shiftLeft x0 (UInt256.ofNat 96)))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 22851. -/
theorem poolManagerCreation_block_22851_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt x1 (UInt256.sub (UInt256.sub (UInt256.mulMod x0 (UInt256.ofNat 79228162514264337593543950336) (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.shiftLeft x0 (UInt256.ofNat 96))) (UInt256.lt (UInt256.mulMod x0 (UInt256.ofNat 79228162514264337593543950336) (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.shiftLeft x0 (UInt256.ofNat 96)))))) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 22851) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 22927) (poolManagerCreation_block_22851_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 28) (C + ((94))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.CreationBytecode.decodes_code tail (t := 22851) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 96) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shl d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.pushConst (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935) (width := 32) (op := .PUSH32) (by decide) d6.head (by evm_ov)
  have d7 := d6.next (Nat.succ 32) rfl
  have r8 := r7.pushConst (UInt256.ofNat 79228162514264337593543950336) (width := 13) (op := .PUSH13) (by decide) d7.head (by evm_ov)
  have d8 := d7.next (Nat.succ 13) rfl
  have r9 := r8.dup5 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.mulmod d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.swap3 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup3 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.dup1 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup6 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.lt d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.swap5 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.sub d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.swap4 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.dup1 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.dup6 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.sub d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.swap5 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.dup6 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.dup5 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.gt d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.iszero d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.push2 (UInt256.ofNat 816) d26.head (by evm_ov)
  have d27 := d26.next 3 rfl
  have r28 := r27.jumpiNT d27.head hcond (by evm_ov)
  exact RD.normalizeCounters r28 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManagerCreation_block_22851_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt x1 (UInt256.sub (UInt256.sub (UInt256.mulMod x0 (UInt256.ofNat 79228162514264337593543950336) (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.shiftLeft x0 (UInt256.ofNat 96))) (UInt256.lt (UInt256.mulMod x0 (UInt256.ofNat 79228162514264337593543950336) (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.shiftLeft x0 (UInt256.ofNat 96)))))) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 22851) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 22927) (poolManagerCreation_block_22851_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManagerCreation_block_22851_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManagerCreation_block_22927_taken`. -/
def poolManagerCreation_block_22927_taken_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 22927. -/
theorem poolManagerCreation_block_22927_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq x0 x1) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains (UInt256.ofNat 22844) = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 22927) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 22844) (poolManagerCreation_block_22927_taken_stack (R := R)) mem aw rdata σ (k + 3) (C + ((16))) := by
  let r0 := h
  have d0 := (Benchmarks.UniswapV4PoolManager.CreationBytecode.decodes_code tail (t := 22851) rfl).drop 28 22927 rfl
  have r1 := r0.eq d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 22844) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiT d2.head hcond (j tail (UInt256.ofNat 22844) hvalid) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManagerCreation_block_22927_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq x0 x1) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains (UInt256.ofNat 22844) = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 22927) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 22844) (poolManagerCreation_block_22927_taken_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManagerCreation_block_22927_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManagerCreation_block_22927_fallthrough`. -/
def poolManagerCreation_block_22927_fallthrough_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 22927. -/
theorem poolManagerCreation_block_22927_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq x0 x1) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 22927) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 22932) (poolManagerCreation_block_22927_fallthrough_stack (R := R)) mem aw rdata σ (k + 3) (C + ((16))) := by
  let r0 := h
  have d0 := (Benchmarks.UniswapV4PoolManager.CreationBytecode.decodes_code tail (t := 22851) rfl).drop 28 22927 rfl
  have r1 := r0.eq d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 22844) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiNT d2.head hcond (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManagerCreation_block_22927_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq x0 x1) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 22927) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 22932) (poolManagerCreation_block_22927_fallthrough_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManagerCreation_block_22927_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManagerCreation_block_22932`. -/
def poolManagerCreation_block_22932_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.mulMod x0 (UInt256.ofNat 79228162514264337593543950336) x1) :: x2 :: x3 :: ((UInt256.div (UInt256.sub (⟨0⟩ : UInt256) (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) + (UInt256.ofNat 1)) :: (UInt256.mulMod x0 (UInt256.ofNat 79228162514264337593543950336) x1) :: (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1) :: x2 :: (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2))))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2))))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2))))))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2))))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2))))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))))))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 22932. -/
theorem poolManagerCreation_block_22932 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 22932) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 23018) (poolManagerCreation_block_22932_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) mem aw rdata σ (k + 64) (C + ((225))) := by
  let r0 := h
  have d0 := (Benchmarks.UniswapV4PoolManager.CreationBytecode.decodes_code tail (t := 22851) rfl).drop 31 22932 rfl
  have r1 := r0.pushConst (UInt256.ofNat 79228162514264337593543950336) (width := 13) (op := .PUSH13) (by decide) d0.head (by evm_ov)
  have d1 := d0.next (Nat.succ 13) rfl
  have r2 := r1.dup3 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.mulmod d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push0 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.sub d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.and d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup1 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.swap3 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.div d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 2) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.dup2 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push1 (UInt256.ofNat 3) d14.head (by evm_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.mul d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.xor d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.dup1 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.dup3 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.mul d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push1 (UInt256.ofNat 2) d20.head (by evm_ov)
  have d21 := d20.next 2 rfl
  have r22 := r21.sub d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.mul d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.dup1 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.dup3 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.mul d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.push1 (UInt256.ofNat 2) d26.head (by evm_ov)
  have d27 := d26.next 2 rfl
  have r28 := r27.sub d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.mul d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.dup1 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.dup3 d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.mul d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.push1 (UInt256.ofNat 2) d32.head (by evm_ov)
  have d33 := d32.next 2 rfl
  have r34 := r33.sub d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.mul d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.dup1 d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.dup3 d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.mul d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.push1 (UInt256.ofNat 2) d38.head (by evm_ov)
  have d39 := d38.next 2 rfl
  have r40 := r39.sub d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.mul d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.dup1 d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.dup3 d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.mul d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.push1 (UInt256.ofNat 2) d44.head (by evm_ov)
  have d45 := d44.next 2 rfl
  have r46 := r45.sub d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.mul d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := r47.dup1 d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  have r49 := r48.swap2 d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := r49.mul d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := r50.push1 (UInt256.ofNat 2) d50.head (by evm_ov)
  have d51 := d50.next 2 rfl
  have r52 := r51.sub d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := r52.mul d52.head (by evm_ov)
  have d53 := d52.next 1 rfl
  have r54 := r53.swap4 d53.head (by evm_ov)
  have d54 := d53.next 1 rfl
  have r55 := r54.push1 (UInt256.ofNat 1) d54.head (by evm_ov)
  have d55 := d54.next 2 rfl
  have r56 := r55.dup4 d55.head (by evm_ov)
  have d56 := d55.next 1 rfl
  have r57 := r56.dup1 d56.head (by evm_ov)
  have d57 := d56.next 1 rfl
  have r58 := r57.push0 d57.head (by evm_ov)
  have d58 := d57.next 1 rfl
  have r59 := r58.sub d58.head (by evm_ov)
  have d59 := d58.next 1 rfl
  have r60 := r59.div d59.head (by evm_ov)
  have d60 := d59.next 1 rfl
  have r61 := r60.add d60.head (by evm_ov)
  have d61 := d60.next 1 rfl
  have r62 := r61.swap1 d61.head (by evm_ov)
  have d62 := d61.next 1 rfl
  have r63 := r62.dup5 d62.head (by evm_ov)
  have d63 := d62.next 1 rfl
  have r64 := r63.dup4 d63.head (by evm_ov)
  exact RD.normalizeCounters r64 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManagerCreation_block_22932_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 22932) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 23018) (poolManagerCreation_block_22932_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManagerCreation_block_22932 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManagerCreation_block_23018`. -/
def poolManagerCreation_block_23018_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.mul (UInt256.lor (UInt256.div (UInt256.sub x6 x4) x5) (UInt256.mul (UInt256.sub x2 (UInt256.gt x0 x1)) x3)) x7) :: R)

/-- Automatically generated RD summary for bytecode block at pc 23018. -/
theorem poolManagerCreation_block_23018 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains x8 = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 23018) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 x8 (poolManagerCreation_block_23018_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (R := R)) mem aw rdata σ (k + 11) (C + ((44))) := by
  let r0 := h
  have d0 := (Benchmarks.UniswapV4PoolManager.CreationBytecode.decodes_code tail (t := 22851) rfl).drop 95 23018 rfl
  have r1 := r0.gt d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.sub d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.mul d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap3 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.sub d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.div d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.or d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.mul d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap1 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.jump d10.head (j tail x8 hvalid) (by evm_ov)
  exact RD.normalizeCounters r11 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManagerCreation_block_23018_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains x8 = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 23018) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 x8 (poolManagerCreation_block_23018_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManagerCreation_block_23018 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManagerCreation_block_23029`. -/
def poolManagerCreation_block_23029_stack {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.div x2 x1) :: R)

/-- Automatically generated RD summary for bytecode block at pc 23029. -/
theorem poolManagerCreation_block_23029 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains x4 = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 23029) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 x4 (poolManagerCreation_block_23029_stack (x1 := x1) (x2 := x2) (R := R)) mem aw rdata σ (k + 7) (C + ((24))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.CreationBytecode.decodes_code tail (t := 23029) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.div d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.jump d6.head (j tail x4 hvalid) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManagerCreation_block_23029_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains x4 = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 23029) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 x4 (poolManagerCreation_block_23029_stack (x1 := x1) (x2 := x2) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManagerCreation_block_23029 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManagerCreation_block_23036_taken`. -/
def poolManagerCreation_block_23036_taken_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.sub (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1)) :: (UInt256.lt (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1)) :: x0 :: x1 :: x2 :: (UInt256.mul x0 x1) :: (UInt256.sub (UInt256.sub (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1)) (UInt256.lt (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 23036. -/
theorem poolManagerCreation_block_23036_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt x2 (UInt256.sub (UInt256.sub (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1)) (UInt256.lt (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1))))) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains (UInt256.ofNat 816) = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 23036) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 816) (poolManagerCreation_block_23036_taken_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw rdata σ (k + 28) (C + ((96))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.CreationBytecode.decodes_code tail (t := 23036) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup4 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.mul d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap2 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.pushConst (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935) (width := 32) (op := .PUSH32) (by decide) d6.head (by evm_ov)
  have d7 := d6.next (Nat.succ 32) rfl
  have r8 := r7.dup2 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup6 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.mulmod d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.swap4 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup4 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.dup1 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup7 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.lt d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.swap6 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.sub d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.swap5 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.dup1 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.dup7 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.sub d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.swap6 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.dup7 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.dup6 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.gt d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.iszero d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.push2 (UInt256.ofNat 816) d26.head (by evm_ov)
  have d27 := d26.next 3 rfl
  have r28 := r27.jumpiT d27.head hcond (j tail (UInt256.ofNat 816) hvalid) (by evm_ov)
  exact RD.normalizeCounters r28 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManagerCreation_block_23036_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt x2 (UInt256.sub (UInt256.sub (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1)) (UInt256.lt (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1))))) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains (UInt256.ofNat 816) = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 23036) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 816) (poolManagerCreation_block_23036_taken_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManagerCreation_block_23036_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManagerCreation_block_23036_fallthrough`. -/
def poolManagerCreation_block_23036_fallthrough_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.sub (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1)) :: (UInt256.lt (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1)) :: x0 :: x1 :: x2 :: (UInt256.mul x0 x1) :: (UInt256.sub (UInt256.sub (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1)) (UInt256.lt (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 23036. -/
theorem poolManagerCreation_block_23036_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt x2 (UInt256.sub (UInt256.sub (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1)) (UInt256.lt (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1))))) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 23036) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 23098) (poolManagerCreation_block_23036_fallthrough_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw rdata σ (k + 28) (C + ((96))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.CreationBytecode.decodes_code tail (t := 23036) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup4 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.mul d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap2 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.pushConst (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935) (width := 32) (op := .PUSH32) (by decide) d6.head (by evm_ov)
  have d7 := d6.next (Nat.succ 32) rfl
  have r8 := r7.dup2 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup6 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.mulmod d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.swap4 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup4 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.dup1 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup7 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.lt d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.swap6 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.sub d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.swap5 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.dup1 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.dup7 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.sub d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.swap6 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.dup7 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.dup6 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.gt d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.iszero d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.push2 (UInt256.ofNat 816) d26.head (by evm_ov)
  have d27 := d26.next 3 rfl
  have r28 := r27.jumpiNT d27.head hcond (by evm_ov)
  exact RD.normalizeCounters r28 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManagerCreation_block_23036_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt x2 (UInt256.sub (UInt256.sub (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1)) (UInt256.lt (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1))))) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 23036) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 23098) (poolManagerCreation_block_23036_fallthrough_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManagerCreation_block_23036_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManagerCreation_block_23098_taken`. -/
def poolManagerCreation_block_23098_taken_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 23098. -/
theorem poolManagerCreation_block_23098_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq x0 x1) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains (UInt256.ofNat 23002) = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 23098) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 23002) (poolManagerCreation_block_23098_taken_stack (R := R)) mem aw rdata σ (k + 3) (C + ((16))) := by
  let r0 := h
  have d0 := (Benchmarks.UniswapV4PoolManager.CreationBytecode.decodes_code tail (t := 23036) rfl).drop 28 23098 rfl
  have r1 := r0.eq d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 23002) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiT d2.head hcond (j tail (UInt256.ofNat 23002) hvalid) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManagerCreation_block_23098_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq x0 x1) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains (UInt256.ofNat 23002) = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 23098) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 23002) (poolManagerCreation_block_23098_taken_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManagerCreation_block_23098_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManagerCreation_block_23098_fallthrough`. -/
def poolManagerCreation_block_23098_fallthrough_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 23098. -/
theorem poolManagerCreation_block_23098_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq x0 x1) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 23098) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 23103) (poolManagerCreation_block_23098_fallthrough_stack (R := R)) mem aw rdata σ (k + 3) (C + ((16))) := by
  let r0 := h
  have d0 := (Benchmarks.UniswapV4PoolManager.CreationBytecode.decodes_code tail (t := 23036) rfl).drop 28 23098 rfl
  have r1 := r0.eq d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 23002) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiNT d2.head hcond (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManagerCreation_block_23098_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq x0 x1) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 23098) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 23103) (poolManagerCreation_block_23098_fallthrough_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManagerCreation_block_23098_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManagerCreation_block_23103`. -/
def poolManagerCreation_block_23103_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.mulMod x0 x1 x2) :: x3 :: x4 :: ((UInt256.div (UInt256.sub (⟨0⟩ : UInt256) (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) + (UInt256.ofNat 1)) :: (UInt256.mulMod x0 x1 x2) :: (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2) :: x3 :: (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2))))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2))))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2))))))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2))))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2))))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))))))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 23103. -/
theorem poolManagerCreation_block_23103 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 23103) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 23176) (poolManagerCreation_block_23103_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw rdata σ (k + 64) (C + ((225))) := by
  let r0 := h
  have d0 := (Benchmarks.UniswapV4PoolManager.CreationBytecode.decodes_code tail (t := 23036) rfl).drop 31 23103 rfl
  have r1 := r0.swap1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup3 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.mulmod d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push0 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.sub d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.and d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup1 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.swap3 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.div d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 2) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.dup2 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push1 (UInt256.ofNat 3) d14.head (by evm_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.mul d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.xor d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.dup1 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.dup3 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.mul d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push1 (UInt256.ofNat 2) d20.head (by evm_ov)
  have d21 := d20.next 2 rfl
  have r22 := r21.sub d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.mul d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.dup1 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.dup3 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.mul d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.push1 (UInt256.ofNat 2) d26.head (by evm_ov)
  have d27 := d26.next 2 rfl
  have r28 := r27.sub d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.mul d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.dup1 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.dup3 d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.mul d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.push1 (UInt256.ofNat 2) d32.head (by evm_ov)
  have d33 := d32.next 2 rfl
  have r34 := r33.sub d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.mul d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.dup1 d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.dup3 d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.mul d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.push1 (UInt256.ofNat 2) d38.head (by evm_ov)
  have d39 := d38.next 2 rfl
  have r40 := r39.sub d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.mul d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.dup1 d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.dup3 d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.mul d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.push1 (UInt256.ofNat 2) d44.head (by evm_ov)
  have d45 := d44.next 2 rfl
  have r46 := r45.sub d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.mul d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := r47.dup1 d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  have r49 := r48.swap2 d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := r49.mul d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := r50.push1 (UInt256.ofNat 2) d50.head (by evm_ov)
  have d51 := d50.next 2 rfl
  have r52 := r51.sub d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := r52.mul d52.head (by evm_ov)
  have d53 := d52.next 1 rfl
  have r54 := r53.swap4 d53.head (by evm_ov)
  have d54 := d53.next 1 rfl
  have r55 := r54.push1 (UInt256.ofNat 1) d54.head (by evm_ov)
  have d55 := d54.next 2 rfl
  have r56 := r55.dup4 d55.head (by evm_ov)
  have d56 := d55.next 1 rfl
  have r57 := r56.dup1 d56.head (by evm_ov)
  have d57 := d56.next 1 rfl
  have r58 := r57.push0 d57.head (by evm_ov)
  have d58 := d57.next 1 rfl
  have r59 := r58.sub d58.head (by evm_ov)
  have d59 := d58.next 1 rfl
  have r60 := r59.div d59.head (by evm_ov)
  have d60 := d59.next 1 rfl
  have r61 := r60.add d60.head (by evm_ov)
  have d61 := d60.next 1 rfl
  have r62 := r61.swap1 d61.head (by evm_ov)
  have d62 := d61.next 1 rfl
  have r63 := r62.dup5 d62.head (by evm_ov)
  have d63 := d62.next 1 rfl
  have r64 := r63.dup4 d63.head (by evm_ov)
  exact RD.normalizeCounters r64 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManagerCreation_block_23103_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 23103) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 23176) (poolManagerCreation_block_23103_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManagerCreation_block_23103 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManagerCreation_block_23176`. -/
def poolManagerCreation_block_23176_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.mul (UInt256.lor (UInt256.div (UInt256.sub x6 x4) x5) (UInt256.mul (UInt256.sub x2 (UInt256.gt x0 x1)) x3)) x7) :: R)

/-- Automatically generated RD summary for bytecode block at pc 23176. -/
theorem poolManagerCreation_block_23176 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains x8 = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 23176) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 x8 (poolManagerCreation_block_23176_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (R := R)) mem aw rdata σ (k + 11) (C + ((44))) := by
  let r0 := h
  have d0 := (Benchmarks.UniswapV4PoolManager.CreationBytecode.decodes_code tail (t := 23036) rfl).drop 95 23176 rfl
  have r1 := r0.gt d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.sub d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.mul d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap3 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.sub d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.div d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.or d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.mul d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap1 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.jump d10.head (j tail x8 hvalid) (by evm_ov)
  exact RD.normalizeCounters r11 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManagerCreation_block_23176_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains x8 = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 23176) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 x8 (poolManagerCreation_block_23176_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManagerCreation_block_23176 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManagerCreation_block_23187`. -/
def poolManagerCreation_block_23187_stack {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.div x3 x2) :: R)

/-- Automatically generated RD summary for bytecode block at pc 23187. -/
theorem poolManagerCreation_block_23187 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains x5 = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 23187) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 x5 (poolManagerCreation_block_23187_stack (x2 := x2) (x3 := x3) (R := R)) mem aw rdata σ (k + 8) (C + ((26))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.CreationBytecode.decodes_code tail (t := 23187) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.div d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.swap1 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.jump d7.head (j tail x5 hvalid) (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManagerCreation_block_23187_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains x5 = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 23187) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 x5 (poolManagerCreation_block_23187_stack (x2 := x2) (x3 := x3) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManagerCreation_block_23187 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManagerCreation_block_23195`. -/
def poolManagerCreation_block_23195_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.land x2 (UInt256.ofNat 340282366920938463463374607431768211455)) :: (UInt256.xor ((UInt256.sar (UInt256.ofNat 255) (UInt256.sub (UInt256.land x0 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) (UInt256.land x1 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)))) + (UInt256.sub (UInt256.land x0 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) (UInt256.land x1 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)))) (UInt256.sar (UInt256.ofNat 255) (UInt256.sub (UInt256.land x0 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) (UInt256.land x1 (UInt256.ofNat 1461501637330902918203684832716283019655932542975))))) :: (UInt256.ofNat 23092) :: (UInt256.xor ((UInt256.sar (UInt256.ofNat 255) (UInt256.sub (UInt256.land x0 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) (UInt256.land x1 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)))) + (UInt256.sub (UInt256.land x0 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) (UInt256.land x1 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)))) (UInt256.sar (UInt256.ofNat 255) (UInt256.sub (UInt256.land x0 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) (UInt256.land x1 (UInt256.ofNat 1461501637330902918203684832716283019655932542975))))) :: (UInt256.ofNat 79228162514264337593543950336) :: (UInt256.ofNat 1) :: (UInt256.land x2 (UInt256.ofNat 340282366920938463463374607431768211455)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 23195. -/
theorem poolManagerCreation_block_23195 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains (UInt256.ofNat 22544) = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 23195) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 22544) (poolManagerCreation_block_23195_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw rdata σ (k + 27) (C + ((84))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.CreationBytecode.decodes_code tail (t := 23195) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pushConst (UInt256.ofNat 340282366920938463463374607431768211455) (width := 16) (op := .PUSH16) (by decide) d1.head (by evm_ov)
  have d2 := d1.next (Nat.succ 16) rfl
  have r3 := r2.pushConst (UInt256.ofNat 79228162514264337593543950336) (width := 13) (op := .PUSH13) (by decide) d2.head (by evm_ov)
  have d3 := d2.next (Nat.succ 13) rfl
  have r4 := r3.swap2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d4.head (by evm_ov)
  have d5 := d4.next 21 rfl
  have r6 := r5.dup1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 1) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.swap6 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.and d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap2 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.and d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.sub d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.dup1 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (UInt256.ofNat 255) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.sar d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.swap1 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.dup2 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.add d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.xor d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.swap4 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.and d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.swap3 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.push2 (UInt256.ofNat 23092) d22.head (by evm_ov)
  have d23 := d22.next 3 rfl
  have r24 := r23.dup2 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.dup6 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.push2 (UInt256.ofNat 22544) d25.head (by evm_ov)
  have d26 := d25.next 3 rfl
  have r27 := r26.jump d26.head (j tail (UInt256.ofNat 22544) hvalid) (by evm_ov)
  exact RD.normalizeCounters r27 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManagerCreation_block_23195_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains (UInt256.ofNat 22544) = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 23195) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 22544) (poolManagerCreation_block_23195_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManagerCreation_block_23195 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManagerCreation_block_23277`. -/
def poolManagerCreation_block_23277_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  (((UInt256.land (UInt256.isZero (UInt256.isZero (UInt256.mulMod x4 x1 x2))) x3) + x0) :: R)

/-- Automatically generated RD summary for bytecode block at pc 23277. -/
theorem poolManagerCreation_block_23277 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains x5 = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 23277) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 x5 (poolManagerCreation_block_23277_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw rdata σ (k + 9) (C + ((35))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.CreationBytecode.decodes_code tail (t := 23277) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap4 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.mulmod d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.iszero d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.and d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.add d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap1 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.jump d8.head (j tail x5 hvalid) (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManagerCreation_block_23277_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains x5 = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 23277) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 x5 (poolManagerCreation_block_23277_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManagerCreation_block_23277 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManagerCreation_block_23286`. -/
def poolManagerCreation_block_23286_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.land x2 (UInt256.ofNat 340282366920938463463374607431768211455)) :: (UInt256.xor ((UInt256.sar (UInt256.ofNat 255) (UInt256.sub (UInt256.land x0 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) (UInt256.land x1 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)))) + (UInt256.sub (UInt256.land x0 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) (UInt256.land x1 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)))) (UInt256.sar (UInt256.ofNat 255) (UInt256.sub (UInt256.land x0 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) (UInt256.land x1 (UInt256.ofNat 1461501637330902918203684832716283019655932542975))))) :: (UInt256.ofNat 13903) :: R)

/-- Automatically generated RD summary for bytecode block at pc 23286. -/
theorem poolManagerCreation_block_23286 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains (UInt256.ofNat 22544) = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 23286) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 22544) (poolManagerCreation_block_23286_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw rdata σ (k + 23) (C + ((72))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.CreationBytecode.decodes_code tail (t := 23286) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pushConst (UInt256.ofNat 340282366920938463463374607431768211455) (width := 16) (op := .PUSH16) (by decide) d1.head (by evm_ov)
  have d2 := d1.next (Nat.succ 16) rfl
  have r3 := r2.swap1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d3.head (by evm_ov)
  have d4 := d3.next 21 rfl
  have r5 := r4.dup1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 13903) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.swap6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap5 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.and d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap2 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.and d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.sub d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.dup1 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (UInt256.ofNat 255) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.sar d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.swap1 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.dup2 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.add d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.xor d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.swap2 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.and d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.push2 (UInt256.ofNat 22544) d21.head (by evm_ov)
  have d22 := d21.next 3 rfl
  have r23 := r22.jump d22.head (j tail (UInt256.ofNat 22544) hvalid) (by evm_ov)
  exact RD.normalizeCounters r23 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManagerCreation_block_23286_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains (UInt256.ofNat 22544) = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 23286) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 22544) (poolManagerCreation_block_23286_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManagerCreation_block_23286 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManagerCreation_block_23350_taken`. -/
def poolManagerCreation_block_23350_taken_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  (x1 :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 23350. -/
theorem poolManagerCreation_block_23350_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.land x0 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) (UInt256.land x1 (UInt256.ofNat 1461501637330902918203684832716283019655932542975))) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains (UInt256.ofNat 23342) = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 23350) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 23342) (poolManagerCreation_block_23350_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 11) (C + ((38))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.CreationBytecode.decodes_code tail (t := 23350) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d2.head (by evm_ov)
  have d3 := d2.next 21 rfl
  have r4 := r3.dup2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.and d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d5.head (by evm_ov)
  have d6 := d5.next 21 rfl
  have r7 := r6.dup4 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.and d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.gt d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (UInt256.ofNat 23342) d9.head (by evm_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jumpiT d10.head hcond (j tail (UInt256.ofNat 23342) hvalid) (by evm_ov)
  exact RD.normalizeCounters r11 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManagerCreation_block_23350_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.land x0 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) (UInt256.land x1 (UInt256.ofNat 1461501637330902918203684832716283019655932542975))) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains (UInt256.ofNat 23342) = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 23350) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 23342) (poolManagerCreation_block_23350_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManagerCreation_block_23350_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManagerCreation_block_23350_fallthrough`. -/
def poolManagerCreation_block_23350_fallthrough_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  (x1 :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 23350. -/
theorem poolManagerCreation_block_23350_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.land x0 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) (UInt256.land x1 (UInt256.ofNat 1461501637330902918203684832716283019655932542975))) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 23350) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 23403) (poolManagerCreation_block_23350_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 11) (C + ((38))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.CreationBytecode.decodes_code tail (t := 23350) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d2.head (by evm_ov)
  have d3 := d2.next 21 rfl
  have r4 := r3.dup2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.and d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d5.head (by evm_ov)
  have d6 := d5.next 21 rfl
  have r7 := r6.dup4 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.and d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.gt d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (UInt256.ofNat 23342) d9.head (by evm_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jumpiNT d10.head hcond (by evm_ov)
  exact RD.normalizeCounters r11 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManagerCreation_block_23350_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.land x0 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) (UInt256.land x1 (UInt256.ofNat 1461501637330902918203684832716283019655932542975))) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 23350) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 23403) (poolManagerCreation_block_23350_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManagerCreation_block_23350_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

end poolManagerCreationBlocks
