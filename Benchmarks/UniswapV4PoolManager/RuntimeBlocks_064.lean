import Reasoning.Reach
import Reasoning.Immutables
import Benchmarks.UniswapV4PoolManager.ImmutableCode
import Benchmarks.UniswapV4PoolManager.Bytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace poolManagerBlocks

open Reasoning.Immutables
set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `poolManager_block_22469_fallthrough`. -/
def poolManager_block_22469_fallthrough_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 22469. -/
theorem poolManager_block_22469_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq x0 x1) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22469) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22474) (poolManager_block_22469_fallthrough_stack (R := R)) mem aw rdata σ (k + 3) (C + ((16))) := by
  let r0 := h
  have d0 := (Benchmarks.UniswapV4PoolManager.Bytecode.decodes_code immWords (t := 22405) rfl).drop 27 22469 rfl
  have r1 := r0.eq d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 22532) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiNT d2.head hcond (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManager_block_22469_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq x0 x1) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22469) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22474) (poolManager_block_22469_fallthrough_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManager_block_22469_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManager_block_22474`. -/
def poolManager_block_22474_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.mul (UInt256.lor (UInt256.shiftRight (UInt256.sub x2 (UInt256.mulMod x0 x3 (UInt256.ofNat 1000000))) (UInt256.ofNat 6)) (UInt256.shiftLeft (UInt256.sub x1 (UInt256.gt (UInt256.mulMod x0 x3 (UInt256.ofNat 1000000)) x2)) (UInt256.ofNat 250))) (UInt256.ofNat 100666863372781004712562448662913058577844446188675931002367476554463484993849)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 22474. -/
theorem poolManager_block_22474 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) 0).contains x4 = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22474) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 x4 (poolManager_block_22474_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) mem aw rdata σ (k + 21) (C + ((75))) := by
  let r0 := h
  have d0 := (Benchmarks.UniswapV4PoolManager.Bytecode.decodes_code immWords (t := 22405) rfl).drop 30 22474 rfl
  have r1 := r0.pushConst (UInt256.ofNat 100666863372781004712562448662913058577844446188675931002367476554463484993849) (width := 32) (op := .PUSH32) (by decide) d0.head (by evm_ov)
  have d1 := d0.next (Nat.succ 32) rfl
  have r2 := r1.swap4 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pushConst (UInt256.ofNat 1000000) (width := 3) (op := .PUSH3) (by decide) d2.head (by evm_ov)
  have d3 := d2.next (Nat.succ 3) rfl
  have r4 := r3.swap2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.mulmod d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup3 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup3 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.gt d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap1 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.sub d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 250) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.shl d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.swap2 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.sub d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push1 (UInt256.ofNat 6) d15.head (by evm_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.shr d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.or d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.mul d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.swap1 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.jump d20.head hvalid (by evm_ov)
  exact RD.normalizeCounters r21 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManager_block_22474_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hvalid : (D_J (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) 0).contains x4 = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22474) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 x4 (poolManager_block_22474_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManager_block_22474 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManager_block_22532`. -/
def poolManager_block_22532_stack {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.div x2 (UInt256.ofNat 1000000)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 22532. -/
theorem poolManager_block_22532 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : (D_J (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) 0).contains x4 = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22532) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 x4 (poolManager_block_22532_stack (x2 := x2) (R := R)) mem aw rdata σ (k + 9) (C + ((29))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.Bytecode.decodes_code immWords (t := 22532) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 1000000) (width := 3) (op := .PUSH3) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 3) rfl
  have r5 := r4.swap2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.pop d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.div d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap1 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.jump d8.head hvalid (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManager_block_22532_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : (D_J (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) 0).contains x4 = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22532) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 x4 (poolManager_block_22532_stack (x2 := x2) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManager_block_22532 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManager_block_22544_taken`. -/
def poolManager_block_22544_taken_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.sub (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1)) :: (UInt256.lt (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1)) :: x1 :: x0 :: (UInt256.sub (UInt256.sub (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1)) (UInt256.lt (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1))) :: (UInt256.mul x0 x1) :: R)

/-- Automatically generated RD summary for bytecode block at pc 22544. -/
theorem poolManager_block_22544_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt (UInt256.ofNat 79228162514264337593543950336) (UInt256.sub (UInt256.sub (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1)) (UInt256.lt (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1))))) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22544) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 816) (poolManager_block_22544_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 28) (C + ((96))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.Bytecode.decodes_code immWords (t := 22544) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.mul d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap2 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.pushConst (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935) (width := 32) (op := .PUSH32) (by decide) d6.head (by evm_ov)
  have d7 := d6.next (Nat.succ 32) rfl
  have r8 := r7.dup3 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.mulmod d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.swap2 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup4 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.dup1 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup5 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.lt d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.swap4 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.sub d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.swap3 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.dup1 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.dup5 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.sub d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.swap4 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.dup5 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.pushConst (UInt256.ofNat 79228162514264337593543950336) (width := 13) (op := .PUSH13) (by decide) d23.head (by evm_ov)
  have d24 := d23.next (Nat.succ 13) rfl
  have r25 := r24.gt d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.iszero d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.push2 (UInt256.ofNat 816) d26.head (by evm_ov)
  have d27 := d26.next 3 rfl
  have r28 := r27.jumpiT d27.head hcond (Benchmarks.UniswapV4PoolManager.Bytecode.jumpdest_code immWords (t := 816) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r28 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManager_block_22544_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt (UInt256.ofNat 79228162514264337593543950336) (UInt256.sub (UInt256.sub (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1)) (UInt256.lt (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1))))) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22544) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 816) (poolManager_block_22544_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManager_block_22544_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManager_block_22544_fallthrough`. -/
def poolManager_block_22544_fallthrough_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.sub (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1)) :: (UInt256.lt (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1)) :: x1 :: x0 :: (UInt256.sub (UInt256.sub (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1)) (UInt256.lt (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1))) :: (UInt256.mul x0 x1) :: R)

/-- Automatically generated RD summary for bytecode block at pc 22544. -/
theorem poolManager_block_22544_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt (UInt256.ofNat 79228162514264337593543950336) (UInt256.sub (UInt256.sub (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1)) (UInt256.lt (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1))))) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22544) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22619) (poolManager_block_22544_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 28) (C + ((96))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.Bytecode.decodes_code immWords (t := 22544) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.mul d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap2 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.pushConst (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935) (width := 32) (op := .PUSH32) (by decide) d6.head (by evm_ov)
  have d7 := d6.next (Nat.succ 32) rfl
  have r8 := r7.dup3 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.mulmod d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.swap2 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup4 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.dup1 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup5 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.lt d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.swap4 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.sub d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.swap3 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.dup1 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.dup5 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.sub d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.swap4 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.dup5 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.pushConst (UInt256.ofNat 79228162514264337593543950336) (width := 13) (op := .PUSH13) (by decide) d23.head (by evm_ov)
  have d24 := d23.next (Nat.succ 13) rfl
  have r25 := r24.gt d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.iszero d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.push2 (UInt256.ofNat 816) d26.head (by evm_ov)
  have d27 := d26.next 3 rfl
  have r28 := r27.jumpiNT d27.head hcond (by evm_ov)
  exact RD.normalizeCounters r28 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManager_block_22544_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt (UInt256.ofNat 79228162514264337593543950336) (UInt256.sub (UInt256.sub (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1)) (UInt256.lt (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1))))) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22544) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22619) (poolManager_block_22544_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManager_block_22544_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManager_block_22619_taken`. -/
def poolManager_block_22619_taken_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 22619. -/
theorem poolManager_block_22619_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq x0 x1) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22619) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22657) (poolManager_block_22619_taken_stack (R := R)) mem aw rdata σ (k + 3) (C + ((16))) := by
  let r0 := h
  have d0 := (Benchmarks.UniswapV4PoolManager.Bytecode.decodes_code immWords (t := 22544) rfl).drop 28 22619 rfl
  have r1 := r0.eq d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 22657) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiT d2.head hcond (Benchmarks.UniswapV4PoolManager.Bytecode.jumpdest_code immWords (t := 22657) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManager_block_22619_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq x0 x1) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22619) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22657) (poolManager_block_22619_taken_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManager_block_22619_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManager_block_22619_fallthrough`. -/
def poolManager_block_22619_fallthrough_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 22619. -/
theorem poolManager_block_22619_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq x0 x1) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22619) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22624) (poolManager_block_22619_fallthrough_stack (R := R)) mem aw rdata σ (k + 3) (C + ((16))) := by
  let r0 := h
  have d0 := (Benchmarks.UniswapV4PoolManager.Bytecode.decodes_code immWords (t := 22544) rfl).drop 28 22619 rfl
  have r1 := r0.eq d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 22657) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiNT d2.head hcond (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManager_block_22619_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq x0 x1) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22619) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22624) (poolManager_block_22619_fallthrough_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManager_block_22619_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManager_block_22624`. -/
def poolManager_block_22624_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.lor (UInt256.shiftRight (UInt256.sub x3 (UInt256.mulMod x1 x0 (UInt256.ofNat 79228162514264337593543950336))) (UInt256.ofNat 96)) (UInt256.shiftLeft (UInt256.sub x2 (UInt256.gt (UInt256.mulMod x1 x0 (UInt256.ofNat 79228162514264337593543950336)) x3)) (UInt256.ofNat 160))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 22624. -/
theorem poolManager_block_22624 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hvalid : (D_J (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) 0).contains x4 = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22624) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 x4 (poolManager_block_22624_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) mem aw rdata σ (k + 18) (C + ((64))) := by
  let r0 := h
  have d0 := (Benchmarks.UniswapV4PoolManager.Bytecode.decodes_code immWords (t := 22544) rfl).drop 31 22624 rfl
  have r1 := r0.pushConst (UInt256.ofNat 79228162514264337593543950336) (width := 13) (op := .PUSH13) (by decide) d0.head (by evm_ov)
  have d1 := d0.next (Nat.succ 13) rfl
  have r2 := r1.swap2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.mulmod d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup3 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup3 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.gt d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap1 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.sub d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (UInt256.ofNat 160) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.shl d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.swap2 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.sub d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (UInt256.ofNat 96) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.shr d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.or d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.swap1 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.jump d17.head hvalid (by evm_ov)
  exact RD.normalizeCounters r18 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManager_block_22624_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hvalid : (D_J (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) 0).contains x4 = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22624) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 x4 (poolManager_block_22624_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManager_block_22624 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManager_block_22657`. -/
def poolManager_block_22657_stack {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftRight x3 (UInt256.ofNat 96)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 22657. -/
theorem poolManager_block_22657 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : (D_J (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) 0).contains x4 = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22657) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 x4 (poolManager_block_22657_stack (x3 := x3) (R := R)) mem aw rdata σ (k + 8) (C + ((24))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.Bytecode.decodes_code immWords (t := 22657) rfl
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
  have r8 := r7.jump d7.head hvalid (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManager_block_22657_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : (D_J (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) 0).contains x4 = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22657) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 x4 (poolManager_block_22657_stack (x3 := x3) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManager_block_22657 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManager_block_22666_taken`. -/
def poolManager_block_22666_taken_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.sub (UInt256.mulMod x0 (UInt256.ofNat 79228162514264337593543950336) (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.shiftLeft x0 (UInt256.ofNat 96))) :: (UInt256.lt (UInt256.mulMod x0 (UInt256.ofNat 79228162514264337593543950336) (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.shiftLeft x0 (UInt256.ofNat 96))) :: x0 :: x1 :: (UInt256.shiftLeft x0 (UInt256.ofNat 96)) :: (UInt256.sub (UInt256.sub (UInt256.mulMod x0 (UInt256.ofNat 79228162514264337593543950336) (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.shiftLeft x0 (UInt256.ofNat 96))) (UInt256.lt (UInt256.mulMod x0 (UInt256.ofNat 79228162514264337593543950336) (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.shiftLeft x0 (UInt256.ofNat 96)))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 22666. -/
theorem poolManager_block_22666_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt x1 (UInt256.sub (UInt256.sub (UInt256.mulMod x0 (UInt256.ofNat 79228162514264337593543950336) (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.shiftLeft x0 (UInt256.ofNat 96))) (UInt256.lt (UInt256.mulMod x0 (UInt256.ofNat 79228162514264337593543950336) (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.shiftLeft x0 (UInt256.ofNat 96)))))) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22666) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 816) (poolManager_block_22666_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 28) (C + ((94))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.Bytecode.decodes_code immWords (t := 22666) rfl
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
  have r28 := r27.jumpiT d27.head hcond (Benchmarks.UniswapV4PoolManager.Bytecode.jumpdest_code immWords (t := 816) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r28 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManager_block_22666_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt x1 (UInt256.sub (UInt256.sub (UInt256.mulMod x0 (UInt256.ofNat 79228162514264337593543950336) (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.shiftLeft x0 (UInt256.ofNat 96))) (UInt256.lt (UInt256.mulMod x0 (UInt256.ofNat 79228162514264337593543950336) (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.shiftLeft x0 (UInt256.ofNat 96)))))) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22666) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 816) (poolManager_block_22666_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManager_block_22666_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManager_block_22666_fallthrough`. -/
def poolManager_block_22666_fallthrough_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.sub (UInt256.mulMod x0 (UInt256.ofNat 79228162514264337593543950336) (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.shiftLeft x0 (UInt256.ofNat 96))) :: (UInt256.lt (UInt256.mulMod x0 (UInt256.ofNat 79228162514264337593543950336) (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.shiftLeft x0 (UInt256.ofNat 96))) :: x0 :: x1 :: (UInt256.shiftLeft x0 (UInt256.ofNat 96)) :: (UInt256.sub (UInt256.sub (UInt256.mulMod x0 (UInt256.ofNat 79228162514264337593543950336) (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.shiftLeft x0 (UInt256.ofNat 96))) (UInt256.lt (UInt256.mulMod x0 (UInt256.ofNat 79228162514264337593543950336) (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.shiftLeft x0 (UInt256.ofNat 96)))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 22666. -/
theorem poolManager_block_22666_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt x1 (UInt256.sub (UInt256.sub (UInt256.mulMod x0 (UInt256.ofNat 79228162514264337593543950336) (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.shiftLeft x0 (UInt256.ofNat 96))) (UInt256.lt (UInt256.mulMod x0 (UInt256.ofNat 79228162514264337593543950336) (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.shiftLeft x0 (UInt256.ofNat 96)))))) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22666) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22742) (poolManager_block_22666_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 28) (C + ((94))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.Bytecode.decodes_code immWords (t := 22666) rfl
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
theorem poolManager_block_22666_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt x1 (UInt256.sub (UInt256.sub (UInt256.mulMod x0 (UInt256.ofNat 79228162514264337593543950336) (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.shiftLeft x0 (UInt256.ofNat 96))) (UInt256.lt (UInt256.mulMod x0 (UInt256.ofNat 79228162514264337593543950336) (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.shiftLeft x0 (UInt256.ofNat 96)))))) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22666) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22742) (poolManager_block_22666_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManager_block_22666_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManager_block_22742_taken`. -/
def poolManager_block_22742_taken_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 22742. -/
theorem poolManager_block_22742_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq x0 x1) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22742) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22844) (poolManager_block_22742_taken_stack (R := R)) mem aw rdata σ (k + 3) (C + ((16))) := by
  let r0 := h
  have d0 := (Benchmarks.UniswapV4PoolManager.Bytecode.decodes_code immWords (t := 22666) rfl).drop 28 22742 rfl
  have r1 := r0.eq d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 22844) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiT d2.head hcond (Benchmarks.UniswapV4PoolManager.Bytecode.jumpdest_code immWords (t := 22844) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManager_block_22742_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq x0 x1) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22742) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22844) (poolManager_block_22742_taken_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManager_block_22742_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManager_block_22742_fallthrough`. -/
def poolManager_block_22742_fallthrough_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 22742. -/
theorem poolManager_block_22742_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq x0 x1) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22742) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22747) (poolManager_block_22742_fallthrough_stack (R := R)) mem aw rdata σ (k + 3) (C + ((16))) := by
  let r0 := h
  have d0 := (Benchmarks.UniswapV4PoolManager.Bytecode.decodes_code immWords (t := 22666) rfl).drop 28 22742 rfl
  have r1 := r0.eq d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 22844) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiNT d2.head hcond (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManager_block_22742_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq x0 x1) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22742) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22747) (poolManager_block_22742_fallthrough_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManager_block_22742_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManager_block_22747`. -/
def poolManager_block_22747_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.mulMod x0 (UInt256.ofNat 79228162514264337593543950336) x1) :: x2 :: x3 :: ((UInt256.div (UInt256.sub (⟨0⟩ : UInt256) (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) + (UInt256.ofNat 1)) :: (UInt256.mulMod x0 (UInt256.ofNat 79228162514264337593543950336) x1) :: (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1) :: x2 :: (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2))))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2))))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2))))))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2))))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2))))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x1 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x1) x1))) (UInt256.ofNat 2)))))))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 22747. -/
theorem poolManager_block_22747 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22747) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22833) (poolManager_block_22747_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) mem aw rdata σ (k + 64) (C + ((225))) := by
  let r0 := h
  have d0 := (Benchmarks.UniswapV4PoolManager.Bytecode.decodes_code immWords (t := 22666) rfl).drop 31 22747 rfl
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
theorem poolManager_block_22747_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22747) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22833) (poolManager_block_22747_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManager_block_22747 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManager_block_22833`. -/
def poolManager_block_22833_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.mul (UInt256.lor (UInt256.div (UInt256.sub x6 x4) x5) (UInt256.mul (UInt256.sub x2 (UInt256.gt x0 x1)) x3)) x7) :: R)

/-- Automatically generated RD summary for bytecode block at pc 22833. -/
theorem poolManager_block_22833 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (hvalid : (D_J (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) 0).contains x8 = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22833) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 x8 (poolManager_block_22833_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (R := R)) mem aw rdata σ (k + 11) (C + ((44))) := by
  let r0 := h
  have d0 := (Benchmarks.UniswapV4PoolManager.Bytecode.decodes_code immWords (t := 22666) rfl).drop 95 22833 rfl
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
  have r11 := r10.jump d10.head hvalid (by evm_ov)
  exact RD.normalizeCounters r11 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManager_block_22833_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (hvalid : (D_J (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) 0).contains x8 = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22833) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 x8 (poolManager_block_22833_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManager_block_22833 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManager_block_22844`. -/
def poolManager_block_22844_stack {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.div x2 x1) :: R)

/-- Automatically generated RD summary for bytecode block at pc 22844. -/
theorem poolManager_block_22844 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : (D_J (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) 0).contains x4 = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22844) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 x4 (poolManager_block_22844_stack (x1 := x1) (x2 := x2) (R := R)) mem aw rdata σ (k + 7) (C + ((24))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.Bytecode.decodes_code immWords (t := 22844) rfl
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
  have r7 := r6.jump d6.head hvalid (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManager_block_22844_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : (D_J (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) 0).contains x4 = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22844) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 x4 (poolManager_block_22844_stack (x1 := x1) (x2 := x2) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManager_block_22844 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManager_block_22851_taken`. -/
def poolManager_block_22851_taken_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.sub (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1)) :: (UInt256.lt (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1)) :: x0 :: x1 :: x2 :: (UInt256.mul x0 x1) :: (UInt256.sub (UInt256.sub (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1)) (UInt256.lt (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 22851. -/
theorem poolManager_block_22851_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt x2 (UInt256.sub (UInt256.sub (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1)) (UInt256.lt (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1))))) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22851) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 816) (poolManager_block_22851_taken_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw rdata σ (k + 28) (C + ((96))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.Bytecode.decodes_code immWords (t := 22851) rfl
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
  have r28 := r27.jumpiT d27.head hcond (Benchmarks.UniswapV4PoolManager.Bytecode.jumpdest_code immWords (t := 816) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r28 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManager_block_22851_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt x2 (UInt256.sub (UInt256.sub (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1)) (UInt256.lt (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1))))) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22851) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 816) (poolManager_block_22851_taken_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManager_block_22851_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManager_block_22851_fallthrough`. -/
def poolManager_block_22851_fallthrough_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.sub (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1)) :: (UInt256.lt (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1)) :: x0 :: x1 :: x2 :: (UInt256.mul x0 x1) :: (UInt256.sub (UInt256.sub (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1)) (UInt256.lt (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 22851. -/
theorem poolManager_block_22851_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt x2 (UInt256.sub (UInt256.sub (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1)) (UInt256.lt (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1))))) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22851) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22913) (poolManager_block_22851_fallthrough_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw rdata σ (k + 28) (C + ((96))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.Bytecode.decodes_code immWords (t := 22851) rfl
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
theorem poolManager_block_22851_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.gt x2 (UInt256.sub (UInt256.sub (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1)) (UInt256.lt (UInt256.mulMod x0 x1 (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935)) (UInt256.mul x0 x1))))) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22851) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22913) (poolManager_block_22851_fallthrough_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManager_block_22851_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManager_block_22913_taken`. -/
def poolManager_block_22913_taken_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 22913. -/
theorem poolManager_block_22913_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq x0 x1) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22913) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23002) (poolManager_block_22913_taken_stack (R := R)) mem aw rdata σ (k + 3) (C + ((16))) := by
  let r0 := h
  have d0 := (Benchmarks.UniswapV4PoolManager.Bytecode.decodes_code immWords (t := 22851) rfl).drop 28 22913 rfl
  have r1 := r0.eq d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 23002) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiT d2.head hcond (Benchmarks.UniswapV4PoolManager.Bytecode.jumpdest_code immWords (t := 23002) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManager_block_22913_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq x0 x1) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22913) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23002) (poolManager_block_22913_taken_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManager_block_22913_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManager_block_22913_fallthrough`. -/
def poolManager_block_22913_fallthrough_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 22913. -/
theorem poolManager_block_22913_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq x0 x1) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22913) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22918) (poolManager_block_22913_fallthrough_stack (R := R)) mem aw rdata σ (k + 3) (C + ((16))) := by
  let r0 := h
  have d0 := (Benchmarks.UniswapV4PoolManager.Bytecode.decodes_code immWords (t := 22851) rfl).drop 28 22913 rfl
  have r1 := r0.eq d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 23002) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiNT d2.head hcond (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManager_block_22913_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.eq x0 x1) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22913) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22918) (poolManager_block_22913_fallthrough_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManager_block_22913_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

end poolManagerBlocks
