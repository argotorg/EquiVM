import Reasoning.Reach
import Reasoning.Immutables
import Benchmarks.UniswapV3.Pool.ImmutableCode
import Benchmarks.UniswapV3.Pool.Bytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace uniswapV3PoolBlocks

open Reasoning.Immutables
set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `uniswapV3Pool_block_12967_fallthrough`. -/
def uniswapV3Pool_block_12967_fallthrough_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.sub x1 x0) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 12967. -/
theorem uniswapV3Pool_block_12967_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.isZero (UInt256.slt x0 (UInt256.ofNat 0))) (UInt256.isZero (UInt256.sgt (UInt256.sub x1 x0) x1))) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 12967) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 12985) (uniswapV3Pool_block_12967_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 15) (C + ((50))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV3.Pool.Bytecode.decodes_code immWords (t := 12967) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup3 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.sub d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup3 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup2 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.sgt d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.iszero d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 0) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.dup4 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.slt d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.iszero d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.eq d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push2 (UInt256.ofNat 12989) d13.head (by evm_ov)
  have d14 := d13.next 3 rfl
  have r15 := r14.jumpiNT d14.head hcond (by evm_ov)
  exact RD.normalizeCounters r15 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV3Pool_block_12967_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.isZero (UInt256.slt x0 (UInt256.ofNat 0))) (UInt256.isZero (UInt256.sgt (UInt256.sub x1 x0) x1))) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 12967) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 12985) (uniswapV3Pool_block_12967_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV3Pool_block_12967_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 12985. -/
theorem uniswapV3Pool_block_12985 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 12985) R mem aw rdata σ k C)
    : RDrev fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) g s0 := by
  let r0 := h
  have d0 := (Benchmarks.UniswapV3.Pool.Bytecode.decodes_code immWords (t := 12967) rfl).drop 15 12985 rfl
  have r1 := r0.push1 (UInt256.ofNat 0) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.dup1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head (by evm_ov)

/-- Final stack for bytecode block summary `uniswapV3Pool_block_12989`. -/
def uniswapV3Pool_block_12989_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 12989. -/
theorem uniswapV3Pool_block_12989 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) 0).contains x3 = true)
    (h : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 12989) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 x3 (uniswapV3Pool_block_12989_stack (x0 := x0) (R := R)) mem aw rdata σ (k + 6) (C + ((19))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV3.Pool.Bytecode.decodes_code immWords (t := 12989) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap3 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.jump d5.head hvalid (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV3Pool_block_12989_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) 0).contains x3 = true)
    (h : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 12989) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 x3 (uniswapV3Pool_block_12989_stack (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV3Pool_block_12989 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `uniswapV3Pool_block_12995_taken`. -/
def uniswapV3Pool_block_12995_taken_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((x0 + x1) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 12995. -/
theorem uniswapV3Pool_block_12995_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.isZero (UInt256.slt x0 (UInt256.ofNat 0))) (UInt256.isZero (UInt256.slt (x0 + x1) x1))) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 12995) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 12989) (uniswapV3Pool_block_12995_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 15) (C + ((50))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV3.Pool.Bytecode.decodes_code immWords (t := 12995) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup3 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup2 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.slt d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.iszero d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 0) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.dup4 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.slt d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.iszero d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.eq d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push2 (UInt256.ofNat 12989) d13.head (by evm_ov)
  have d14 := d13.next 3 rfl
  have r15 := r14.jumpiT d14.head hcond (Benchmarks.UniswapV3.Pool.Bytecode.jumpdest_code immWords (t := 12989) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r15 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV3Pool_block_12995_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.isZero (UInt256.slt x0 (UInt256.ofNat 0))) (UInt256.isZero (UInt256.slt (x0 + x1) x1))) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 12995) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 12989) (uniswapV3Pool_block_12995_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV3Pool_block_12995_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `uniswapV3Pool_block_12995_fallthrough`. -/
def uniswapV3Pool_block_12995_fallthrough_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((x0 + x1) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 12995. -/
theorem uniswapV3Pool_block_12995_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.isZero (UInt256.slt x0 (UInt256.ofNat 0))) (UInt256.isZero (UInt256.slt (x0 + x1) x1))) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 12995) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13013) (uniswapV3Pool_block_12995_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 15) (C + ((50))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV3.Pool.Bytecode.decodes_code immWords (t := 12995) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup3 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup2 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.slt d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.iszero d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 0) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.dup4 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.slt d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.iszero d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.eq d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push2 (UInt256.ofNat 12989) d13.head (by evm_ov)
  have d14 := d13.next 3 rfl
  have r15 := r14.jumpiNT d14.head hcond (by evm_ov)
  exact RD.normalizeCounters r15 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV3Pool_block_12995_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.isZero (UInt256.slt x0 (UInt256.ofNat 0))) (UInt256.isZero (UInt256.slt (x0 + x1) x1))) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 12995) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13013) (uniswapV3Pool_block_12995_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV3Pool_block_12995_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 13013. -/
theorem uniswapV3Pool_block_13013 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13013) R mem aw rdata σ k C)
    : RDrev fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) g s0 := by
  let r0 := h
  have d0 := (Benchmarks.UniswapV3.Pool.Bytecode.decodes_code immWords (t := 12995) rfl).drop 15 13013 rfl
  have r1 := r0.push1 (UInt256.ofNat 0) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.dup1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head (by evm_ov)

/-- Final stack for bytecode block summary `uniswapV3Pool_block_13017_taken`. -/
def uniswapV3Pool_block_13017_taken_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.sub (UInt256.sub (UInt256.mulMod x2 x1 (UInt256.lnot (UInt256.ofNat 0))) (UInt256.mul x1 x2)) (UInt256.lt (UInt256.mulMod x2 x1 (UInt256.lnot (UInt256.ofNat 0))) (UInt256.mul x1 x2))) :: (UInt256.mul x1 x2) :: (UInt256.ofNat 0) :: x0 :: x1 :: x2 :: R)

/-- Automatically generated RD summary for bytecode block at pc 13017. -/
theorem uniswapV3Pool_block_13017_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (hcond : (UInt256.sub (UInt256.sub (UInt256.mulMod x2 x1 (UInt256.lnot (UInt256.ofNat 0))) (UInt256.mul x1 x2)) (UInt256.lt (UInt256.mulMod x2 x1 (UInt256.lnot (UInt256.ofNat 0))) (UInt256.mul x1 x2))) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13017) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13071) (uniswapV3Pool_block_13017_taken_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw rdata σ (k + 27) (C + ((91))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV3.Pool.Bytecode.decodes_code immWords (t := 13017) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 0) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 0) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.not d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup8 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.mulmod d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup7 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.dup7 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.mul d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.swap3 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.pop d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup3 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.dup2 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.lt d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.swap1 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.dup4 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.swap1 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.sub d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.sub d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.swap1 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.pop d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.dup1 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.push2 (UInt256.ofNat 13071) d25.head (by evm_ov)
  have d26 := d25.next 3 rfl
  have r27 := r26.jumpiT d26.head hcond (Benchmarks.UniswapV3.Pool.Bytecode.jumpdest_code immWords (t := 13071) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r27 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV3Pool_block_13017_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (hcond : (UInt256.sub (UInt256.sub (UInt256.mulMod x2 x1 (UInt256.lnot (UInt256.ofNat 0))) (UInt256.mul x1 x2)) (UInt256.lt (UInt256.mulMod x2 x1 (UInt256.lnot (UInt256.ofNat 0))) (UInt256.mul x1 x2))) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13017) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13071) (uniswapV3Pool_block_13017_taken_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV3Pool_block_13017_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `uniswapV3Pool_block_13017_fallthrough`. -/
def uniswapV3Pool_block_13017_fallthrough_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.sub (UInt256.sub (UInt256.mulMod x2 x1 (UInt256.lnot (UInt256.ofNat 0))) (UInt256.mul x1 x2)) (UInt256.lt (UInt256.mulMod x2 x1 (UInt256.lnot (UInt256.ofNat 0))) (UInt256.mul x1 x2))) :: (UInt256.mul x1 x2) :: (UInt256.ofNat 0) :: x0 :: x1 :: x2 :: R)

/-- Automatically generated RD summary for bytecode block at pc 13017. -/
theorem uniswapV3Pool_block_13017_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (hcond : (UInt256.sub (UInt256.sub (UInt256.mulMod x2 x1 (UInt256.lnot (UInt256.ofNat 0))) (UInt256.mul x1 x2)) (UInt256.lt (UInt256.mulMod x2 x1 (UInt256.lnot (UInt256.ofNat 0))) (UInt256.mul x1 x2))) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13017) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13048) (uniswapV3Pool_block_13017_fallthrough_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw rdata σ (k + 27) (C + ((91))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV3.Pool.Bytecode.decodes_code immWords (t := 13017) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 0) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 0) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.not d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup8 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.mulmod d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup7 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.dup7 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.mul d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.swap3 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.pop d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup3 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.dup2 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.lt d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.swap1 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.dup4 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.swap1 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.sub d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.sub d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.swap1 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.pop d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.dup1 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.push2 (UInt256.ofNat 13071) d25.head (by evm_ov)
  have d26 := d25.next 3 rfl
  have r27 := r26.jumpiNT d26.head hcond (by evm_ov)
  exact RD.normalizeCounters r27 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV3Pool_block_13017_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (hcond : (UInt256.sub (UInt256.sub (UInt256.mulMod x2 x1 (UInt256.lnot (UInt256.ofNat 0))) (UInt256.mul x1 x2)) (UInt256.lt (UInt256.mulMod x2 x1 (UInt256.lnot (UInt256.ofNat 0))) (UInt256.mul x1 x2))) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13017) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13048) (uniswapV3Pool_block_13017_fallthrough_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV3Pool_block_13017_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 13048. -/
theorem uniswapV3Pool_block_13048_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.gt x3 (UInt256.ofNat 0)) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13048) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13060) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (Benchmarks.UniswapV3.Pool.Bytecode.decodes_code immWords (t := 13017) rfl).drop 27 13048 rfl
  have r1 := r0.push1 (UInt256.ofNat 0) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.dup5 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.gt d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 13060) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Benchmarks.UniswapV3.Pool.Bytecode.jumpdest_code immWords (t := 13060) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV3Pool_block_13048_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.gt x3 (UInt256.ofNat 0)) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13048) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13060) (x0 :: x1 :: x2 :: x3 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV3Pool_block_13048_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 13048. -/
theorem uniswapV3Pool_block_13048_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.gt x3 (UInt256.ofNat 0)) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13048) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13056) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (Benchmarks.UniswapV3.Pool.Bytecode.decodes_code immWords (t := 13017) rfl).drop 27 13048 rfl
  have r1 := r0.push1 (UInt256.ofNat 0) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.dup5 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.gt d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 13060) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV3Pool_block_13048_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.gt x3 (UInt256.ofNat 0)) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13048) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13056) (x0 :: x1 :: x2 :: x3 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV3Pool_block_13048_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 13056. -/
theorem uniswapV3Pool_block_13056 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13056) R mem aw rdata σ k C)
    : RDrev fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) g s0 := by
  let r0 := h
  have d0 := (Benchmarks.UniswapV3.Pool.Bytecode.decodes_code immWords (t := 13017) rfl).drop 32 13056 rfl
  have r1 := r0.push1 (UInt256.ofNat 0) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.dup1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head (by evm_ov)

/-- Final stack for bytecode block summary `uniswapV3Pool_block_13060`. -/
def uniswapV3Pool_block_13060_stack {x1 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.div x1 x3) :: x3 :: R)

/-- Automatically generated RD summary for bytecode block at pc 13060. -/
theorem uniswapV3Pool_block_13060 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13060) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13186) (uniswapV3Pool_block_13060_stack (x1 := x1) (x3 := x3) (R := R)) mem aw rdata σ (k + 9) (C + ((30))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV3.Pool.Bytecode.decodes_code immWords (t := 13060) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup3 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.div d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.pop d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (UInt256.ofNat 13186) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jump d8.head (Benchmarks.UniswapV3.Pool.Bytecode.jumpdest_code immWords (t := 13186) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV3Pool_block_13060_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13060) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13186) (uniswapV3Pool_block_13060_stack (x1 := x1) (x3 := x3) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV3Pool_block_13060 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 13071. -/
theorem uniswapV3Pool_block_13071_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.gt x3 x0) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13071) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13083) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ (k + 6) (C + ((23))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV3.Pool.Bytecode.decodes_code immWords (t := 13071) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup5 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.gt d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 13083) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (Benchmarks.UniswapV3.Pool.Bytecode.jumpdest_code immWords (t := 13083) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV3Pool_block_13071_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.gt x3 x0) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13071) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13083) (x0 :: x1 :: x2 :: x3 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV3Pool_block_13071_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 13071. -/
theorem uniswapV3Pool_block_13071_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.gt x3 x0) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13071) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13079) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ (k + 6) (C + ((23))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV3.Pool.Bytecode.decodes_code immWords (t := 13071) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup5 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.gt d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 13083) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV3Pool_block_13071_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.gt x3 x0) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13071) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13079) (x0 :: x1 :: x2 :: x3 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV3Pool_block_13071_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 13079. -/
theorem uniswapV3Pool_block_13079 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13079) R mem aw rdata σ k C)
    : RDrev fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) g s0 := by
  let r0 := h
  have d0 := (Benchmarks.UniswapV3.Pool.Bytecode.decodes_code immWords (t := 13071) rfl).drop 6 13079 rfl
  have r1 := r0.push1 (UInt256.ofNat 0) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.dup1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head (by evm_ov)

/-- Final stack for bytecode block summary `uniswapV3Pool_block_13083`. -/
def uniswapV3Pool_block_13083_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.sub (UInt256.ofNat 0) (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) :: (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3)) :: (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3))))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3))))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3))))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3))))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3))))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3)))))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3))))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3))))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3))))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3))))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3))))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3))))))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3))))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3))))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3))))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3))))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3))))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3)))))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3))))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3))))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3))))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3))))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3))))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3)))))))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3))))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3))))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3))))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3))))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3))))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3)))))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3))))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3))))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3))))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3))))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3))))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3))))))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3))))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3))))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3))))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3))))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3))))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3)))))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3))))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3))))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3))))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3))))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3))))) (UInt256.xor (UInt256.ofNat 2) (UInt256.mul (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) (UInt256.ofNat 3))))))))) :: (UInt256.mulMod x5 x4 x3) :: (UInt256.ofNat 0) :: x0 :: x1 :: x2 :: (UInt256.div x3 (UInt256.land x3 (UInt256.sub (UInt256.ofNat 0) x3))) :: x4 :: x5 :: R)

/-- Automatically generated RD summary for bytecode block at pc 13083. -/
theorem uniswapV3Pool_block_13083 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 14 ≤ 1024)
    (h : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13083) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13151) (uniswapV3Pool_block_13083_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) mem aw rdata σ (k + 64) (C + ((223))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV3.Pool.Bytecode.decodes_code immWords (t := 13083) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 0) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup5 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup7 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup9 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.mulmod d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 0) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.dup7 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup2 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.sub d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.dup8 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.and d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.swap7 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup8 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.swap1 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.div d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.swap7 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.push1 (UInt256.ofNat 2) d17.head (by evm_ov)
  have d18 := d17.next 2 rfl
  have r19 := r18.push1 (UInt256.ofNat 3) d18.head (by evm_ov)
  have d19 := d18.next 2 rfl
  have r20 := r19.dup10 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.mul d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.dup2 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.xor d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.dup1 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.dup11 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.mul d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.dup3 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.sub d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.mul d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.dup1 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.dup11 d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.mul d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.dup3 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.sub d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.mul d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.dup1 d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.dup11 d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.mul d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.dup3 d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.sub d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.mul d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.dup1 d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.dup11 d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.mul d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.dup3 d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := r45.sub d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.mul d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := r47.dup1 d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  have r49 := r48.dup11 d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := r49.mul d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := r50.dup3 d50.head (by evm_ov)
  have d51 := d50.next 1 rfl
  have r52 := r51.sub d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := r52.mul d52.head (by evm_ov)
  have d53 := d52.next 1 rfl
  have r54 := r53.dup1 d53.head (by evm_ov)
  have d54 := d53.next 1 rfl
  have r55 := r54.dup11 d54.head (by evm_ov)
  have d55 := d54.next 1 rfl
  have r56 := r55.mul d55.head (by evm_ov)
  have d56 := d55.next 1 rfl
  have r57 := r56.swap1 d56.head (by evm_ov)
  have d57 := d56.next 1 rfl
  have r58 := r57.swap2 d57.head (by evm_ov)
  have d58 := d57.next 1 rfl
  have r59 := r58.sub d58.head (by evm_ov)
  have d59 := d58.next 1 rfl
  have r60 := r59.mul d59.head (by evm_ov)
  have d60 := d59.next 1 rfl
  have r61 := r60.swap2 d60.head (by evm_ov)
  have d61 := d60.next 1 rfl
  have r62 := r61.dup2 d61.head (by evm_ov)
  have d62 := d61.next 1 rfl
  have r63 := r62.swap1 d62.head (by evm_ov)
  have d63 := d62.next 1 rfl
  have r64 := r63.sub d63.head (by evm_ov)
  exact RD.normalizeCounters r64 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV3Pool_block_13083_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 14 ≤ 1024)
    (h : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13083) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13151) (uniswapV3Pool_block_13083_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV3Pool_block_13083 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `uniswapV3Pool_block_13151`. -/
def uniswapV3Pool_block_13151_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x5 : UInt256} {x6 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.mul (UInt256.lor (UInt256.div (UInt256.sub x6 x3) x1) (UInt256.mul (UInt256.sub x5 (UInt256.gt x3 x6)) ((UInt256.ofNat 1) + (UInt256.div x0 x1)))) x2) :: R)

/-- Automatically generated RD summary for bytecode block at pc 13151. -/
theorem uniswapV3Pool_block_13151 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 : UInt256} {R : List UInt256}
    (hstack : R.length + 10 ≤ 1024)
    (h : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13151) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13186) (uniswapV3Pool_block_13151_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x5 := x5) (x6 := x6) (R := R)) mem aw rdata σ (k + 34) (C + ((108))) := by
  let r0 := h
  have d0 := (Benchmarks.UniswapV3.Pool.Bytecode.decodes_code immWords (t := 13083) rfl).drop 64 13151 rfl
  have r1 := r0.dup2 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.div d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 1) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.add d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup7 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup5 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.gt d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.swap1 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap6 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.sub d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.swap5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.swap1 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.swap5 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.mul d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.swap2 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.swap1 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.swap5 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.sub d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.swap3 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.swap1 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.swap3 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.div d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.swap2 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.swap1 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.swap2 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.or d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.swap2 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.swap1 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.swap2 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.mul d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.swap2 d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.pop d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.pop d33.head (by evm_ov)
  exact RD.normalizeCounters r34 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV3Pool_block_13151_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 : UInt256} {R : List UInt256}
    (hstack : R.length + 10 ≤ 1024)
    (h : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13151) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13186) (uniswapV3Pool_block_13151_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x5 := x5) (x6 := x6) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV3Pool_block_13151 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `uniswapV3Pool_block_13186`. -/
def uniswapV3Pool_block_13186_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 13186. -/
theorem uniswapV3Pool_block_13186 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : (D_J (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) 0).contains x4 = true)
    (h : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13186) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 x4 (uniswapV3Pool_block_13186_stack (x0 := x0) (R := R)) mem aw rdata σ (k + 7) (C + ((21))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV3.Pool.Bytecode.decodes_code immWords (t := 13186) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap4 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap3 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.pop d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.jump d6.head hvalid (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV3Pool_block_13186_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : (D_J (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) 0).contains x4 = true)
    (h : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13186) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 x4 (uniswapV3Pool_block_13186_stack (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV3Pool_block_13186 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `uniswapV3Pool_block_13193_taken`. -/
def uniswapV3Pool_block_13193_taken_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 0) :: (UInt256.ofNat 0) :: x0 :: x1 :: x2 :: x3 :: x4 :: R)

/-- Automatically generated RD summary for bytecode block at pc 13193. -/
theorem uniswapV3Pool_block_13193_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (hcond : (UInt256.land x4 (UInt256.ofNat 4294967295)) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13193) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13360) (uniswapV3Pool_block_13193_taken_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw rdata σ (k + 8) (C + ((29))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV3.Pool.Bytecode.decodes_code immWords (t := 13193) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 0) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push4 (UInt256.ofNat 4294967295) d3.head (by evm_ov)
  have d4 := d3.next 5 rfl
  have r5 := r4.dup8 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.and d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 13360) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiT d7.head hcond (Benchmarks.UniswapV3.Pool.Bytecode.jumpdest_code immWords (t := 13360) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV3Pool_block_13193_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (hcond : (UInt256.land x4 (UInt256.ofNat 4294967295)) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13193) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13360) (uniswapV3Pool_block_13193_taken_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV3Pool_block_13193_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `uniswapV3Pool_block_13193_fallthrough`. -/
def uniswapV3Pool_block_13193_fallthrough_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 0) :: (UInt256.ofNat 0) :: x0 :: x1 :: x2 :: x3 :: x4 :: R)

/-- Automatically generated RD summary for bytecode block at pc 13193. -/
theorem uniswapV3Pool_block_13193_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (hcond : (UInt256.land x4 (UInt256.ofNat 4294967295)) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13193) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13208) (uniswapV3Pool_block_13193_fallthrough_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw rdata σ (k + 8) (C + ((29))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV3.Pool.Bytecode.decodes_code immWords (t := 13193) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 0) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push4 (UInt256.ofNat 4294967295) d3.head (by evm_ov)
  have d4 := d3.next 5 rfl
  have r5 := r4.dup8 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.and d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 13360) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiNT d7.head hcond (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem uniswapV3Pool_block_13193_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (hcond : (UInt256.land x4 (UInt256.ofNat 4294967295)) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13193) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV3.Pool.immutableLayout.runtime Benchmarks.UniswapV3.Pool.uniswapV3PoolBytecode immWords) ee g s0 (UInt256.ofNat 13208) (uniswapV3Pool_block_13193_fallthrough_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (uniswapV3Pool_block_13193_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

end uniswapV3PoolBlocks
