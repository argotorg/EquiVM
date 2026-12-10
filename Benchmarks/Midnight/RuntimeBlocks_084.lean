import Reasoning.Reach
import Benchmarks.Midnight.Bytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace midnightBlocks

set_option maxRecDepth 10000

/-- Automatically generated RD summary for bytecode block at pc 22436. -/
theorem midnight_block_22436_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt x1 (UInt256.ofNat 15552000))) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22436) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22570) (x0 :: x1 :: R) mem aw rdata σ (k + 7) (C + ((26))) := by
  let r0 := h
  have d0 := Benchmarks.Midnight.Bytecode.decodes_code (t := 22436) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pushConst (UInt256.ofNat 15552000) (width := 3) (op := .PUSH3) (by decide) d1.head (by evm_ov)
  have d2 := d1.next (Nat.succ 3) rfl
  have r3 := r2.dup3 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.lt d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.iszero d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 22570) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (Benchmarks.Midnight.Bytecode.jumpdest_code (t := 22570) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_22436_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt x1 (UInt256.ofNat 15552000))) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22436) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22570) (x0 :: x1 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_22436_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 22436. -/
theorem midnight_block_22436_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt x1 (UInt256.ofNat 15552000))) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22436) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22448) (x0 :: x1 :: R) mem aw rdata σ (k + 7) (C + ((26))) := by
  let r0 := h
  have d0 := Benchmarks.Midnight.Bytecode.decodes_code (t := 22436) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pushConst (UInt256.ofNat 15552000) (width := 3) (op := .PUSH3) (by decide) d1.head (by evm_ov)
  have d2 := d1.next (Nat.succ 3) rfl
  have r3 := r2.dup3 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.lt d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.iszero d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 22570) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_22436_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lt x1 (UInt256.ofNat 15552000))) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22436) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22448) (x0 :: x1 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_22436_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_22448_taken`. -/
def midnight_block_22448_taken_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: (UInt256.mul (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 64)) (UInt256.ofNat 65535)) (UInt256.ofNat 1000000000000)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 22448. -/
theorem midnight_block_22448_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lor (UInt256.isZero (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 64)) (UInt256.ofNat 65535))) (UInt256.eq (UInt256.ofNat 1000000000000) (UInt256.div (UInt256.mul (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 64)) (UInt256.ofNat 65535)) (UInt256.ofNat 1000000000000)) (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 64)) (UInt256.ofNat 65535)))))) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22448) (x0 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 7302) (midnight_block_22448_taken_stack (x0 := x0) (R := R)) mem aw rdata σ (k + 21) (C + ((74))) := by
  let r0 := h
  have d0 := (Benchmarks.Midnight.Bytecode.decodes_code (t := 22436) rfl).drop 7 22448 rfl
  have r1 := r0.push2 (UInt256.ofNat 65535) d0.head (by evm_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.dup2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 64) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.shr d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.and d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.pushConst (UInt256.ofNat 1000000000000) (width := 5) (op := .PUSH5) (by decide) d6.head (by evm_ov)
  have d7 := d6.next (Nat.succ 5) rfl
  have r8 := r7.dup3 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.mul d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap2 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.dup1 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup4 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.div d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.pushConst (UInt256.ofNat 1000000000000) (width := 5) (op := .PUSH5) (by decide) d13.head (by evm_ov)
  have d14 := d13.next (Nat.succ 5) rfl
  have r15 := r14.eq d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.swap1 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.iszero d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.or d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.iszero d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.push2 (UInt256.ofNat 7302) d19.head (by evm_ov)
  have d20 := d19.next 3 rfl
  have r21 := r20.jumpiT d20.head hcond (Benchmarks.Midnight.Bytecode.jumpdest_code (t := 7302) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r21 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_22448_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lor (UInt256.isZero (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 64)) (UInt256.ofNat 65535))) (UInt256.eq (UInt256.ofNat 1000000000000) (UInt256.div (UInt256.mul (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 64)) (UInt256.ofNat 65535)) (UInt256.ofNat 1000000000000)) (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 64)) (UInt256.ofNat 65535)))))) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22448) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 7302) (midnight_block_22448_taken_stack (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_22448_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_22448_fallthrough`. -/
def midnight_block_22448_fallthrough_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: (UInt256.mul (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 64)) (UInt256.ofNat 65535)) (UInt256.ofNat 1000000000000)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 22448. -/
theorem midnight_block_22448_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lor (UInt256.isZero (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 64)) (UInt256.ofNat 65535))) (UInt256.eq (UInt256.ofNat 1000000000000) (UInt256.div (UInt256.mul (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 64)) (UInt256.ofNat 65535)) (UInt256.ofNat 1000000000000)) (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 64)) (UInt256.ofNat 65535)))))) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22448) (x0 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22484) (midnight_block_22448_fallthrough_stack (x0 := x0) (R := R)) mem aw rdata σ (k + 21) (C + ((74))) := by
  let r0 := h
  have d0 := (Benchmarks.Midnight.Bytecode.decodes_code (t := 22436) rfl).drop 7 22448 rfl
  have r1 := r0.push2 (UInt256.ofNat 65535) d0.head (by evm_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.dup2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 64) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.shr d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.and d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.pushConst (UInt256.ofNat 1000000000000) (width := 5) (op := .PUSH5) (by decide) d6.head (by evm_ov)
  have d7 := d6.next (Nat.succ 5) rfl
  have r8 := r7.dup3 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.mul d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap2 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.dup1 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup4 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.div d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.pushConst (UInt256.ofNat 1000000000000) (width := 5) (op := .PUSH5) (by decide) d13.head (by evm_ov)
  have d14 := d13.next (Nat.succ 5) rfl
  have r15 := r14.eq d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.swap1 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.iszero d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.or d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.iszero d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.push2 (UInt256.ofNat 7302) d19.head (by evm_ov)
  have d20 := d19.next 3 rfl
  have r21 := r20.jumpiNT d20.head hcond (by evm_ov)
  exact RD.normalizeCounters r21 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_22448_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lor (UInt256.isZero (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 64)) (UInt256.ofNat 65535))) (UInt256.eq (UInt256.ofNat 1000000000000) (UInt256.div (UInt256.mul (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 64)) (UInt256.ofNat 65535)) (UInt256.ofNat 1000000000000)) (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 64)) (UInt256.ofNat 65535)))))) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22448) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22484) (midnight_block_22448_fallthrough_stack (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_22448_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_22484_taken`. -/
def midnight_block_22484_taken_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  (x1 :: (UInt256.mul (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 80)) (UInt256.ofNat 65535)) (UInt256.ofNat 1000000000000)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 22484. -/
theorem midnight_block_22484_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lor (UInt256.isZero (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 80)) (UInt256.ofNat 65535))) (UInt256.eq (UInt256.ofNat 1000000000000) (UInt256.div (UInt256.mul (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 80)) (UInt256.ofNat 65535)) (UInt256.ofNat 1000000000000)) (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 80)) (UInt256.ofNat 65535)))))) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22484) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 7302) (midnight_block_22484_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 21) (C + ((74))) := by
  let r0 := h
  have d0 := (Benchmarks.Midnight.Bytecode.decodes_code (t := 22436) rfl).drop 28 22484 rfl
  have r1 := r0.push2 (UInt256.ofNat 65535) d0.head (by evm_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.swap1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 80) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.shr d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.and d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.pushConst (UInt256.ofNat 1000000000000) (width := 5) (op := .PUSH5) (by decide) d6.head (by evm_ov)
  have d7 := d6.next (Nat.succ 5) rfl
  have r8 := r7.dup3 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.mul d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap2 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.dup1 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup4 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.div d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.pushConst (UInt256.ofNat 1000000000000) (width := 5) (op := .PUSH5) (by decide) d13.head (by evm_ov)
  have d14 := d13.next (Nat.succ 5) rfl
  have r15 := r14.eq d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.swap1 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.iszero d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.or d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.iszero d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.push2 (UInt256.ofNat 7302) d19.head (by evm_ov)
  have d20 := d19.next 3 rfl
  have r21 := r20.jumpiT d20.head hcond (Benchmarks.Midnight.Bytecode.jumpdest_code (t := 7302) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r21 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_22484_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lor (UInt256.isZero (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 80)) (UInt256.ofNat 65535))) (UInt256.eq (UInt256.ofNat 1000000000000) (UInt256.div (UInt256.mul (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 80)) (UInt256.ofNat 65535)) (UInt256.ofNat 1000000000000)) (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 80)) (UInt256.ofNat 65535)))))) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22484) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 7302) (midnight_block_22484_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_22484_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_22484_fallthrough`. -/
def midnight_block_22484_fallthrough_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  (x1 :: (UInt256.mul (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 80)) (UInt256.ofNat 65535)) (UInt256.ofNat 1000000000000)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 22484. -/
theorem midnight_block_22484_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lor (UInt256.isZero (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 80)) (UInt256.ofNat 65535))) (UInt256.eq (UInt256.ofNat 1000000000000) (UInt256.div (UInt256.mul (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 80)) (UInt256.ofNat 65535)) (UInt256.ofNat 1000000000000)) (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 80)) (UInt256.ofNat 65535)))))) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22484) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22520) (midnight_block_22484_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 21) (C + ((74))) := by
  let r0 := h
  have d0 := (Benchmarks.Midnight.Bytecode.decodes_code (t := 22436) rfl).drop 28 22484 rfl
  have r1 := r0.push2 (UInt256.ofNat 65535) d0.head (by evm_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.swap1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 80) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.shr d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.and d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.pushConst (UInt256.ofNat 1000000000000) (width := 5) (op := .PUSH5) (by decide) d6.head (by evm_ov)
  have d7 := d6.next (Nat.succ 5) rfl
  have r8 := r7.dup3 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.mul d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap2 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.dup1 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup4 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.div d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.pushConst (UInt256.ofNat 1000000000000) (width := 5) (op := .PUSH5) (by decide) d13.head (by evm_ov)
  have d14 := d13.next (Nat.succ 5) rfl
  have r15 := r14.eq d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.swap1 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.iszero d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.or d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.iszero d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.push2 (UInt256.ofNat 7302) d19.head (by evm_ov)
  have d20 := d19.next 3 rfl
  have r21 := r20.jumpiNT d20.head hcond (by evm_ov)
  exact RD.normalizeCounters r21 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_22484_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lor (UInt256.isZero (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 80)) (UInt256.ofNat 65535))) (UInt256.eq (UInt256.ofNat 1000000000000) (UInt256.div (UInt256.mul (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 80)) (UInt256.ofNat 65535)) (UInt256.ofNat 1000000000000)) (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 80)) (UInt256.ofNat 65535)))))) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22484) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22520) (midnight_block_22484_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_22484_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_22520`. -/
def midnight_block_22520_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 7776000) :: (UInt256.ofNat 16777215) :: (UInt256.ofNat 22009) :: x0 :: (UInt256.ofNat 7530) :: (UInt256.ofNat 15552000) :: (UInt256.ofNat 22015) :: x2 :: (UInt256.ofNat 22021) :: (UInt256.ofNat 4294967295) :: (UInt256.ofNat 22027) :: x1 :: (UInt256.ofNat 22033) :: R)

/-- Automatically generated RD summary for bytecode block at pc 22520. -/
theorem midnight_block_22520 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 13 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22520) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22561) (midnight_block_22520_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw rdata σ (k + 16) (C + ((48))) := by
  let r0 := h
  have d0 := (Benchmarks.Midnight.Bytecode.decodes_code (t := 22436) rfl).drop 49 22520 rfl
  have r1 := r0.push4 (UInt256.ofNat 4294967295) d0.head (by evm_ov)
  have d1 := d0.next 5 rfl
  have r2 := r1.push2 (UInt256.ofNat 22021) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push2 (UInt256.ofNat 22033) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.swap5 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 22015) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.push2 (UInt256.ofNat 22027) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.swap5 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (UInt256.ofNat 7530) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.pushConst (UInt256.ofNat 7776000) (width := 3) (op := .PUSH3) (by decide) d8.head (by evm_ov)
  have d9 := d8.next (Nat.succ 3) rfl
  have r10 := r9.swap8 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push2 (UInt256.ofNat 22009) d10.head (by evm_ov)
  have d11 := d10.next 3 rfl
  have r12 := r11.pushConst (UInt256.ofNat 16777215) (width := 3) (op := .PUSH3) (by decide) d11.head (by evm_ov)
  have d12 := d11.next (Nat.succ 3) rfl
  have r13 := r12.pushConst (UInt256.ofNat 15552000) (width := 3) (op := .PUSH3) (by decide) d12.head (by evm_ov)
  have d13 := d12.next (Nat.succ 3) rfl
  have r14 := r13.swap5 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.swap3 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.swap11 d15.head (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_22520_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 13 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22520) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22561) (midnight_block_22520_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_22520 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_22561`. -/
def midnight_block_22561_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {x8 : UInt256} {x9 : UInt256} {x10 : UInt256} {x11 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: x1 :: x2 :: x5 :: x4 :: x11 :: x6 :: x7 :: x8 :: x9 :: x10 :: x3 :: R)

/-- Automatically generated RD summary for bytecode block at pc 22561. -/
theorem midnight_block_22561 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : UInt256} {R : List UInt256}
    (hstack : R.length + 13 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22561) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22427) (midnight_block_22561_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (x11 := x11) (R := R)) mem aw rdata σ (k + 7) (C + ((24))) := by
  let r0 := h
  have d0 := Benchmarks.Midnight.Bytecode.decodes_code (t := 22561) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap5 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap3 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap11 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap5 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 22427) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jump d6.head (Benchmarks.Midnight.Bytecode.jumpdest_code (t := 22427) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_22561_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : UInt256} {R : List UInt256}
    (hstack : R.length + 13 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22561) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22427) (midnight_block_22561_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (x11 := x11) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_22561 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_22570_taken`. -/
def midnight_block_22570_taken_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: (UInt256.mul (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 80)) (UInt256.ofNat 65535)) (UInt256.ofNat 1000000000000)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 22570. -/
theorem midnight_block_22570_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lor (UInt256.isZero (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 80)) (UInt256.ofNat 65535))) (UInt256.eq (UInt256.ofNat 1000000000000) (UInt256.div (UInt256.mul (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 80)) (UInt256.ofNat 65535)) (UInt256.ofNat 1000000000000)) (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 80)) (UInt256.ofNat 65535)))))) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22570) (x0 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 7302) (midnight_block_22570_taken_stack (x0 := x0) (R := R)) mem aw rdata σ (k + 22) (C + ((75))) := by
  let r0 := h
  have d0 := Benchmarks.Midnight.Bytecode.decodes_code (t := 22570) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 65535) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 80) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shr d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.and d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.swap1 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.pushConst (UInt256.ofNat 1000000000000) (width := 5) (op := .PUSH5) (by decide) d7.head (by evm_ov)
  have d8 := d7.next (Nat.succ 5) rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.mul d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.swap2 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup1 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.dup4 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.div d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.pushConst (UInt256.ofNat 1000000000000) (width := 5) (op := .PUSH5) (by decide) d14.head (by evm_ov)
  have d15 := d14.next (Nat.succ 5) rfl
  have r16 := r15.eq d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.swap1 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.iszero d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.or d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.iszero d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push2 (UInt256.ofNat 7302) d20.head (by evm_ov)
  have d21 := d20.next 3 rfl
  have r22 := r21.jumpiT d21.head hcond (Benchmarks.Midnight.Bytecode.jumpdest_code (t := 7302) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r22 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_22570_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lor (UInt256.isZero (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 80)) (UInt256.ofNat 65535))) (UInt256.eq (UInt256.ofNat 1000000000000) (UInt256.div (UInt256.mul (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 80)) (UInt256.ofNat 65535)) (UInt256.ofNat 1000000000000)) (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 80)) (UInt256.ofNat 65535)))))) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22570) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 7302) (midnight_block_22570_taken_stack (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_22570_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_22570_fallthrough`. -/
def midnight_block_22570_fallthrough_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: (UInt256.mul (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 80)) (UInt256.ofNat 65535)) (UInt256.ofNat 1000000000000)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 22570. -/
theorem midnight_block_22570_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lor (UInt256.isZero (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 80)) (UInt256.ofNat 65535))) (UInt256.eq (UInt256.ofNat 1000000000000) (UInt256.div (UInt256.mul (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 80)) (UInt256.ofNat 65535)) (UInt256.ofNat 1000000000000)) (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 80)) (UInt256.ofNat 65535)))))) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22570) (x0 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22607) (midnight_block_22570_fallthrough_stack (x0 := x0) (R := R)) mem aw rdata σ (k + 22) (C + ((75))) := by
  let r0 := h
  have d0 := Benchmarks.Midnight.Bytecode.decodes_code (t := 22570) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 65535) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 80) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shr d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.and d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.swap1 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.pushConst (UInt256.ofNat 1000000000000) (width := 5) (op := .PUSH5) (by decide) d7.head (by evm_ov)
  have d8 := d7.next (Nat.succ 5) rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.mul d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.swap2 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup1 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.dup4 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.div d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.pushConst (UInt256.ofNat 1000000000000) (width := 5) (op := .PUSH5) (by decide) d14.head (by evm_ov)
  have d15 := d14.next (Nat.succ 5) rfl
  have r16 := r15.eq d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.swap1 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.iszero d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.or d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.iszero d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push2 (UInt256.ofNat 7302) d20.head (by evm_ov)
  have d21 := d20.next 3 rfl
  have r22 := r21.jumpiNT d21.head hcond (by evm_ov)
  exact RD.normalizeCounters r22 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_22570_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lor (UInt256.isZero (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 80)) (UInt256.ofNat 65535))) (UInt256.eq (UInt256.ofNat 1000000000000) (UInt256.div (UInt256.mul (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 80)) (UInt256.ofNat 65535)) (UInt256.ofNat 1000000000000)) (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 80)) (UInt256.ofNat 65535)))))) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22570) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22607) (midnight_block_22570_fallthrough_stack (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_22570_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_22607_taken`. -/
def midnight_block_22607_taken_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  (x1 :: (UInt256.mul (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 96)) (UInt256.ofNat 65535)) (UInt256.ofNat 1000000000000)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 22607. -/
theorem midnight_block_22607_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lor (UInt256.isZero (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 96)) (UInt256.ofNat 65535))) (UInt256.eq (UInt256.ofNat 1000000000000) (UInt256.div (UInt256.mul (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 96)) (UInt256.ofNat 65535)) (UInt256.ofNat 1000000000000)) (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 96)) (UInt256.ofNat 65535)))))) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22607) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 7302) (midnight_block_22607_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 21) (C + ((74))) := by
  let r0 := h
  have d0 := (Benchmarks.Midnight.Bytecode.decodes_code (t := 22570) rfl).drop 22 22607 rfl
  have r1 := r0.push2 (UInt256.ofNat 65535) d0.head (by evm_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.swap1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 96) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.shr d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.and d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.pushConst (UInt256.ofNat 1000000000000) (width := 5) (op := .PUSH5) (by decide) d6.head (by evm_ov)
  have d7 := d6.next (Nat.succ 5) rfl
  have r8 := r7.dup3 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.mul d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap2 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.dup1 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup4 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.div d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.pushConst (UInt256.ofNat 1000000000000) (width := 5) (op := .PUSH5) (by decide) d13.head (by evm_ov)
  have d14 := d13.next (Nat.succ 5) rfl
  have r15 := r14.eq d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.swap1 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.iszero d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.or d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.iszero d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.push2 (UInt256.ofNat 7302) d19.head (by evm_ov)
  have d20 := d19.next 3 rfl
  have r21 := r20.jumpiT d20.head hcond (Benchmarks.Midnight.Bytecode.jumpdest_code (t := 7302) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r21 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_22607_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lor (UInt256.isZero (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 96)) (UInt256.ofNat 65535))) (UInt256.eq (UInt256.ofNat 1000000000000) (UInt256.div (UInt256.mul (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 96)) (UInt256.ofNat 65535)) (UInt256.ofNat 1000000000000)) (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 96)) (UInt256.ofNat 65535)))))) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22607) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 7302) (midnight_block_22607_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_22607_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_22607_fallthrough`. -/
def midnight_block_22607_fallthrough_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  (x1 :: (UInt256.mul (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 96)) (UInt256.ofNat 65535)) (UInt256.ofNat 1000000000000)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 22607. -/
theorem midnight_block_22607_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lor (UInt256.isZero (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 96)) (UInt256.ofNat 65535))) (UInt256.eq (UInt256.ofNat 1000000000000) (UInt256.div (UInt256.mul (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 96)) (UInt256.ofNat 65535)) (UInt256.ofNat 1000000000000)) (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 96)) (UInt256.ofNat 65535)))))) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22607) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22643) (midnight_block_22607_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 21) (C + ((74))) := by
  let r0 := h
  have d0 := (Benchmarks.Midnight.Bytecode.decodes_code (t := 22570) rfl).drop 22 22607 rfl
  have r1 := r0.push2 (UInt256.ofNat 65535) d0.head (by evm_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.swap1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 96) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.shr d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.and d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.pushConst (UInt256.ofNat 1000000000000) (width := 5) (op := .PUSH5) (by decide) d6.head (by evm_ov)
  have d7 := d6.next (Nat.succ 5) rfl
  have r8 := r7.dup3 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.mul d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap2 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.dup1 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup4 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.div d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.pushConst (UInt256.ofNat 1000000000000) (width := 5) (op := .PUSH5) (by decide) d13.head (by evm_ov)
  have d14 := d13.next (Nat.succ 5) rfl
  have r15 := r14.eq d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.swap1 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.iszero d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.or d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.iszero d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.push2 (UInt256.ofNat 7302) d19.head (by evm_ov)
  have d20 := d19.next 3 rfl
  have r21 := r20.jumpiNT d20.head hcond (by evm_ov)
  exact RD.normalizeCounters r21 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_22607_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lor (UInt256.isZero (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 96)) (UInt256.ofNat 65535))) (UInt256.eq (UInt256.ofNat 1000000000000) (UInt256.div (UInt256.mul (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 96)) (UInt256.ofNat 65535)) (UInt256.ofNat 1000000000000)) (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 96)) (UInt256.ofNat 65535)))))) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22607) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22643) (midnight_block_22607_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_22607_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_22643`. -/
def midnight_block_22643_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 15552000) :: (UInt256.ofNat 16777215) :: (UInt256.ofNat 22009) :: x0 :: (UInt256.ofNat 7530) :: (UInt256.ofNat 31104000) :: (UInt256.ofNat 22015) :: x2 :: (UInt256.ofNat 22021) :: (UInt256.ofNat 4294967295) :: (UInt256.ofNat 22027) :: x1 :: (UInt256.ofNat 22033) :: R)

/-- Automatically generated RD summary for bytecode block at pc 22643. -/
theorem midnight_block_22643 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 14 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22643) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22561) (midnight_block_22643_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw rdata σ (k + 18) (C + ((59))) := by
  let r0 := h
  have d0 := (Benchmarks.Midnight.Bytecode.decodes_code (t := 22570) rfl).drop 43 22643 rfl
  have r1 := r0.push4 (UInt256.ofNat 4294967295) d0.head (by evm_ov)
  have d1 := d0.next 5 rfl
  have r2 := r1.push2 (UInt256.ofNat 22021) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push2 (UInt256.ofNat 22033) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.swap5 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 22015) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.push2 (UInt256.ofNat 22027) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.swap5 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (UInt256.ofNat 7530) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.pushConst (UInt256.ofNat 15552000) (width := 3) (op := .PUSH3) (by decide) d8.head (by evm_ov)
  have d9 := d8.next (Nat.succ 3) rfl
  have r10 := r9.swap8 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push2 (UInt256.ofNat 22009) d10.head (by evm_ov)
  have d11 := d10.next 3 rfl
  have r12 := r11.pushConst (UInt256.ofNat 16777215) (width := 3) (op := .PUSH3) (by decide) d11.head (by evm_ov)
  have d12 := d11.next (Nat.succ 3) rfl
  have r13 := r12.push4 (UInt256.ofNat 31104000) d12.head (by evm_ov)
  have d13 := d12.next 5 rfl
  have r14 := r13.swap5 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.swap3 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.swap11 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push2 (UInt256.ofNat 22561) d16.head (by evm_ov)
  have d17 := d16.next 3 rfl
  have r18 := r17.jump d17.head (Benchmarks.Midnight.Bytecode.jumpdest_code (t := 22561) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r18 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_22643_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 14 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22643) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22561) (midnight_block_22643_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_22643 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_22689_taken`. -/
def midnight_block_22689_taken_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.mul (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 96)) (UInt256.ofNat 65535)) (UInt256.ofNat 1000000000000)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 22689. -/
theorem midnight_block_22689_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lor (UInt256.isZero (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 96)) (UInt256.ofNat 65535))) (UInt256.eq (UInt256.ofNat 1000000000000) (UInt256.div (UInt256.mul (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 96)) (UInt256.ofNat 65535)) (UInt256.ofNat 1000000000000)) (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 96)) (UInt256.ofNat 65535)))))) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22689) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 7302) (midnight_block_22689_taken_stack (x0 := x0) (R := R)) mem aw rdata σ (k + 22) (C + ((74))) := by
  let r0 := h
  have d0 := Benchmarks.Midnight.Bytecode.decodes_code (t := 22689) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 65535) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.swap2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 96) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.shr d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.and d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.pushConst (UInt256.ofNat 1000000000000) (width := 5) (op := .PUSH5) (by decide) d7.head (by evm_ov)
  have d8 := d7.next (Nat.succ 5) rfl
  have r9 := r8.dup2 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.mul d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.swap1 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup1 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.dup3 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.div d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.pushConst (UInt256.ofNat 1000000000000) (width := 5) (op := .PUSH5) (by decide) d14.head (by evm_ov)
  have d15 := d14.next (Nat.succ 5) rfl
  have r16 := r15.eq d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.swap1 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.iszero d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.or d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.iszero d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push2 (UInt256.ofNat 7302) d20.head (by evm_ov)
  have d21 := d20.next 3 rfl
  have r22 := r21.jumpiT d21.head hcond (Benchmarks.Midnight.Bytecode.jumpdest_code (t := 7302) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r22 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_22689_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lor (UInt256.isZero (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 96)) (UInt256.ofNat 65535))) (UInt256.eq (UInt256.ofNat 1000000000000) (UInt256.div (UInt256.mul (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 96)) (UInt256.ofNat 65535)) (UInt256.ofNat 1000000000000)) (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 96)) (UInt256.ofNat 65535)))))) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22689) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 7302) (midnight_block_22689_taken_stack (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_22689_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_22689_fallthrough`. -/
def midnight_block_22689_fallthrough_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.mul (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 96)) (UInt256.ofNat 65535)) (UInt256.ofNat 1000000000000)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 22689. -/
theorem midnight_block_22689_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lor (UInt256.isZero (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 96)) (UInt256.ofNat 65535))) (UInt256.eq (UInt256.ofNat 1000000000000) (UInt256.div (UInt256.mul (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 96)) (UInt256.ofNat 65535)) (UInt256.ofNat 1000000000000)) (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 96)) (UInt256.ofNat 65535)))))) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22689) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22726) (midnight_block_22689_fallthrough_stack (x0 := x0) (R := R)) mem aw rdata σ (k + 22) (C + ((74))) := by
  let r0 := h
  have d0 := Benchmarks.Midnight.Bytecode.decodes_code (t := 22689) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 65535) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.swap2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 96) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.shr d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.and d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.pushConst (UInt256.ofNat 1000000000000) (width := 5) (op := .PUSH5) (by decide) d7.head (by evm_ov)
  have d8 := d7.next (Nat.succ 5) rfl
  have r9 := r8.dup2 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.mul d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.swap1 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup1 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.dup3 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.div d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.pushConst (UInt256.ofNat 1000000000000) (width := 5) (op := .PUSH5) (by decide) d14.head (by evm_ov)
  have d15 := d14.next (Nat.succ 5) rfl
  have r16 := r15.eq d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.swap1 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.iszero d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.or d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.iszero d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push2 (UInt256.ofNat 7302) d20.head (by evm_ov)
  have d21 := d20.next 3 rfl
  have r22 := r21.jumpiNT d21.head hcond (by evm_ov)
  exact RD.normalizeCounters r22 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_22689_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.lor (UInt256.isZero (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 96)) (UInt256.ofNat 65535))) (UInt256.eq (UInt256.ofNat 1000000000000) (UInt256.div (UInt256.mul (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 96)) (UInt256.ofNat 65535)) (UInt256.ofNat 1000000000000)) (UInt256.land (UInt256.shiftRight x0 (UInt256.ofNat 96)) (UInt256.ofNat 65535)))))) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22689) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22726) (midnight_block_22689_fallthrough_stack (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_22689_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_22726`. -/
def midnight_block_22726_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 22726. -/
theorem midnight_block_22726 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hvalid : (D_J Benchmarks.Midnight.midnightBytecode 0).contains x1 = true)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22726) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 x1 (midnight_block_22726_stack (x0 := x0) (R := R)) mem aw rdata σ (k + 2) (C + ((11))) := by
  let r0 := h
  have d0 := (Benchmarks.Midnight.Bytecode.decodes_code (t := 22689) rfl).drop 22 22726 rfl
  have r1 := r0.swap1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.jump d1.head hvalid (by evm_ov)
  exact RD.normalizeCounters r2 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_22726_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hvalid : (D_J Benchmarks.Midnight.midnightBytecode 0).contains x1 = true)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22726) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 x1 (midnight_block_22726_stack (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_22726 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 22728. -/
theorem midnight_block_22728_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.ofNat rdata.size)) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22728) R mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22770) R mem aw rdata σ (k + 5) (C + ((19))) := by
  let r0 := h
  have d0 := Benchmarks.Midnight.Bytecode.decodes_code (t := 22728) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.returndatasize d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.iszero d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 22770) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Benchmarks.Midnight.Bytecode.jumpdest_code (t := 22770) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_22728_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.ofNat rdata.size)) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22728) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22770) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_22728_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 22728. -/
theorem midnight_block_22728_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.ofNat rdata.size)) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22728) R mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22735) R mem aw rdata σ (k + 5) (C + ((19))) := by
  let r0 := h
  have d0 := Benchmarks.Midnight.Bytecode.decodes_code (t := 22728) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.returndatasize d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.iszero d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 22770) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_22728_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.ofNat rdata.size)) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22728) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22735) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_22728_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_22735`. -/
def midnight_block_22735_stack {rdata : ByteArray} {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat rdata.size) :: (UInt256.ofNat 22745) :: x0 :: (UInt256.ofNat rdata.size) :: R)

/-- Automatically generated RD summary for bytecode block at pc 22735. -/
theorem midnight_block_22735 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22735) (x0 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 19016) (midnight_block_22735_stack (rdata := rdata) (x0 := x0) (R := R)) mem aw rdata σ (k + 6) (C + ((22))) := by
  let r0 := h
  have d0 := (Benchmarks.Midnight.Bytecode.decodes_code (t := 22728) rfl).drop 5 22735 rfl
  have r1 := r0.returndatasize d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 22745) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.dup3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 19016) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jump d5.head (Benchmarks.Midnight.Bytecode.jumpdest_code (t := 19016) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_22735_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22735) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 19016) (midnight_block_22735_stack (rdata := rdata) (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_22735 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_22745`. -/
def midnight_block_22745_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  ((memLoad (UInt256.ofNat 64) mem) :: x0 :: (UInt256.ofNat 22759) :: x2 :: x1 :: (memLoad (UInt256.ofNat 64) mem) :: R)

/-- Automatically generated RD summary for bytecode block at pc 22745. -/
theorem midnight_block_22745 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22745) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 18444) (midnight_block_22745_stack (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata σ (k + 9) (C + ((30) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.Midnight.Bytecode.decodes_code (t := 22745) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 22759) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.push1 (UInt256.ofNat 64) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := RD.genMload r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap4 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup5 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (UInt256.ofNat 18444) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jump d8.head (Benchmarks.Midnight.Bytecode.jumpdest_code (t := 18444) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_22745_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 22745) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 18444) (midnight_block_22745_stack (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_22745 hstack h)
  exact ⟨_, k', C', h'⟩

end midnightBlocks
