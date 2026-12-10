import Reasoning.Reach
import Benchmarks.Midnight.Bytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace midnightBlocks

set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `midnight_block_10457_taken`. -/
def midnight_block_10457_taken_stack {mem : ByteArray} {R : List UInt256} : List UInt256 :=
  (((memLoad (UInt256.ofNat 384) ((memLoad (UInt256.ofNat 64) mem).toByteArray.write 0 mem (UInt256.ofNat 384).toNat 32)) + (UInt256.ofNat 480)) :: R)

/-- Final memory for bytecode block summary `midnight_block_10457_taken`. -/
def midnight_block_10457_taken_memory {mem : ByteArray} : ByteArray :=
  ((memLoad (UInt256.ofNat 64) mem).toByteArray.write 0 mem (UInt256.ofNat 384).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 10457. -/
theorem midnight_block_10457_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.lor (UInt256.gt ((memLoad (UInt256.ofNat 384) ((memLoad (UInt256.ofNat 64) mem).toByteArray.write 0 mem (UInt256.ofNat 384).toNat 32)) + (UInt256.ofNat 480)) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1))) (UInt256.lt ((memLoad (UInt256.ofNat 384) ((memLoad (UInt256.ofNat 64) mem).toByteArray.write 0 mem (UInt256.ofNat 384).toNat 32)) + (UInt256.ofNat 480)) (memLoad (UInt256.ofNat 384) ((memLoad (UInt256.ofNat 64) mem).toByteArray.write 0 mem (UInt256.ofNat 384).toNat 32)))) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10457) R mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 15087) (midnight_block_10457_taken_stack (mem := mem) (R := R)) (midnight_block_10457_taken_memory (mem := mem)) (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) rdata σ (k + 22) (C + ((73) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Benchmarks.Midnight.Bytecode.decodes_code (t := 10407) rfl).drop 33 10457 rfl
  have r1 := r0.push1 (UInt256.ofNat 64) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := RD.genMload r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 384) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := RD.genMstore r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 480) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.push2 (UInt256.ofNat 384) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := RD.genMload r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.add d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (UInt256.ofNat 384) d8.head (by evm_ov)
  have d9 := d8.next 3 rfl
  have r10 := RD.genMload r9 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.dup2 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.lt d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 1) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.push1 (UInt256.ofNat 1) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.push1 (UInt256.ofNat 64) d14.head (by evm_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.shl d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.sub d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.dup3 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.gt d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.or d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push2 (UInt256.ofNat 15087) d20.head (by evm_ov)
  have d21 := d20.next 3 rfl
  have r22 := r21.jumpiT d21.head hcond (Benchmarks.Midnight.Bytecode.jumpdest_code (t := 15087) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r22 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_10457_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.lor (UInt256.gt ((memLoad (UInt256.ofNat 384) ((memLoad (UInt256.ofNat 64) mem).toByteArray.write 0 mem (UInt256.ofNat 384).toNat 32)) + (UInt256.ofNat 480)) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1))) (UInt256.lt ((memLoad (UInt256.ofNat 384) ((memLoad (UInt256.ofNat 64) mem).toByteArray.write 0 mem (UInt256.ofNat 384).toNat 32)) + (UInt256.ofNat 480)) (memLoad (UInt256.ofNat 384) ((memLoad (UInt256.ofNat 64) mem).toByteArray.write 0 mem (UInt256.ofNat 384).toNat 32)))) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10457) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 15087) (midnight_block_10457_taken_stack (mem := mem) (R := R)) (midnight_block_10457_taken_memory (mem := mem)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_10457_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_10457_fallthrough`. -/
def midnight_block_10457_fallthrough_stack {mem : ByteArray} {R : List UInt256} : List UInt256 :=
  (((memLoad (UInt256.ofNat 384) ((memLoad (UInt256.ofNat 64) mem).toByteArray.write 0 mem (UInt256.ofNat 384).toNat 32)) + (UInt256.ofNat 480)) :: R)

/-- Final memory for bytecode block summary `midnight_block_10457_fallthrough`. -/
def midnight_block_10457_fallthrough_memory {mem : ByteArray} : ByteArray :=
  ((memLoad (UInt256.ofNat 64) mem).toByteArray.write 0 mem (UInt256.ofNat 384).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 10457. -/
theorem midnight_block_10457_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.lor (UInt256.gt ((memLoad (UInt256.ofNat 384) ((memLoad (UInt256.ofNat 64) mem).toByteArray.write 0 mem (UInt256.ofNat 384).toNat 32)) + (UInt256.ofNat 480)) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1))) (UInt256.lt ((memLoad (UInt256.ofNat 384) ((memLoad (UInt256.ofNat 64) mem).toByteArray.write 0 mem (UInt256.ofNat 384).toNat 32)) + (UInt256.ofNat 480)) (memLoad (UInt256.ofNat 384) ((memLoad (UInt256.ofNat 64) mem).toByteArray.write 0 mem (UInt256.ofNat 384).toNat 32)))) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10457) R mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10493) (midnight_block_10457_fallthrough_stack (mem := mem) (R := R)) (midnight_block_10457_fallthrough_memory (mem := mem)) (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) rdata σ (k + 22) (C + ((73) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Benchmarks.Midnight.Bytecode.decodes_code (t := 10407) rfl).drop 33 10457 rfl
  have r1 := r0.push1 (UInt256.ofNat 64) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := RD.genMload r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 384) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := RD.genMstore r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 480) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.push2 (UInt256.ofNat 384) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := RD.genMload r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.add d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (UInt256.ofNat 384) d8.head (by evm_ov)
  have d9 := d8.next 3 rfl
  have r10 := RD.genMload r9 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.dup2 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.lt d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 1) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.push1 (UInt256.ofNat 1) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.push1 (UInt256.ofNat 64) d14.head (by evm_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.shl d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.sub d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.dup3 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.gt d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.or d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push2 (UInt256.ofNat 15087) d20.head (by evm_ov)
  have d21 := d20.next 3 rfl
  have r22 := r21.jumpiNT d21.head hcond (by evm_ov)
  exact RD.normalizeCounters r22 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_10457_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.lor (UInt256.gt ((memLoad (UInt256.ofNat 384) ((memLoad (UInt256.ofNat 64) mem).toByteArray.write 0 mem (UInt256.ofNat 384).toNat 32)) + (UInt256.ofNat 480)) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1))) (UInt256.lt ((memLoad (UInt256.ofNat 384) ((memLoad (UInt256.ofNat 64) mem).toByteArray.write 0 mem (UInt256.ofNat 384).toNat 32)) + (UInt256.ofNat 480)) (memLoad (UInt256.ofNat 384) ((memLoad (UInt256.ofNat 64) mem).toByteArray.write 0 mem (UInt256.ofNat 384).toNat 32)))) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10457) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10493) (midnight_block_10457_fallthrough_stack (mem := mem) (R := R)) (midnight_block_10457_fallthrough_memory (mem := mem)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_10457_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_10493_taken`. -/
def midnight_block_10493_taken_stack {ee : ExecutionEnv} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((uInt256OfByteArray (ee.calldata.readBytes ((UInt256.ofNat 4) + x1).toNat 32)) :: x1 :: R)

/-- Final memory for bytecode block summary `midnight_block_10493_taken`. -/
def midnight_block_10493_taken_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 10493. -/
theorem midnight_block_10493_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.gt (uInt256OfByteArray (ee.calldata.readBytes ((UInt256.ofNat 4) + x1).toNat 32)) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1))) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10493) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 6350) (midnight_block_10493_taken_stack (ee := ee) (x1 := x1) (R := R)) (midnight_block_10493_taken_memory (mem := mem) (x0 := x0)) (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata σ (k + 15) (C + ((52) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Benchmarks.Midnight.Bytecode.decodes_code (t := 10407) rfl).drop 55 10493 rfl
  have r1 := r0.push1 (UInt256.ofNat 64) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := RD.genMstore r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 4) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.add d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.calldataload d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 1) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push1 (UInt256.ofNat 1) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.push1 (UInt256.ofNat 64) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.shl d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.sub d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup2 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.gt d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push2 (UInt256.ofNat 6350) d13.head (by evm_ov)
  have d14 := d13.next 3 rfl
  have r15 := r14.jumpiT d14.head hcond (Benchmarks.Midnight.Bytecode.jumpdest_code (t := 6350) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r15 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_10493_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.gt (uInt256OfByteArray (ee.calldata.readBytes ((UInt256.ofNat 4) + x1).toNat 32)) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1))) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10493) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 6350) (midnight_block_10493_taken_stack (ee := ee) (x1 := x1) (R := R)) (midnight_block_10493_taken_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_10493_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_10493_fallthrough`. -/
def midnight_block_10493_fallthrough_stack {ee : ExecutionEnv} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((uInt256OfByteArray (ee.calldata.readBytes ((UInt256.ofNat 4) + x1).toNat 32)) :: x1 :: R)

/-- Final memory for bytecode block summary `midnight_block_10493_fallthrough`. -/
def midnight_block_10493_fallthrough_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 10493. -/
theorem midnight_block_10493_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.gt (uInt256OfByteArray (ee.calldata.readBytes ((UInt256.ofNat 4) + x1).toNat 32)) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1))) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10493) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10515) (midnight_block_10493_fallthrough_stack (ee := ee) (x1 := x1) (R := R)) (midnight_block_10493_fallthrough_memory (mem := mem) (x0 := x0)) (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata σ (k + 15) (C + ((52) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Benchmarks.Midnight.Bytecode.decodes_code (t := 10407) rfl).drop 55 10493 rfl
  have r1 := r0.push1 (UInt256.ofNat 64) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := RD.genMstore r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 4) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.add d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.calldataload d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 1) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push1 (UInt256.ofNat 1) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.push1 (UInt256.ofNat 64) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.shl d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.sub d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup2 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.gt d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push2 (UInt256.ofNat 6350) d13.head (by evm_ov)
  have d14 := d13.next 3 rfl
  have r15 := r14.jumpiNT d14.head hcond (by evm_ov)
  exact RD.normalizeCounters r15 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_10493_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.gt (uInt256OfByteArray (ee.calldata.readBytes ((UInt256.ofNat 4) + x1).toNat 32)) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1))) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10493) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10515) (midnight_block_10493_fallthrough_stack (ee := ee) (x1 := x1) (R := R)) (midnight_block_10493_fallthrough_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_10493_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_10515`. -/
def midnight_block_10515_stack {ee : ExecutionEnv} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  (((x1 + x0) + (UInt256.ofNat 4)) :: (UInt256.ofNat ee.calldata.size) :: (UInt256.ofNat 10530) :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 10515. -/
theorem midnight_block_10515 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10515) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 18574) (midnight_block_10515_stack (ee := ee) (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 10) (C + ((34))) := by
  let r0 := h
  have d0 := (Benchmarks.Midnight.Bytecode.decodes_code (t := 10407) rfl).drop 70 10515 rfl
  have r1 := r0.push2 (UInt256.ofNat 10530) d0.head (by evm_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.swap1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 4) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.calldatasize d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.add d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.add d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (UInt256.ofNat 18574) d8.head (by evm_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jump d9.head (Benchmarks.Midnight.Bytecode.jumpdest_code (t := 18574) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r10 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_10515_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10515) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 18574) (midnight_block_10515_stack (ee := ee) (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_10515 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_10530`. -/
def midnight_block_10530_stack {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((x1 + (UInt256.ofNat 36)) :: (UInt256.ofNat 10547) :: x1 :: R)

/-- Final memory for bytecode block summary `midnight_block_10530`. -/
def midnight_block_10530_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (memLoad (UInt256.ofNat 384) mem).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 10530. -/
theorem midnight_block_10530 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10530) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 19003) (midnight_block_10530_stack (x1 := x1) (R := R)) (midnight_block_10530_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 384) mem) (⟨32⟩ : UInt256)) rdata σ (k + 10) (C + ((33) + (memExpansionCost aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 384) mem) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.Midnight.Bytecode.decodes_code (t := 10530) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 384) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := RD.genMstore r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 10547) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.push1 (UInt256.ofNat 36) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.dup3 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.add d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (UInt256.ofNat 19003) d8.head (by evm_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jump d9.head (Benchmarks.Midnight.Bytecode.jumpdest_code (t := 19003) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r10 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_10530_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10530) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 19003) (midnight_block_10530_stack (x1 := x1) (R := R)) (midnight_block_10530_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_10530 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_10547`. -/
def midnight_block_10547_stack {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((x1 + (UInt256.ofNat 68)) :: (UInt256.ofNat 10567) :: x1 :: R)

/-- Final memory for bytecode block summary `midnight_block_10547`. -/
def midnight_block_10547_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 32)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 10547. -/
theorem midnight_block_10547 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10547) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 18342) (midnight_block_10547_stack (x1 := x1) (R := R)) (midnight_block_10547_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) rdata σ (k + 12) (C + ((39) + (memExpansionCost aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.Midnight.Bytecode.decodes_code (t := 10547) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 32) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push2 (UInt256.ofNat 384) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := RD.genMload r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.add d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 10567) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push1 (UInt256.ofNat 68) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push2 (UInt256.ofNat 18342) d10.head (by evm_ov)
  have d11 := d10.next 3 rfl
  have r12 := r11.jump d11.head (Benchmarks.Midnight.Bytecode.jumpdest_code (t := 18342) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r12 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_10547_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10547) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 18342) (midnight_block_10547_stack (x1 := x1) (R := R)) (midnight_block_10547_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_10547 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_10567`. -/
def midnight_block_10567_stack {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((x1 + (UInt256.ofNat 228)) :: (UInt256.ofNat 10639) :: x1 :: R)

/-- Final memory for bytecode block summary `midnight_block_10567`. -/
def midnight_block_10567_memory {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} : ByteArray :=
  ((uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 196)).toNat 32)).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 164)).toNat 32)).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 132)).toNat 32)).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 100)).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32) ((memLoad (UInt256.ofNat 384) (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32)) + (UInt256.ofNat 96)).toNat 32) ((memLoad (UInt256.ofNat 384) ((uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 100)).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32) ((memLoad (UInt256.ofNat 384) (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32)) + (UInt256.ofNat 96)).toNat 32)) + (UInt256.ofNat 128)).toNat 32) ((memLoad (UInt256.ofNat 384) ((uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 132)).toNat 32)).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 100)).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32) ((memLoad (UInt256.ofNat 384) (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32)) + (UInt256.ofNat 96)).toNat 32) ((memLoad (UInt256.ofNat 384) ((uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 100)).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32) ((memLoad (UInt256.ofNat 384) (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32)) + (UInt256.ofNat 96)).toNat 32)) + (UInt256.ofNat 128)).toNat 32)) + (UInt256.ofNat 160)).toNat 32) ((memLoad (UInt256.ofNat 384) ((uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 164)).toNat 32)).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 132)).toNat 32)).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 100)).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32) ((memLoad (UInt256.ofNat 384) (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32)) + (UInt256.ofNat 96)).toNat 32) ((memLoad (UInt256.ofNat 384) ((uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 100)).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32) ((memLoad (UInt256.ofNat 384) (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32)) + (UInt256.ofNat 96)).toNat 32)) + (UInt256.ofNat 128)).toNat 32) ((memLoad (UInt256.ofNat 384) ((uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 132)).toNat 32)).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 100)).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32) ((memLoad (UInt256.ofNat 384) (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32)) + (UInt256.ofNat 96)).toNat 32) ((memLoad (UInt256.ofNat 384) ((uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 100)).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32) ((memLoad (UInt256.ofNat 384) (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32)) + (UInt256.ofNat 96)).toNat 32)) + (UInt256.ofNat 128)).toNat 32)) + (UInt256.ofNat 160)).toNat 32)) + (UInt256.ofNat 192)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 10567. -/
theorem midnight_block_10567 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10567) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 18342) (midnight_block_10567_stack (x1 := x1) (R := R)) (midnight_block_10567_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1)) (M (M (M (M (M (M (M (M (M (M aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32)) + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) ((uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 100)).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32) ((memLoad (UInt256.ofNat 384) (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32)) + (UInt256.ofNat 96)).toNat 32)) + (UInt256.ofNat 128)) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) ((uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 132)).toNat 32)).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 100)).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32) ((memLoad (UInt256.ofNat 384) (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32)) + (UInt256.ofNat 96)).toNat 32) ((memLoad (UInt256.ofNat 384) ((uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 100)).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32) ((memLoad (UInt256.ofNat 384) (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32)) + (UInt256.ofNat 96)).toNat 32)) + (UInt256.ofNat 128)).toNat 32)) + (UInt256.ofNat 160)) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) ((uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 164)).toNat 32)).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 132)).toNat 32)).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 100)).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32) ((memLoad (UInt256.ofNat 384) (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32)) + (UInt256.ofNat 96)).toNat 32) ((memLoad (UInt256.ofNat 384) ((uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 100)).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32) ((memLoad (UInt256.ofNat 384) (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32)) + (UInt256.ofNat 96)).toNat 32)) + (UInt256.ofNat 128)).toNat 32) ((memLoad (UInt256.ofNat 384) ((uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 132)).toNat 32)).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 100)).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32) ((memLoad (UInt256.ofNat 384) (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32)) + (UInt256.ofNat 96)).toNat 32) ((memLoad (UInt256.ofNat 384) ((uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 100)).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32) ((memLoad (UInt256.ofNat 384) (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32)) + (UInt256.ofNat 96)).toNat 32)) + (UInt256.ofNat 128)).toNat 32)) + (UInt256.ofNat 160)).toNat 32)) + (UInt256.ofNat 192)) (⟨32⟩ : UInt256)) rdata σ (k + 48) (C + ((147) + (memExpansionCost aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32)) + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32)) + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32)) + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) ((uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 100)).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32) ((memLoad (UInt256.ofNat 384) (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32)) + (UInt256.ofNat 96)).toNat 32)) + (UInt256.ofNat 128)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32)) + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) ((uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 100)).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32) ((memLoad (UInt256.ofNat 384) (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32)) + (UInt256.ofNat 96)).toNat 32)) + (UInt256.ofNat 128)) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32)) + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) ((uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 100)).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32) ((memLoad (UInt256.ofNat 384) (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32)) + (UInt256.ofNat 96)).toNat 32)) + (UInt256.ofNat 128)) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) ((uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 132)).toNat 32)).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 100)).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32) ((memLoad (UInt256.ofNat 384) (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32)) + (UInt256.ofNat 96)).toNat 32) ((memLoad (UInt256.ofNat 384) ((uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 100)).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32) ((memLoad (UInt256.ofNat 384) (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32)) + (UInt256.ofNat 96)).toNat 32)) + (UInt256.ofNat 128)).toNat 32)) + (UInt256.ofNat 160)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32)) + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) ((uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 100)).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32) ((memLoad (UInt256.ofNat 384) (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32)) + (UInt256.ofNat 96)).toNat 32)) + (UInt256.ofNat 128)) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) ((uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 132)).toNat 32)).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 100)).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32) ((memLoad (UInt256.ofNat 384) (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32)) + (UInt256.ofNat 96)).toNat 32) ((memLoad (UInt256.ofNat 384) ((uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 100)).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32) ((memLoad (UInt256.ofNat 384) (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32)) + (UInt256.ofNat 96)).toNat 32)) + (UInt256.ofNat 128)).toNat 32)) + (UInt256.ofNat 160)) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M (M aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32)) + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) ((uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 100)).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32) ((memLoad (UInt256.ofNat 384) (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32)) + (UInt256.ofNat 96)).toNat 32)) + (UInt256.ofNat 128)) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) ((uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 132)).toNat 32)).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 100)).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32) ((memLoad (UInt256.ofNat 384) (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32)) + (UInt256.ofNat 96)).toNat 32) ((memLoad (UInt256.ofNat 384) ((uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 100)).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32) ((memLoad (UInt256.ofNat 384) (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32)) + (UInt256.ofNat 96)).toNat 32)) + (UInt256.ofNat 128)).toNat 32)) + (UInt256.ofNat 160)) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) ((uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 164)).toNat 32)).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 132)).toNat 32)).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 100)).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32) ((memLoad (UInt256.ofNat 384) (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32)) + (UInt256.ofNat 96)).toNat 32) ((memLoad (UInt256.ofNat 384) ((uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 100)).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32) ((memLoad (UInt256.ofNat 384) (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32)) + (UInt256.ofNat 96)).toNat 32)) + (UInt256.ofNat 128)).toNat 32) ((memLoad (UInt256.ofNat 384) ((uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 132)).toNat 32)).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 100)).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32) ((memLoad (UInt256.ofNat 384) (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32)) + (UInt256.ofNat 96)).toNat 32) ((memLoad (UInt256.ofNat 384) ((uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 100)).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32) ((memLoad (UInt256.ofNat 384) (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 64)).toNat 32)) + (UInt256.ofNat 96)).toNat 32)) + (UInt256.ofNat 128)).toNat 32)) + (UInt256.ofNat 160)).toNat 32)) + (UInt256.ofNat 192)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.Midnight.Bytecode.decodes_code (t := 10567) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push2 (UInt256.ofNat 384) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := RD.genMload r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.add d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 100) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.dup2 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.add d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.calldataload d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (UInt256.ofNat 96) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.push2 (UInt256.ofNat 384) d11.head (by evm_ov)
  have d12 := d11.next 3 rfl
  have r13 := RD.genMload r12 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.add d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := RD.genMstore r14 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push1 (UInt256.ofNat 132) d15.head (by evm_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.dup2 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.add d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.calldataload d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.push1 (UInt256.ofNat 128) d19.head (by evm_ov)
  have d20 := d19.next 2 rfl
  have r21 := r20.push2 (UInt256.ofNat 384) d20.head (by evm_ov)
  have d21 := d20.next 3 rfl
  have r22 := RD.genMload r21 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.add d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := RD.genMstore r23 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.push1 (UInt256.ofNat 164) d24.head (by evm_ov)
  have d25 := d24.next 2 rfl
  have r26 := r25.dup2 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.add d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.calldataload d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.push1 (UInt256.ofNat 160) d28.head (by evm_ov)
  have d29 := d28.next 2 rfl
  have r30 := r29.push2 (UInt256.ofNat 384) d29.head (by evm_ov)
  have d30 := d29.next 3 rfl
  have r31 := RD.genMload r30 d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.add d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := RD.genMstore r32 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.push1 (UInt256.ofNat 196) d33.head (by evm_ov)
  have d34 := d33.next 2 rfl
  have r35 := r34.dup2 d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.add d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.calldataload d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.push1 (UInt256.ofNat 192) d37.head (by evm_ov)
  have d38 := d37.next 2 rfl
  have r39 := r38.push2 (UInt256.ofNat 384) d38.head (by evm_ov)
  have d39 := d38.next 3 rfl
  have r40 := RD.genMload r39 d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.add d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := RD.genMstore r41 d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.push2 (UInt256.ofNat 10639) d42.head (by evm_ov)
  have d43 := d42.next 3 rfl
  have r44 := r43.push1 (UInt256.ofNat 228) d43.head (by evm_ov)
  have d44 := d43.next 2 rfl
  have r45 := r44.dup3 d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := r45.add d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.push2 (UInt256.ofNat 18342) d46.head (by evm_ov)
  have d47 := d46.next 3 rfl
  have r48 := r47.jump d47.head (Benchmarks.Midnight.Bytecode.jumpdest_code (t := 18342) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r48 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_10567_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10567) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 18342) (midnight_block_10567_stack (x1 := x1) (R := R)) (midnight_block_10567_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_10567 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_10639_taken`. -/
def midnight_block_10639_taken_stack {ee : ExecutionEnv} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  (x1 :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 260)).toNat 32)) :: R)

/-- Final memory for bytecode block summary `midnight_block_10639_taken`. -/
def midnight_block_10639_taken_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 224)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 10639. -/
theorem midnight_block_10639_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.gt (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 260)).toNat 32)) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1))) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10639) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 6350) (midnight_block_10639_taken_stack (ee := ee) (x1 := x1) (R := R)) (midnight_block_10639_taken_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 224)) (⟨32⟩ : UInt256)) rdata σ (k + 20) (C + ((65) + (memExpansionCost aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 224)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.Midnight.Bytecode.decodes_code (t := 10639) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 224) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push2 (UInt256.ofNat 384) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := RD.genMload r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.add d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 260) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.dup2 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.add d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.calldataload d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.swap1 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 1) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.push1 (UInt256.ofNat 1) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.push1 (UInt256.ofNat 64) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.shl d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.sub d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.dup3 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.gt d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.push2 (UInt256.ofNat 6350) d18.head (by evm_ov)
  have d19 := d18.next 3 rfl
  have r20 := r19.jumpiT d19.head hcond (Benchmarks.Midnight.Bytecode.jumpdest_code (t := 6350) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r20 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_10639_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.gt (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 260)).toNat 32)) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1))) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10639) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 6350) (midnight_block_10639_taken_stack (ee := ee) (x1 := x1) (R := R)) (midnight_block_10639_taken_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_10639_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_10639_fallthrough`. -/
def midnight_block_10639_fallthrough_stack {ee : ExecutionEnv} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  (x1 :: (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 260)).toNat 32)) :: R)

/-- Final memory for bytecode block summary `midnight_block_10639_fallthrough`. -/
def midnight_block_10639_fallthrough_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 224)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 10639. -/
theorem midnight_block_10639_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.gt (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 260)).toNat 32)) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1))) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10639) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10669) (midnight_block_10639_fallthrough_stack (ee := ee) (x1 := x1) (R := R)) (midnight_block_10639_fallthrough_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 224)) (⟨32⟩ : UInt256)) rdata σ (k + 20) (C + ((65) + (memExpansionCost aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 224)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.Midnight.Bytecode.decodes_code (t := 10639) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 224) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push2 (UInt256.ofNat 384) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := RD.genMload r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.add d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 260) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.dup2 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.add d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.calldataload d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.swap1 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 1) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.push1 (UInt256.ofNat 1) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.push1 (UInt256.ofNat 64) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.shl d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.sub d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.dup3 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.gt d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.push2 (UInt256.ofNat 6350) d18.head (by evm_ov)
  have d19 := d18.next 3 rfl
  have r20 := r19.jumpiNT d19.head hcond (by evm_ov)
  exact RD.normalizeCounters r20 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_10639_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.gt (uInt256OfByteArray (ee.calldata.readBytes (x1 + (UInt256.ofNat 260)).toNat 32)) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1))) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10639) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10669) (midnight_block_10639_fallthrough_stack (ee := ee) (x1 := x1) (R := R)) (midnight_block_10639_fallthrough_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_10639_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_10669`. -/
def midnight_block_10669_stack {ee : ExecutionEnv} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  (((x0 + x1) + (UInt256.ofNat 4)) :: (UInt256.ofNat ee.calldata.size) :: (UInt256.ofNat 10687) :: x0 :: (UInt256.ofNat 452) :: R)

/-- Automatically generated RD summary for bytecode block at pc 10669. -/
theorem midnight_block_10669 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10669) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 19043) (midnight_block_10669_stack (ee := ee) (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 11) (C + ((37))) := by
  let r0 := h
  have d0 := (Benchmarks.Midnight.Bytecode.decodes_code (t := 10639) rfl).drop 20 10669 rfl
  have r1 := r0.push2 (UInt256.ofNat 10687) d0.head (by evm_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.push2 (UInt256.ofNat 452) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.swap3 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 4) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.calldatasize d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap2 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup5 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.add d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.add d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (UInt256.ofNat 19043) d9.head (by evm_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jump d10.head (Benchmarks.Midnight.Bytecode.jumpdest_code (t := 19043) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r11 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_10669_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10669) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 19043) (midnight_block_10669_stack (ee := ee) (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_10669 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_10687`. -/
def midnight_block_10687_stack {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((x1 + (UInt256.ofNat 292)) :: (UInt256.ofNat 10709) :: x1 :: R)

/-- Final memory for bytecode block summary `midnight_block_10687`. -/
def midnight_block_10687_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 256)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 10687. -/
theorem midnight_block_10687 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10687) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 18342) (midnight_block_10687_stack (x1 := x1) (R := R)) (midnight_block_10687_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 256)) (⟨32⟩ : UInt256)) rdata σ (k + 12) (C + ((39) + (memExpansionCost aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 256)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.Midnight.Bytecode.decodes_code (t := 10687) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 256) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push2 (UInt256.ofNat 384) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := RD.genMload r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.add d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 10709) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 292) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push2 (UInt256.ofNat 18342) d10.head (by evm_ov)
  have d11 := d10.next 3 rfl
  have r12 := r11.jump d11.head (Benchmarks.Midnight.Bytecode.jumpdest_code (t := 18342) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r12 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_10687_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10687) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 18342) (midnight_block_10687_stack (x1 := x1) (R := R)) (midnight_block_10687_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_10687 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_10709`. -/
def midnight_block_10709_stack {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((x1 + (UInt256.ofNat 324)) :: (UInt256.ofNat 10731) :: x1 :: R)

/-- Final memory for bytecode block summary `midnight_block_10709`. -/
def midnight_block_10709_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 288)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 10709. -/
theorem midnight_block_10709 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10709) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 18342) (midnight_block_10709_stack (x1 := x1) (R := R)) (midnight_block_10709_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 288)) (⟨32⟩ : UInt256)) rdata σ (k + 12) (C + ((39) + (memExpansionCost aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 288)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.Midnight.Bytecode.decodes_code (t := 10709) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 288) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push2 (UInt256.ofNat 384) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := RD.genMload r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.add d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 10731) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 324) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push2 (UInt256.ofNat 18342) d10.head (by evm_ov)
  have d11 := d10.next 3 rfl
  have r12 := r11.jump d11.head (Benchmarks.Midnight.Bytecode.jumpdest_code (t := 18342) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r12 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_10709_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10709) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 18342) (midnight_block_10709_stack (x1 := x1) (R := R)) (midnight_block_10709_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_10709 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_10731`. -/
def midnight_block_10731_stack {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((x1 + (UInt256.ofNat 356)) :: (UInt256.ofNat 10753) :: x1 :: R)

/-- Final memory for bytecode block summary `midnight_block_10731`. -/
def midnight_block_10731_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 320)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 10731. -/
theorem midnight_block_10731 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10731) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 19003) (midnight_block_10731_stack (x1 := x1) (R := R)) (midnight_block_10731_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 320)) (⟨32⟩ : UInt256)) rdata σ (k + 12) (C + ((39) + (memExpansionCost aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 320)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.Midnight.Bytecode.decodes_code (t := 10731) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 320) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push2 (UInt256.ofNat 384) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := RD.genMload r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.add d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 10753) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 356) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push2 (UInt256.ofNat 19003) d10.head (by evm_ov)
  have d11 := d10.next 3 rfl
  have r12 := r11.jump d11.head (Benchmarks.Midnight.Bytecode.jumpdest_code (t := 19003) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r12 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_10731_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10731) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 19003) (midnight_block_10731_stack (x1 := x1) (R := R)) (midnight_block_10731_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_10731 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_10753`. -/
def midnight_block_10753_stack {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((x1 + (UInt256.ofNat 388)) :: (UInt256.ofNat 10775) :: x1 :: R)

/-- Final memory for bytecode block summary `midnight_block_10753`. -/
def midnight_block_10753_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 352)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 10753. -/
theorem midnight_block_10753 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10753) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 19113) (midnight_block_10753_stack (x1 := x1) (R := R)) (midnight_block_10753_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 352)) (⟨32⟩ : UInt256)) rdata σ (k + 12) (C + ((39) + (memExpansionCost aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 352)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.Midnight.Bytecode.decodes_code (t := 10753) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 352) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push2 (UInt256.ofNat 384) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := RD.genMload r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.add d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 10775) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 388) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push2 (UInt256.ofNat 19113) d10.head (by evm_ov)
  have d11 := d10.next 3 rfl
  have r12 := r11.jump d11.head (Benchmarks.Midnight.Bytecode.jumpdest_code (t := 19113) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r12 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_10753_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10753) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 19113) (midnight_block_10753_stack (x1 := x1) (R := R)) (midnight_block_10753_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_10753 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_10775`. -/
def midnight_block_10775_stack {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((x1 + (UInt256.ofNat 420)) :: (UInt256.ofNat 10795) :: x1 :: R)

/-- Final memory for bytecode block summary `midnight_block_10775`. -/
def midnight_block_10775_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 384)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 10775. -/
theorem midnight_block_10775 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10775) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 19113) (midnight_block_10775_stack (x1 := x1) (R := R)) (midnight_block_10775_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 384)) (⟨32⟩ : UInt256)) rdata σ (k + 12) (C + ((39) + (memExpansionCost aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 384)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.Midnight.Bytecode.decodes_code (t := 10775) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 384) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := RD.genMload r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.add d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 10795) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.push2 (UInt256.ofNat 420) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push2 (UInt256.ofNat 19113) d10.head (by evm_ov)
  have d11 := d10.next 3 rfl
  have r12 := r11.jump d11.head (Benchmarks.Midnight.Bytecode.jumpdest_code (t := 19113) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r12 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_10775_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10775) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 19113) (midnight_block_10775_stack (x1 := x1) (R := R)) (midnight_block_10775_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_10775 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_10795_taken`. -/
def midnight_block_10795_taken_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 36).toNat 32)) :: R)

/-- Final memory for bytecode block summary `midnight_block_10795_taken`. -/
def midnight_block_10795_taken_memory {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} : ByteArray :=
  ((uInt256OfByteArray (ee.calldata.readBytes (x1 + x2).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 416)).toNat 32) ((memLoad (UInt256.ofNat 384) (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 416)).toNat 32)) + (UInt256.ofNat 448)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 10795. -/
theorem midnight_block_10795_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.gt (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 36).toNat 32)) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1))) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10795) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 6350) (midnight_block_10795_taken_stack (ee := ee) (R := R)) (midnight_block_10795_taken_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2)) (M (M (M (M aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 416)) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 416)).toNat 32)) + (UInt256.ofNat 448)) (⟨32⟩ : UInt256)) rdata σ (k + 24) (C + ((77) + (memExpansionCost aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 416)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 416)) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 416)) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 416)).toNat 32)) + (UInt256.ofNat 448)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.Midnight.Bytecode.decodes_code (t := 10795) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 416) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push2 (UInt256.ofNat 384) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := RD.genMload r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.add d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.add d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.calldataload d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (UInt256.ofNat 448) d8.head (by evm_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.push2 (UInt256.ofNat 384) d9.head (by evm_ov)
  have d10 := d9.next 3 rfl
  have r11 := RD.genMload r10 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.add d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := RD.genMstore r12 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (UInt256.ofNat 36) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.calldataload d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push1 (UInt256.ofNat 1) d15.head (by evm_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.push1 (UInt256.ofNat 1) d16.head (by evm_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.push1 (UInt256.ofNat 64) d17.head (by evm_ov)
  have d18 := d17.next 2 rfl
  have r19 := r18.shl d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.sub d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.dup2 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.gt d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.push2 (UInt256.ofNat 6350) d22.head (by evm_ov)
  have d23 := d22.next 3 rfl
  have r24 := r23.jumpiT d23.head hcond (Benchmarks.Midnight.Bytecode.jumpdest_code (t := 6350) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r24 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_10795_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.gt (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 36).toNat 32)) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1))) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10795) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 6350) (midnight_block_10795_taken_stack (ee := ee) (R := R)) (midnight_block_10795_taken_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_10795_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_10795_fallthrough`. -/
def midnight_block_10795_fallthrough_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 36).toNat 32)) :: R)

/-- Final memory for bytecode block summary `midnight_block_10795_fallthrough`. -/
def midnight_block_10795_fallthrough_memory {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} : ByteArray :=
  ((uInt256OfByteArray (ee.calldata.readBytes (x1 + x2).toNat 32)).toByteArray.write 0 (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 416)).toNat 32) ((memLoad (UInt256.ofNat 384) (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 416)).toNat 32)) + (UInt256.ofNat 448)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 10795. -/
theorem midnight_block_10795_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.gt (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 36).toNat 32)) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1))) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10795) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10833) (midnight_block_10795_fallthrough_stack (ee := ee) (R := R)) (midnight_block_10795_fallthrough_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2)) (M (M (M (M aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 416)) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 416)).toNat 32)) + (UInt256.ofNat 448)) (⟨32⟩ : UInt256)) rdata σ (k + 24) (C + ((77) + (memExpansionCost aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 416)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 416)) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 416)) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 384) (x0.toByteArray.write 0 mem ((memLoad (UInt256.ofNat 384) mem) + (UInt256.ofNat 416)).toNat 32)) + (UInt256.ofNat 448)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.Midnight.Bytecode.decodes_code (t := 10795) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 416) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push2 (UInt256.ofNat 384) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := RD.genMload r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.add d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.add d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.calldataload d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (UInt256.ofNat 448) d8.head (by evm_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.push2 (UInt256.ofNat 384) d9.head (by evm_ov)
  have d10 := d9.next 3 rfl
  have r11 := RD.genMload r10 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.add d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := RD.genMstore r12 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (UInt256.ofNat 36) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.calldataload d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push1 (UInt256.ofNat 1) d15.head (by evm_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.push1 (UInt256.ofNat 1) d16.head (by evm_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.push1 (UInt256.ofNat 64) d17.head (by evm_ov)
  have d18 := d17.next 2 rfl
  have r19 := r18.shl d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.sub d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.dup2 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.gt d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.push2 (UInt256.ofNat 6350) d22.head (by evm_ov)
  have d23 := d22.next 3 rfl
  have r24 := r23.jumpiNT d23.head hcond (by evm_ov)
  exact RD.normalizeCounters r24 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_10795_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.gt (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 36).toNat 32)) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1))) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10795) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10833) (midnight_block_10795_fallthrough_stack (ee := ee) (R := R)) (midnight_block_10795_fallthrough_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_10795_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_10833`. -/
def midnight_block_10833_stack {ee : ExecutionEnv} {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  (((UInt256.ofNat 4) + x0) :: (UInt256.ofNat ee.calldata.size) :: (UInt256.ofNat 10846) :: R)

/-- Automatically generated RD summary for bytecode block at pc 10833. -/
theorem midnight_block_10833 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10833) (x0 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 19043) (midnight_block_10833_stack (ee := ee) (x0 := x0) (R := R)) mem aw rdata σ (k + 8) (C + ((28))) := by
  let r0 := h
  have d0 := (Benchmarks.Midnight.Bytecode.decodes_code (t := 10795) rfl).drop 24 10833 rfl
  have r1 := r0.push2 (UInt256.ofNat 10846) d0.head (by evm_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.swap1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.calldatasize d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 4) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.add d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 19043) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jump d7.head (Benchmarks.Midnight.Bytecode.jumpdest_code (t := 19043) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_10833_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10833) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 19043) (midnight_block_10833_stack (ee := ee) (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_10833 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_10846`. -/
def midnight_block_10846_stack {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 10854) :: R)

/-- Automatically generated RD summary for bytecode block at pc 10846. -/
theorem midnight_block_10846 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10846) R mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 18298) (midnight_block_10846_stack (R := R)) mem aw rdata σ (k + 4) (C + ((15))) := by
  let r0 := h
  have d0 := Benchmarks.Midnight.Bytecode.decodes_code (t := 10846) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 10854) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push2 (UInt256.ofNat 18298) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.jump d3.head (Benchmarks.Midnight.Bytecode.jumpdest_code (t := 18298) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r4 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_10846_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 10846) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 18298) (midnight_block_10846_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_10846 hstack h)
  exact ⟨_, k', C', h'⟩

end midnightBlocks
