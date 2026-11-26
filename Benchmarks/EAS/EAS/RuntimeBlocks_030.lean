import Reasoning.Reach
import Reasoning.Immutables
import Benchmarks.EAS.EAS.ImmutableCode
import Benchmarks.EAS.EAS.Bytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace easBlocks

open Reasoning.Immutables
set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `eas_block_7853`. -/
def eas_block_7853_stack {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {x8 : UInt256} {R : List UInt256} : List UInt256 :=
  (x5 :: x6 :: x7 :: x8 :: (UInt256.ofNat 1) :: (UInt256.ofNat 7871) :: R)

/-- Automatically generated RD summary for bytecode block at pc 7853. -/
theorem eas_block_7853 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 7853) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 14435) (eas_block_7853_stack (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (R := R)) mem aw rdata σ (k + 13) (C + ((39))) := by
  let r0 := h
  have d0 := (Benchmarks.EAS.EAS.Bytecode.decodes_code immWords (t := 7845) rfl).drop 6 7853 rfl
  have r1 := r0.pop d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap2 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 7871) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.swap4 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.swap2 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (UInt256.ofNat 1) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.swap4 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push2 (UInt256.ofNat 14435) d11.head (by evm_ov)
  have d12 := d11.next 3 rfl
  have r13 := r12.jump d12.head (Benchmarks.EAS.EAS.Bytecode.jumpdest_code immWords (t := 14435) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r13 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem eas_block_7853_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 7853) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 14435) (eas_block_7853_stack (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (eas_block_7853 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `eas_block_7871`. -/
def eas_block_7871_stack {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  (x1 :: R)

/-- Final memory for bytecode block summary `eas_block_7871`. -/
def eas_block_7871_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem x1.toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 7871. -/
theorem eas_block_7871 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) 0).contains x2 = true)
    (h : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 7871) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 x2 (eas_block_7871_stack (x1 := x1) (R := R)) (eas_block_7871_memory (mem := mem) (x0 := x0) (x1 := x1)) (M aw x1 (⟨32⟩ : UInt256)) rdata σ (k + 5) (C + ((18) + (memExpansionCost aw x1 (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.EAS.EAS.Bytecode.decodes_code immWords (t := 7871) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.jump d4.head hvalid (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem eas_block_7871_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) 0).contains x2 = true)
    (h : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 7871) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 x2 (eas_block_7871_stack (x1 := x1) (R := R)) (eas_block_7871_memory (mem := mem) (x0 := x0) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (eas_block_7871 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `eas_block_7876`. -/
def eas_block_7876_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {x8 : UInt256} {x9 : UInt256} {x10 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: x4 :: (UInt256.ofNat 7897) :: x8 :: x10 :: x0 :: x7 :: x9 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R)

/-- Automatically generated RD summary for bytecode block at pc 7876. -/
theorem eas_block_7876 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt256} {R : List UInt256}
    (hstack : R.length + 15 ≤ 1024)
    (h : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 7876) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 5725) (eas_block_7876_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (R := R)) mem aw rdata σ (k + 17) (C + ((54))) := by
  let r0 := h
  have d0 := Benchmarks.EAS.EAS.Bytecode.decodes_code immWords (t := 7876) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap6 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap10 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.swap9 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap4 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.swap8 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (UInt256.ofNat 7897) d9.head (by evm_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.dup10 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.swap10 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.swap6 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.swap10 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push2 (UInt256.ofNat 5725) d15.head (by evm_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.jump d16.head (Benchmarks.EAS.EAS.Bytecode.jumpdest_code immWords (t := 5725) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r17 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem eas_block_7876_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt256} {R : List UInt256}
    (hstack : R.length + 15 ≤ 1024)
    (h : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 7876) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 5725) (eas_block_7876_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (eas_block_7876 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `eas_block_7897_taken`. -/
def eas_block_7897_taken_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {x8 : UInt256} {x9 : UInt256} {x10 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.land (memLoad ((memLoad x0 mem) + (UInt256.ofNat 32)) mem) (UInt256.ofNat 18446744073709551615)) :: (UInt256.isZero (UInt256.isZero (UInt256.land (memLoad ((memLoad x0 mem) + (UInt256.ofNat 32)) mem) (UInt256.ofNat 18446744073709551615)))) :: x7 :: x10 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: ((memLoad x0 mem) + (UInt256.ofNat 32)) :: x8 :: x9 :: (memLoad x0 mem) :: R)

/-- Automatically generated RD summary for bytecode block at pc 7897. -/
theorem eas_block_7897_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt256} {R : List UInt256}
    (hstack : R.length + 16 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.isZero (UInt256.land (memLoad ((memLoad x0 mem) + (UInt256.ofNat 32)) mem) (UInt256.ofNat 18446744073709551615)))) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 7897) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 9744) (eas_block_7897_taken_stack (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (R := R)) mem (M (M aw x0 (⟨32⟩ : UInt256)) ((memLoad x0 mem) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) rdata σ (k + 18) (C + ((59) + (memExpansionCost aw x0 (⟨32⟩ : UInt256)) + (memExpansionCost (M aw x0 (⟨32⟩ : UInt256)) ((memLoad x0 mem) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.EAS.EAS.Bytecode.decodes_code immWords (t := 7897) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := RD.genMload r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap10 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 32) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.dup12 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.add d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.swap8 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.pushConst (UInt256.ofNat 18446744073709551615) (width := 8) (op := .PUSH8) (by decide) d7.head (by evm_ov)
  have d8 := d7.next (Nat.succ 8) rfl
  have r9 := r8.dup10 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := RD.genMload r9 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.and d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup1 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.iszero d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.iszero d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.swap1 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.dup2 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push2 (UInt256.ofNat 9744) d16.head (by evm_ov)
  have d17 := d16.next 3 rfl
  have r18 := r17.jumpiT d17.head hcond (Benchmarks.EAS.EAS.Bytecode.jumpdest_code immWords (t := 9744) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r18 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem eas_block_7897_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt256} {R : List UInt256}
    (hstack : R.length + 16 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.isZero (UInt256.land (memLoad ((memLoad x0 mem) + (UInt256.ofNat 32)) mem) (UInt256.ofNat 18446744073709551615)))) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 7897) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 9744) (eas_block_7897_taken_stack (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (eas_block_7897_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `eas_block_7897_fallthrough`. -/
def eas_block_7897_fallthrough_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {x8 : UInt256} {x9 : UInt256} {x10 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.land (memLoad ((memLoad x0 mem) + (UInt256.ofNat 32)) mem) (UInt256.ofNat 18446744073709551615)) :: (UInt256.isZero (UInt256.isZero (UInt256.land (memLoad ((memLoad x0 mem) + (UInt256.ofNat 32)) mem) (UInt256.ofNat 18446744073709551615)))) :: x7 :: x10 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: ((memLoad x0 mem) + (UInt256.ofNat 32)) :: x8 :: x9 :: (memLoad x0 mem) :: R)

/-- Automatically generated RD summary for bytecode block at pc 7897. -/
theorem eas_block_7897_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt256} {R : List UInt256}
    (hstack : R.length + 16 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.isZero (UInt256.land (memLoad ((memLoad x0 mem) + (UInt256.ofNat 32)) mem) (UInt256.ofNat 18446744073709551615)))) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 7897) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 7926) (eas_block_7897_fallthrough_stack (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (R := R)) mem (M (M aw x0 (⟨32⟩ : UInt256)) ((memLoad x0 mem) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) rdata σ (k + 18) (C + ((59) + (memExpansionCost aw x0 (⟨32⟩ : UInt256)) + (memExpansionCost (M aw x0 (⟨32⟩ : UInt256)) ((memLoad x0 mem) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.EAS.EAS.Bytecode.decodes_code immWords (t := 7897) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := RD.genMload r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap10 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 32) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.dup12 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.add d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.swap8 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.pushConst (UInt256.ofNat 18446744073709551615) (width := 8) (op := .PUSH8) (by decide) d7.head (by evm_ov)
  have d8 := d7.next (Nat.succ 8) rfl
  have r9 := r8.dup10 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := RD.genMload r9 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.and d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup1 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.iszero d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.iszero d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.swap1 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.dup2 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push2 (UInt256.ofNat 9744) d16.head (by evm_ov)
  have d17 := d16.next 3 rfl
  have r18 := r17.jumpiNT d17.head hcond (by evm_ov)
  exact RD.normalizeCounters r18 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem eas_block_7897_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt256} {R : List UInt256}
    (hstack : R.length + 16 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.isZero (UInt256.land (memLoad ((memLoad x0 mem) + (UInt256.ofNat 32)) mem) (UInt256.ofNat 18446744073709551615)))) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 7897) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 7926) (eas_block_7897_fallthrough_stack (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (eas_block_7897_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `eas_block_7926_taken`. -/
def eas_block_7926_taken_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 7926. -/
theorem eas_block_7926_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : x1 ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 7926) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 9702) (eas_block_7926_taken_stack (R := R)) mem aw rdata σ (k + 4) (C + ((16))) := by
  let r0 := h
  have d0 := Benchmarks.EAS.EAS.Bytecode.decodes_code immWords (t := 7926) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 9702) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.jumpiT d3.head hcond (Benchmarks.EAS.EAS.Bytecode.jumpdest_code immWords (t := 9702) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r4 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem eas_block_7926_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : x1 ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 7926) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 9702) (eas_block_7926_taken_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (eas_block_7926_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `eas_block_7926_fallthrough`. -/
def eas_block_7926_fallthrough_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 7926. -/
theorem eas_block_7926_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : x1 = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 7926) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 7932) (eas_block_7926_fallthrough_stack (R := R)) mem aw rdata σ (k + 4) (C + ((16))) := by
  let r0 := h
  have d0 := Benchmarks.EAS.EAS.Bytecode.decodes_code immWords (t := 7926) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 9702) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.jumpiNT d3.head hcond (by evm_ov)
  exact RD.normalizeCounters r4 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem eas_block_7926_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : x1 = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 7926) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 7932) (eas_block_7926_fallthrough_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (eas_block_7926_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `eas_block_7932_taken`. -/
def eas_block_7932_taken_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.isZero (memLoad (x1 + (UInt256.ofNat 64)) mem)) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 7932. -/
theorem eas_block_7932_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.isZero (memLoad (x1 + (UInt256.ofNat 64)) mem)) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 7932) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 9689) (eas_block_7932_taken_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) mem (M aw (x1 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) rdata σ (k + 8) (C + ((31) + (memExpansionCost aw (x1 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Benchmarks.EAS.EAS.Bytecode.decodes_code immWords (t := 7926) rfl).drop 4 7932 rfl
  have r1 := r0.push1 (UInt256.ofNat 64) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.dup3 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.add d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := RD.genMload r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.iszero d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 9689) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiT d7.head hcond (Benchmarks.EAS.EAS.Bytecode.jumpdest_code immWords (t := 9689) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem eas_block_7932_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.isZero (memLoad (x1 + (UInt256.ofNat 64)) mem)) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 7932) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 9689) (eas_block_7932_taken_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (eas_block_7932_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `eas_block_7932_fallthrough`. -/
def eas_block_7932_fallthrough_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.isZero (memLoad (x1 + (UInt256.ofNat 64)) mem)) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 7932. -/
theorem eas_block_7932_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.isZero (memLoad (x1 + (UInt256.ofNat 64)) mem)) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 7932) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 7943) (eas_block_7932_fallthrough_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) mem (M aw (x1 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) rdata σ (k + 8) (C + ((31) + (memExpansionCost aw (x1 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Benchmarks.EAS.EAS.Bytecode.decodes_code immWords (t := 7926) rfl).drop 4 7932 rfl
  have r1 := r0.push1 (UInt256.ofNat 64) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.dup3 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.add d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := RD.genMload r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.iszero d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 9689) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiNT d7.head hcond (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem eas_block_7932_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.isZero (memLoad (x1 + (UInt256.ofNat 64)) mem)) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 7932) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 7943) (eas_block_7932_fallthrough_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (eas_block_7932_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `eas_block_7943_taken`. -/
def eas_block_7943_taken_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 7943. -/
theorem eas_block_7943_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : x0 ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 7943) (x0 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 9647) (eas_block_7943_taken_stack (R := R)) mem aw rdata σ (k + 3) (C + ((14))) := by
  let r0 := h
  have d0 := Benchmarks.EAS.EAS.Bytecode.decodes_code immWords (t := 7943) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 9647) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiT d2.head hcond (Benchmarks.EAS.EAS.Bytecode.jumpdest_code immWords (t := 9647) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem eas_block_7943_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : x0 ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 7943) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 9647) (eas_block_7943_taken_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (eas_block_7943_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `eas_block_7943_fallthrough`. -/
def eas_block_7943_fallthrough_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 7943. -/
theorem eas_block_7943_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : x0 = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 7943) (x0 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 7948) (eas_block_7943_fallthrough_stack (R := R)) mem aw rdata σ (k + 3) (C + ((14))) := by
  let r0 := h
  have d0 := Benchmarks.EAS.EAS.Bytecode.decodes_code immWords (t := 7943) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 9647) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiNT d2.head hcond (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem eas_block_7943_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : x0 = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 7943) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 7948) (eas_block_7943_fallthrough_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (eas_block_7943_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `eas_block_7948`. -/
def eas_block_7948_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {x8 : UInt256} {x9 : UInt256} {x10 : UInt256} {x11 : UInt256} {R : List UInt256} : List UInt256 :=
  ((memLoad (UInt256.ofNat 64) mem) :: (UInt256.ofNat 8020) :: (memLoad (UInt256.ofNat 64) mem) :: x9 :: (UInt256.land (UInt256.ofNat 18446744073709551615) (memLoad x8 mem)) :: (memLoad (x11 + (UInt256.ofNat 96)) mem) :: (UInt256.land (UInt256.ofNat 1461501637330902918203684832716283019655932542975) (memLoad x11 mem)) :: (UInt256.isZero (UInt256.isZero (memLoad (x11 + (UInt256.ofNat 64)) mem))) :: (memLoad ((UInt256.ofNat 128) + x11) mem) :: x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: (memLoad (UInt256.ofNat 64) mem) :: x9 :: x10 :: x11 :: R)

/-- Automatically generated RD summary for bytecode block at pc 7948. -/
theorem eas_block_7948 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : UInt256} {R : List UInt256}
    (hstack : R.length + 22 ≤ 1024)
    (h : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 7948) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 4854) (eas_block_7948_stack (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (x11 := x11) (R := R)) mem (M (M (M (M (M (M aw (x11 + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) x8 (⟨32⟩ : UInt256)) x11 (⟨32⟩ : UInt256)) (x11 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 128) + x11) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata σ (k + 36) (C + ((113) + (memExpansionCost aw (x11 + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (x11 + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) x8 (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (x11 + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) x8 (⟨32⟩ : UInt256)) x11 (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw (x11 + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) x8 (⟨32⟩ : UInt256)) x11 (⟨32⟩ : UInt256)) (x11 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M aw (x11 + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) x8 (⟨32⟩ : UInt256)) x11 (⟨32⟩ : UInt256)) (x11 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 128) + x11) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw (x11 + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) x8 (⟨32⟩ : UInt256)) x11 (⟨32⟩ : UInt256)) (x11 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 128) + x11) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Benchmarks.EAS.EAS.Bytecode.decodes_code immWords (t := 7943) rfl).drop 3 7948 rfl
  have r1 := r0.dup10 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap9 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup13 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 96) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.dup2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.add d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := RD.genMload r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap2 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := RD.genMload r8 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.pushConst (UInt256.ofNat 18446744073709551615) (width := 8) (op := .PUSH8) (by decide) d9.head (by evm_ov)
  have d10 := d9.next (Nat.succ 8) rfl
  have r11 := r10.and d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.swap2 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.dup2 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := RD.genMload r13 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d14.head (by evm_ov)
  have d15 := d14.next 21 rfl
  have r16 := r15.and d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.swap1 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.push1 (UInt256.ofNat 64) d17.head (by evm_ov)
  have d18 := d17.next 2 rfl
  have r19 := r18.dup4 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.add d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := RD.genMload r20 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.iszero d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.iszero d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.swap3 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.push1 (UInt256.ofNat 128) d24.head (by evm_ov)
  have d25 := d24.next 2 rfl
  have r26 := r25.add d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := RD.genMload r26 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.swap4 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.push1 (UInt256.ofNat 64) d28.head (by evm_ov)
  have d29 := d28.next 2 rfl
  have r30 := RD.genMload r29 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.swap14 d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.dup15 d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.push2 (UInt256.ofNat 8020) d32.head (by evm_ov)
  have d33 := d32.next 3 rfl
  have r34 := r33.dup2 d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.push2 (UInt256.ofNat 4854) d34.head (by evm_ov)
  have d35 := d34.next 3 rfl
  have r36 := r35.jump d35.head (Benchmarks.EAS.EAS.Bytecode.jumpdest_code immWords (t := 4854) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r36 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem eas_block_7948_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : UInt256} {R : List UInt256}
    (hstack : R.length + 22 ≤ 1024)
    (h : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 7948) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 4854) (eas_block_7948_stack (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (x11 := x11) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (eas_block_7948 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `eas_block_8020`. -/
def eas_block_8020_stack {x7 : UInt256} {x8 : UInt256} {x9 : UInt256} {x10 : UInt256} {x11 : UInt256} {x12 : UInt256} {x13 : UInt256} {x14 : UInt256} {x15 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 0) :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: x14 :: x15 :: R)

/-- Final memory for bytecode block summary `eas_block_8020`. -/
def eas_block_8020_memory {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x14 : UInt256} {x15 : UInt256} : ByteArray :=
  (x6.toByteArray.write 0 (x5.toByteArray.write 0 ((UInt256.land x14 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)).toByteArray.write 0 (x4.toByteArray.write 0 (x3.toByteArray.write 0 ((UInt256.ofNat 0).toByteArray.write 0 (x2.toByteArray.write 0 ((UInt256.land (UInt256.ofNat 18446744073709551615) (UInt256.ofNat ee.header.timestamp)).toByteArray.write 0 (x1.toByteArray.write 0 ((UInt256.ofNat 0).toByteArray.write 0 mem x0.toNat 32) ((UInt256.ofNat 32) + x0).toNat 32) (x15 + (UInt256.ofNat 64)).toNat 32) ((UInt256.ofNat 96) + x15).toNat 32) (x15 + (UInt256.ofNat 128)).toNat 32) (x15 + (UInt256.ofNat 160)).toNat 32) (x15 + (UInt256.ofNat 192)).toNat 32) (x15 + (UInt256.ofNat 224)).toNat 32) (x15 + (UInt256.ofNat 256)).toNat 32) (x15 + (UInt256.ofNat 288)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8020. -/
theorem eas_block_8020 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : UInt256} {R : List UInt256}
    (hstack : R.length + 18 ≤ 1024)
    (h : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 8020) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: x14 :: x15 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 8110) (eas_block_8020_stack (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (x11 := x11) (x12 := x12) (x13 := x13) (x14 := x14) (x15 := x15) (R := R)) (eas_block_8020_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x14 := x14) (x15 := x15)) (M (M (M (M (M (M (M (M (M (M aw x0 (⟨32⟩ : UInt256)) ((UInt256.ofNat 32) + x0) (⟨32⟩ : UInt256)) (x15 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 96) + x15) (⟨32⟩ : UInt256)) (x15 + (UInt256.ofNat 128)) (⟨32⟩ : UInt256)) (x15 + (UInt256.ofNat 160)) (⟨32⟩ : UInt256)) (x15 + (UInt256.ofNat 192)) (⟨32⟩ : UInt256)) (x15 + (UInt256.ofNat 224)) (⟨32⟩ : UInt256)) (x15 + (UInt256.ofNat 256)) (⟨32⟩ : UInt256)) (x15 + (UInt256.ofNat 288)) (⟨32⟩ : UInt256)) rdata σ (k + 48) (C + ((141) + (memExpansionCost aw x0 (⟨32⟩ : UInt256)) + (memExpansionCost (M aw x0 (⟨32⟩ : UInt256)) ((UInt256.ofNat 32) + x0) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw x0 (⟨32⟩ : UInt256)) ((UInt256.ofNat 32) + x0) (⟨32⟩ : UInt256)) (x15 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw x0 (⟨32⟩ : UInt256)) ((UInt256.ofNat 32) + x0) (⟨32⟩ : UInt256)) (x15 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 96) + x15) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M aw x0 (⟨32⟩ : UInt256)) ((UInt256.ofNat 32) + x0) (⟨32⟩ : UInt256)) (x15 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 96) + x15) (⟨32⟩ : UInt256)) (x15 + (UInt256.ofNat 128)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw x0 (⟨32⟩ : UInt256)) ((UInt256.ofNat 32) + x0) (⟨32⟩ : UInt256)) (x15 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 96) + x15) (⟨32⟩ : UInt256)) (x15 + (UInt256.ofNat 128)) (⟨32⟩ : UInt256)) (x15 + (UInt256.ofNat 160)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M aw x0 (⟨32⟩ : UInt256)) ((UInt256.ofNat 32) + x0) (⟨32⟩ : UInt256)) (x15 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 96) + x15) (⟨32⟩ : UInt256)) (x15 + (UInt256.ofNat 128)) (⟨32⟩ : UInt256)) (x15 + (UInt256.ofNat 160)) (⟨32⟩ : UInt256)) (x15 + (UInt256.ofNat 192)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M aw x0 (⟨32⟩ : UInt256)) ((UInt256.ofNat 32) + x0) (⟨32⟩ : UInt256)) (x15 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 96) + x15) (⟨32⟩ : UInt256)) (x15 + (UInt256.ofNat 128)) (⟨32⟩ : UInt256)) (x15 + (UInt256.ofNat 160)) (⟨32⟩ : UInt256)) (x15 + (UInt256.ofNat 192)) (⟨32⟩ : UInt256)) (x15 + (UInt256.ofNat 224)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M aw x0 (⟨32⟩ : UInt256)) ((UInt256.ofNat 32) + x0) (⟨32⟩ : UInt256)) (x15 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 96) + x15) (⟨32⟩ : UInt256)) (x15 + (UInt256.ofNat 128)) (⟨32⟩ : UInt256)) (x15 + (UInt256.ofNat 160)) (⟨32⟩ : UInt256)) (x15 + (UInt256.ofNat 192)) (⟨32⟩ : UInt256)) (x15 + (UInt256.ofNat 224)) (⟨32⟩ : UInt256)) (x15 + (UInt256.ofNat 256)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M (M aw x0 (⟨32⟩ : UInt256)) ((UInt256.ofNat 32) + x0) (⟨32⟩ : UInt256)) (x15 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 96) + x15) (⟨32⟩ : UInt256)) (x15 + (UInt256.ofNat 128)) (⟨32⟩ : UInt256)) (x15 + (UInt256.ofNat 160)) (⟨32⟩ : UInt256)) (x15 + (UInt256.ofNat 192)) (⟨32⟩ : UInt256)) (x15 + (UInt256.ofNat 224)) (⟨32⟩ : UInt256)) (x15 + (UInt256.ofNat 256)) (⟨32⟩ : UInt256)) (x15 + (UInt256.ofNat 288)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.EAS.EAS.Bytecode.decodes_code immWords (t := 8020) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 0) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := RD.genMstore r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 32) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.add d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := RD.genMstore r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup14 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.timestamp d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.pushConst (UInt256.ofNat 18446744073709551615) (width := 8) (op := .PUSH8) (by decide) d9.head (by evm_ov)
  have d10 := d9.next (Nat.succ 8) rfl
  have r11 := r10.and d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 64) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.dup3 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.add d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := RD.genMstore r14 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push1 (UInt256.ofNat 96) d15.head (by evm_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.add d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := RD.genMstore r17 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.push1 (UInt256.ofNat 128) d18.head (by evm_ov)
  have d19 := d18.next 2 rfl
  have r20 := r19.dup14 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.add d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.push1 (UInt256.ofNat 0) d21.head (by evm_ov)
  have d22 := d21.next 2 rfl
  have r23 := r22.swap1 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := RD.genMstore r23 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.push1 (UInt256.ofNat 160) d24.head (by evm_ov)
  have d25 := d24.next 2 rfl
  have r26 := r25.dup14 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.add d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := RD.genMstore r27 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.push1 (UInt256.ofNat 192) d28.head (by evm_ov)
  have d29 := d28.next 2 rfl
  have r30 := r29.dup13 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.add d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := RD.genMstore r31 d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d32.head (by evm_ov)
  have d33 := d32.next 21 rfl
  have r34 := r33.dup11 d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.and d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.push1 (UInt256.ofNat 224) d35.head (by evm_ov)
  have d36 := d35.next 2 rfl
  have r37 := r36.dup13 d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.add d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := RD.genMstore r38 d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.push2 (UInt256.ofNat 256) d39.head (by evm_ov)
  have d40 := d39.next 3 rfl
  have r41 := r40.dup12 d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.add d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := RD.genMstore r42 d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.push2 (UInt256.ofNat 288) d43.head (by evm_ov)
  have d44 := d43.next 3 rfl
  have r45 := r44.dup11 d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := r45.add d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := RD.genMstore r46 d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := r47.push1 (UInt256.ofNat 0) d47.head (by evm_ov)
  exact RD.normalizeCounters r48 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem eas_block_8020_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : UInt256} {R : List UInt256}
    (hstack : R.length + 18 ≤ 1024)
    (h : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 8020) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: x14 :: x15 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 8110) (eas_block_8020_stack (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (x11 := x11) (x12 := x12) (x13 := x13) (x14 := x14) (x15 := x15) (R := R)) (eas_block_8020_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x14 := x14) (x15 := x15)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (eas_block_8020 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `eas_block_8110`. -/
def eas_block_8110_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {x8 : UInt256} {x9 : UInt256} {R : List UInt256} : List UInt256 :=
  ((memLoad (UInt256.ofNat 64) mem) :: (UInt256.ofNat 84) :: (UInt256.land (UInt256.ofNat 115792089237316195423570985008687907853269984665561335876943319670319585689600) (UInt256.shiftLeft (memLoad (x9 + (UInt256.ofNat 224)) mem) (UInt256.ofNat 96))) :: (memLoad (x9 + (UInt256.ofNat 64)) mem) :: (memLoad (x9 + (UInt256.ofNat 96)) mem) :: (UInt256.isZero (UInt256.isZero (memLoad (x9 + (UInt256.ofNat 256)) mem))) :: (memLoad (x9 + (UInt256.ofNat 160)) mem) :: (memLoad ((UInt256.ofNat 288) + x9) mem) :: (memLoad (UInt256.ofNat 64) mem) :: (memLoad (UInt256.ofNat 64) mem) :: ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 32)) :: x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: R)

/-- Final memory for bytecode block summary `eas_block_8110`. -/
def eas_block_8110_memory {mem : ByteArray} {x9 : UInt256} : ByteArray :=
  ((UInt256.land (UInt256.ofNat 115792089237316195423570985008687907853269984665561335876943319670319585689600) (UInt256.shiftLeft (memLoad (x9 + (UInt256.ofNat 192)) mem) (UInt256.ofNat 96))).toByteArray.write 0 ((memLoad (x9 + (UInt256.ofNat 32)) mem).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 32)).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8110. -/
theorem eas_block_8110 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : UInt256} {R : List UInt256}
    (hstack : R.length + 22 ≤ 1024)
    (h : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 8110) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 8254) (eas_block_8110_stack (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (R := R)) (eas_block_8110_memory (mem := mem) (x9 := x9)) (M (M (M (M (M (M (M (M (M (M (M aw (x9 + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 192)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 224)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 256)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 160)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 288) + x9) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) rdata σ (k + 64) (C + ((190) + (memExpansionCost aw (x9 + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (x9 + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 192)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (x9 + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 192)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 224)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw (x9 + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 192)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 224)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M aw (x9 + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 192)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 224)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw (x9 + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 192)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 224)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 256)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M aw (x9 + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 192)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 224)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 256)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 160)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M aw (x9 + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 192)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 224)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 256)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 160)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 288) + x9) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M aw (x9 + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 192)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 224)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 256)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 160)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 288) + x9) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M (M aw (x9 + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 192)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 224)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 256)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 160)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 288) + x9) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M (M (M aw (x9 + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 192)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 224)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 256)) (⟨32⟩ : UInt256)) (x9 + (UInt256.ofNat 160)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 288) + x9) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.EAS.EAS.Bytecode.decodes_code immWords (t := 8110) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 32) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup11 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := RD.genMload r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 192) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.dup12 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.add d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := RD.genMload r8 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (UInt256.ofNat 224) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.dup13 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.add d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := RD.genMload r12 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.swap1 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push1 (UInt256.ofNat 64) d14.head (by evm_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.dup14 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.add d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := RD.genMload r17 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.dup14 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.push1 (UInt256.ofNat 96) d19.head (by evm_ov)
  have d20 := d19.next 2 rfl
  have r21 := r20.dup2 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.add d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := RD.genMload r22 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.push2 (UInt256.ofNat 256) d23.head (by evm_ov)
  have d24 := d23.next 3 rfl
  have r25 := r24.dup3 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.add d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := RD.genMload r26 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.iszero d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.iszero d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.swap1 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.push1 (UInt256.ofNat 160) d30.head (by evm_ov)
  have d31 := d30.next 2 rfl
  have r32 := r31.dup4 d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.add d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := RD.genMload r33 d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.swap3 d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.push2 (UInt256.ofNat 288) d35.head (by evm_ov)
  have d36 := d35.next 3 rfl
  have r37 := r36.add d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := RD.genMload r37 d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.swap4 d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.push1 (UInt256.ofNat 64) d39.head (by evm_ov)
  have d40 := d39.next 2 rfl
  have r41 := RD.genMload r40 d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.swap7 d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.dup8 d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.swap7 d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.push1 (UInt256.ofNat 32) d44.head (by evm_ov)
  have d45 := d44.next 2 rfl
  have r46 := r45.dup9 d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.add d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := r47.swap10 d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  have r49 := r48.dup11 d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := RD.genMstore r49 d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := r50.push1 (UInt256.ofNat 96) d50.head (by evm_ov)
  have d51 := d50.next 2 rfl
  have r52 := r51.shl d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := r52.pushConst (UInt256.ofNat 115792089237316195423570985008687907853269984665561335876943319670319585689600) (width := 32) (op := .PUSH32) (by decide) d52.head (by evm_ov)
  have d53 := d52.next (Nat.succ 32) rfl
  have r54 := r53.and d53.head (by evm_ov)
  have d54 := d53.next 1 rfl
  have r55 := r54.push1 (UInt256.ofNat 64) d54.head (by evm_ov)
  have d55 := d54.next 2 rfl
  have r56 := r55.dup9 d55.head (by evm_ov)
  have d56 := d55.next 1 rfl
  have r57 := r56.add d56.head (by evm_ov)
  have d57 := d56.next 1 rfl
  have r58 := RD.genMstore r57 d57.head (by evm_ov)
  have d58 := d57.next 1 rfl
  have r59 := r58.push1 (UInt256.ofNat 96) d58.head (by evm_ov)
  have d59 := d58.next 2 rfl
  have r60 := r59.shl d59.head (by evm_ov)
  have d60 := d59.next 1 rfl
  have r61 := r60.pushConst (UInt256.ofNat 115792089237316195423570985008687907853269984665561335876943319670319585689600) (width := 32) (op := .PUSH32) (by decide) d60.head (by evm_ov)
  have d61 := d60.next (Nat.succ 32) rfl
  have r62 := r61.and d61.head (by evm_ov)
  have d62 := d61.next 1 rfl
  have r63 := r62.push1 (UInt256.ofNat 84) d62.head (by evm_ov)
  have d63 := d62.next 2 rfl
  have r64 := r63.dup8 d63.head (by evm_ov)
  exact RD.normalizeCounters r64 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem eas_block_8110_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : UInt256} {R : List UInt256}
    (hstack : R.length + 22 ≤ 1024)
    (h : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 8110) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 8254) (eas_block_8110_stack (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (R := R)) (eas_block_8110_memory (mem := mem) (x9 := x9)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (eas_block_8110 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `eas_block_8254`. -/
def eas_block_8254_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {x8 : UInt256} {R : List UInt256} : List UInt256 :=
  (((UInt256.ofNat 32) + x7) :: (x8 + (UInt256.ofNat 153)) :: (memLoad x7 (x6.toByteArray.write 0 ((UInt256.shiftLeft x5 (UInt256.ofNat 248)).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 115792089237316195417293883273301227089434195242432897623355228563449095127040) (UInt256.shiftLeft x4 (UInt256.ofNat 192))).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 115792089237316195417293883273301227089434195242432897623355228563449095127040) (UInt256.shiftLeft x3 (UInt256.ofNat 192))).toByteArray.write 0 (x2.toByteArray.write 0 mem (x0 + x1).toNat 32) (x8 + (UInt256.ofNat 104)).toNat 32) (x8 + (UInt256.ofNat 112)).toNat 32) (x8 + (UInt256.ofNat 120)).toNat 32) (x8 + (UInt256.ofNat 121)).toNat 32)) :: (UInt256.ofNat 8374) :: (memLoad x7 (x6.toByteArray.write 0 ((UInt256.shiftLeft x5 (UInt256.ofNat 248)).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 115792089237316195417293883273301227089434195242432897623355228563449095127040) (UInt256.shiftLeft x4 (UInt256.ofNat 192))).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 115792089237316195417293883273301227089434195242432897623355228563449095127040) (UInt256.shiftLeft x3 (UInt256.ofNat 192))).toByteArray.write 0 (x2.toByteArray.write 0 mem (x0 + x1).toNat 32) (x8 + (UInt256.ofNat 104)).toNat 32) (x8 + (UInt256.ofNat 112)).toNat 32) (x8 + (UInt256.ofNat 120)).toNat 32) (x8 + (UInt256.ofNat 121)).toNat 32)) :: x8 :: R)

/-- Final memory for bytecode block summary `eas_block_8254`. -/
def eas_block_8254_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x8 : UInt256} : ByteArray :=
  (x6.toByteArray.write 0 ((UInt256.shiftLeft x5 (UInt256.ofNat 248)).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 115792089237316195417293883273301227089434195242432897623355228563449095127040) (UInt256.shiftLeft x4 (UInt256.ofNat 192))).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 115792089237316195417293883273301227089434195242432897623355228563449095127040) (UInt256.shiftLeft x3 (UInt256.ofNat 192))).toByteArray.write 0 (x2.toByteArray.write 0 mem (x0 + x1).toNat 32) (x8 + (UInt256.ofNat 104)).toNat 32) (x8 + (UInt256.ofNat 112)).toNat 32) (x8 + (UInt256.ofNat 120)).toNat 32) (x8 + (UInt256.ofNat 121)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8254. -/
theorem eas_block_8254 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 8254) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 4400) (eas_block_8254_stack (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (R := R)) (eas_block_8254_memory (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x8 := x8)) (M (M (M (M (M (M aw (x0 + x1) (⟨32⟩ : UInt256)) (x8 + (UInt256.ofNat 104)) (⟨32⟩ : UInt256)) (x8 + (UInt256.ofNat 112)) (⟨32⟩ : UInt256)) (x8 + (UInt256.ofNat 120)) (⟨32⟩ : UInt256)) (x8 + (UInt256.ofNat 121)) (⟨32⟩ : UInt256)) x7 (⟨32⟩ : UInt256)) rdata σ (k + 43) (C + ((134) + (memExpansionCost aw (x0 + x1) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (x0 + x1) (⟨32⟩ : UInt256)) (x8 + (UInt256.ofNat 104)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (x0 + x1) (⟨32⟩ : UInt256)) (x8 + (UInt256.ofNat 104)) (⟨32⟩ : UInt256)) (x8 + (UInt256.ofNat 112)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw (x0 + x1) (⟨32⟩ : UInt256)) (x8 + (UInt256.ofNat 104)) (⟨32⟩ : UInt256)) (x8 + (UInt256.ofNat 112)) (⟨32⟩ : UInt256)) (x8 + (UInt256.ofNat 120)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M aw (x0 + x1) (⟨32⟩ : UInt256)) (x8 + (UInt256.ofNat 104)) (⟨32⟩ : UInt256)) (x8 + (UInt256.ofNat 112)) (⟨32⟩ : UInt256)) (x8 + (UInt256.ofNat 120)) (⟨32⟩ : UInt256)) (x8 + (UInt256.ofNat 121)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw (x0 + x1) (⟨32⟩ : UInt256)) (x8 + (UInt256.ofNat 104)) (⟨32⟩ : UInt256)) (x8 + (UInt256.ofNat 112)) (⟨32⟩ : UInt256)) (x8 + (UInt256.ofNat 120)) (⟨32⟩ : UInt256)) (x8 + (UInt256.ofNat 121)) (⟨32⟩ : UInt256)) x7 (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Benchmarks.EAS.EAS.Bytecode.decodes_code immWords (t := 8110) rfl).drop 64 8254 rfl
  have r1 := r0.add d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := RD.genMstore r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 192) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.shl d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.pushConst (UInt256.ofNat 115792089237316195417293883273301227089434195242432897623355228563449095127040) (width := 32) (op := .PUSH32) (by decide) d4.head (by evm_ov)
  have d5 := d4.next (Nat.succ 32) rfl
  have r6 := r5.and d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 104) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.dup7 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.add d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := RD.genMstore r9 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (UInt256.ofNat 192) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.shl d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.pushConst (UInt256.ofNat 115792089237316195417293883273301227089434195242432897623355228563449095127040) (width := 32) (op := .PUSH32) (by decide) d12.head (by evm_ov)
  have d13 := d12.next (Nat.succ 32) rfl
  have r14 := r13.and d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push1 (UInt256.ofNat 112) d14.head (by evm_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.dup6 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.add d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := RD.genMstore r17 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.push1 (UInt256.ofNat 248) d18.head (by evm_ov)
  have d19 := d18.next 2 rfl
  have r20 := r19.shl d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push1 (UInt256.ofNat 120) d20.head (by evm_ov)
  have d21 := d20.next 2 rfl
  have r22 := r21.dup5 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.add d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := RD.genMstore r23 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.push1 (UInt256.ofNat 121) d24.head (by evm_ov)
  have d25 := d24.next 2 rfl
  have r26 := r25.dup4 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.add d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := RD.genMstore r27 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.dup1 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := RD.genMload r29 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.swap1 d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.dup2 d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.push1 (UInt256.ofNat 153) d32.head (by evm_ov)
  have d33 := d32.next 2 rfl
  have r34 := r33.dup5 d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.add d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.swap2 d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.push1 (UInt256.ofNat 32) d36.head (by evm_ov)
  have d37 := d36.next 2 rfl
  have r38 := r37.add d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.swap2 d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.push2 (UInt256.ofNat 8374) d39.head (by evm_ov)
  have d40 := d39.next 3 rfl
  have r41 := r40.swap3 d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.push2 (UInt256.ofNat 4400) d41.head (by evm_ov)
  have d42 := d41.next 3 rfl
  have r43 := r42.jump d42.head (Benchmarks.EAS.EAS.Bytecode.jumpdest_code immWords (t := 4400) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r43 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem eas_block_8254_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 8254) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 4400) (eas_block_8254_stack (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (R := R)) (eas_block_8254_memory (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x8 := x8)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (eas_block_8254 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `eas_block_8374`. -/
def eas_block_8374_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  (x2 :: ((UInt256.ofNat 4) + ((UInt256.ofNat 153) + (UInt256.sub (x1 + x0) x1))) :: (UInt256.ofNat 8473) :: x2 :: x3 :: x4 :: R)

/-- Final memory for bytecode block summary `eas_block_8374`. -/
def eas_block_8374_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x4 : UInt256} : ByteArray :=
  ((((UInt256.ofNat 153) + (UInt256.sub (x1 + x0) x1)) + (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639908)).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 115792089210356248756420345214020892766250353992003419616917011526809519390720) (UInt256.shiftLeft x4 (UInt256.ofNat 224))).toByteArray.write 0 mem ((x1 + x0) + (UInt256.ofNat 153)).toNat 32) x2.toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8374. -/
theorem eas_block_8374 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 8374) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 4883) (eas_block_8374_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (eas_block_8374_memory (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x4 := x4)) (M (M aw ((x1 + x0) + (UInt256.ofNat 153)) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) rdata σ (k + 27) (C + ((84) + (memExpansionCost aw ((x1 + x0) + (UInt256.ofNat 153)) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw ((x1 + x0) + (UInt256.ofNat 153)) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.EAS.EAS.Bytecode.decodes_code immWords (t := 8374) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.add d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup5 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 224) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.shl d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.pushConst (UInt256.ofNat 115792089210356248756420345214020892766250353992003419616917011526809519390720) (width := 32) (op := .PUSH32) (by decide) d6.head (by evm_ov)
  have d7 := d6.next (Nat.succ 32) rfl
  have r8 := r7.and d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 153) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.dup3 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.add d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := RD.genMstore r11 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.sub d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (UInt256.ofNat 153) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.add d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.pushConst (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639908) (width := 32) (op := .PUSH32) (by decide) d15.head (by evm_ov)
  have d16 := d15.next (Nat.succ 32) rfl
  have r17 := r16.dup2 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.add d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.dup3 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := RD.genMstore r19 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push1 (UInt256.ofNat 4) d20.head (by evm_ov)
  have d21 := d20.next 2 rfl
  have r22 := r21.add d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.push2 (UInt256.ofNat 8473) d22.head (by evm_ov)
  have d23 := d22.next 3 rfl
  have r24 := r23.swap1 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.dup3 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.push2 (UInt256.ofNat 4883) d25.head (by evm_ov)
  have d26 := d25.next 3 rfl
  have r27 := r26.jump d26.head (Benchmarks.EAS.EAS.Bytecode.jumpdest_code immWords (t := 4883) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r27 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem eas_block_8374_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 8374) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 4883) (eas_block_8374_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (eas_block_8374_memory (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (eas_block_8374 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `eas_block_8473_taken`. -/
def eas_block_8473_taken_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((keccakWord x1 (memLoad x0 mem) mem) :: R)

/-- Final memory for bytecode block summary `eas_block_8473_taken`. -/
def eas_block_8473_taken_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} : ByteArray :=
  ((UInt256.ofNat 1).toByteArray.write 0 ((keccakWord x1 (memLoad x0 mem) mem).toByteArray.write 0 mem (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8473. -/
theorem eas_block_8473_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (UInt256.ofNat 0) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 ((keccakWord x1 (memLoad x0 mem) mem).toByteArray.write 0 mem (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32)) (⟨0⟩ : UInt256)))) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 8473) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 8511) (eas_block_8473_taken_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (eas_block_8473_taken_memory (mem := mem) (x0 := x0) (x1 := x1)) (M (M (M (M (M aw x0 (⟨32⟩ : UInt256)) x1 (memLoad x0 mem)) (UInt256.ofNat 0) (⟨32⟩ : UInt256)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.ofNat 0) (UInt256.ofNat 64)) rdata σ k' C' := by
  let r0 := h
  have d0 := Benchmarks.EAS.EAS.Bytecode.decodes_code immWords (t := 8473) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := RD.genMload r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := RD.genKeccak256 r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 0) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := RD.genMstore r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (UInt256.ofNat 1) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.push1 (UInt256.ofNat 32) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := RD.genMstore r9 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (UInt256.ofNat 64) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.push1 (UInt256.ofNat 0) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := RD.genKeccak256 r12 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  obtain ⟨_, _, r14⟩ := RD.sload r13 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.iszero d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push2 (UInt256.ofNat 8511) d15.head (by evm_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.jumpiT d16.head hcond (Benchmarks.EAS.EAS.Bytecode.jumpdest_code immWords (t := 8511) rfl rfl) (by evm_ov)
  exact ⟨_, _, r17⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem eas_block_8473_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (UInt256.ofNat 0) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 ((keccakWord x1 (memLoad x0 mem) mem).toByteArray.write 0 mem (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32)) (⟨0⟩ : UInt256)))) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 8473) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 8511) (eas_block_8473_taken_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (eas_block_8473_taken_memory (mem := mem) (x0 := x0) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := eas_block_8473_taken hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `eas_block_8473_fallthrough`. -/
def eas_block_8473_fallthrough_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((keccakWord x1 (memLoad x0 mem) mem) :: R)

/-- Final memory for bytecode block summary `eas_block_8473_fallthrough`. -/
def eas_block_8473_fallthrough_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} : ByteArray :=
  ((UInt256.ofNat 1).toByteArray.write 0 ((keccakWord x1 (memLoad x0 mem) mem).toByteArray.write 0 mem (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8473. -/
theorem eas_block_8473_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (UInt256.ofNat 0) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 ((keccakWord x1 (memLoad x0 mem) mem).toByteArray.write 0 mem (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32)) (⟨0⟩ : UInt256)))) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 8473) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 8497) (eas_block_8473_fallthrough_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (eas_block_8473_fallthrough_memory (mem := mem) (x0 := x0) (x1 := x1)) (M (M (M (M (M aw x0 (⟨32⟩ : UInt256)) x1 (memLoad x0 mem)) (UInt256.ofNat 0) (⟨32⟩ : UInt256)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.ofNat 0) (UInt256.ofNat 64)) rdata σ k' C' := by
  let r0 := h
  have d0 := Benchmarks.EAS.EAS.Bytecode.decodes_code immWords (t := 8473) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := RD.genMload r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := RD.genKeccak256 r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 0) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := RD.genMstore r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (UInt256.ofNat 1) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.push1 (UInt256.ofNat 32) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := RD.genMstore r9 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (UInt256.ofNat 64) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.push1 (UInt256.ofNat 0) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := RD.genKeccak256 r12 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  obtain ⟨_, _, r14⟩ := RD.sload r13 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.iszero d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push2 (UInt256.ofNat 8511) d15.head (by evm_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.jumpiNT d16.head hcond (by evm_ov)
  exact ⟨_, _, r17⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem eas_block_8473_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (UInt256.ofNat 0) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 ((keccakWord x1 (memLoad x0 mem) mem).toByteArray.write 0 mem (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32)) (⟨0⟩ : UInt256)))) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 8473) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 8497) (eas_block_8473_fallthrough_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (eas_block_8473_fallthrough_memory (mem := mem) (x0 := x0) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := eas_block_8473_fallthrough hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `eas_block_8497`. -/
def eas_block_8497_stack {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.land (UInt256.ofNat 4294967295) ((UInt256.ofNat 1) + x1)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 8497. -/
theorem eas_block_8497 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 8497) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 8110) (eas_block_8497_stack (x1 := x1) (R := R)) mem aw rdata σ (k + 7) (C + ((25))) := by
  let r0 := h
  have d0 := (Benchmarks.EAS.EAS.Bytecode.decodes_code immWords (t := 8473) rfl).drop 17 8497 rfl
  have r1 := r0.pop d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 1) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.add d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push4 (UInt256.ofNat 4294967295) d3.head (by evm_ov)
  have d4 := d3.next 5 rfl
  have r5 := r4.and d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 8110) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jump d6.head (Benchmarks.EAS.EAS.Bytecode.jumpdest_code immWords (t := 8110) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem eas_block_8497_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 8497) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 8110) (eas_block_8497_stack (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (eas_block_8497 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `eas_block_8511`. -/
def eas_block_8511_stack {mem : ByteArray} {x0 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {x8 : UInt256} {x9 : UInt256} {x10 : UInt256} {x11 : UInt256} {x12 : UInt256} {x13 : UInt256} {x14 : UInt256} {R : List UInt256} : List UInt256 :=
  ((memLoad (x10 + (UInt256.ofNat 96)) ((UInt256.ofNat 1).toByteArray.write 0 (x0.toByteArray.write 0 (x0.toByteArray.write 0 mem x10.toNat 32) (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32)) :: ((keccakWord (UInt256.ofNat 0) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 (x0.toByteArray.write 0 (x0.toByteArray.write 0 mem x10.toNat 32) (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32)) + (UInt256.ofNat 2)) :: (UInt256.ofNat 8775) :: (keccakWord (UInt256.ofNat 0) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 (x0.toByteArray.write 0 (x0.toByteArray.write 0 mem x10.toNat 32) (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32)) :: x13 :: x0 :: x12 :: x10 :: x6 :: x9 :: x11 :: x2 :: x3 :: x14 :: x7 :: x4 :: x5 :: x8 :: R)

/-- Final memory for bytecode block summary `eas_block_8511`. -/
def eas_block_8511_memory {mem : ByteArray} {x0 : UInt256} {x10 : UInt256} : ByteArray :=
  ((UInt256.ofNat 1).toByteArray.write 0 (x0.toByteArray.write 0 (x0.toByteArray.write 0 mem x10.toNat 32) (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 8511. -/
theorem eas_block_8511 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : UInt256} {R : List UInt256}
    (hstack : R.length + 21 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 8511) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: x14 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 8627) (eas_block_8511_stack (mem := mem) (x0 := x0) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (x11 := x11) (x12 := x12) (x13 := x13) (x14 := x14) (R := R)) (eas_block_8511_memory (mem := mem) (x0 := x0) (x10 := x10)) (M (M (M (M (M (M (M (M aw x10 (⟨32⟩ : UInt256)) (UInt256.ofNat 0) (⟨32⟩ : UInt256)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.ofNat 0) (UInt256.ofNat 64)) x10 (⟨32⟩ : UInt256)) (x10 + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (x10 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) (x10 + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) rdata (sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner σ (keccakWord (UInt256.ofNat 0) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 (x0.toByteArray.write 0 (x0.toByteArray.write 0 mem x10.toNat 32) (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32)) (memLoad x10 ((UInt256.ofNat 1).toByteArray.write 0 (x0.toByteArray.write 0 (x0.toByteArray.write 0 mem x10.toNat 32) (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32))) ((keccakWord (UInt256.ofNat 0) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 (x0.toByteArray.write 0 (x0.toByteArray.write 0 mem x10.toNat 32) (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32)) + (UInt256.ofNat 1)) (memLoad (x10 + (UInt256.ofNat 32)) ((UInt256.ofNat 1).toByteArray.write 0 (x0.toByteArray.write 0 (x0.toByteArray.write 0 mem x10.toNat 32) (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32))) ((keccakWord (UInt256.ofNat 0) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 (x0.toByteArray.write 0 (x0.toByteArray.write 0 mem x10.toNat 32) (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32)) + (UInt256.ofNat 2)) (UInt256.lor (UInt256.land ((sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner σ (keccakWord (UInt256.ofNat 0) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 (x0.toByteArray.write 0 (x0.toByteArray.write 0 mem x10.toNat 32) (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32)) (memLoad x10 ((UInt256.ofNat 1).toByteArray.write 0 (x0.toByteArray.write 0 (x0.toByteArray.write 0 mem x10.toNat 32) (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32))) ((keccakWord (UInt256.ofNat 0) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 (x0.toByteArray.write 0 (x0.toByteArray.write 0 mem x10.toNat 32) (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32)) + (UInt256.ofNat 1)) (memLoad (x10 + (UInt256.ofNat 32)) ((UInt256.ofNat 1).toByteArray.write 0 (x0.toByteArray.write 0 (x0.toByteArray.write 0 mem x10.toNat 32) (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((keccakWord (UInt256.ofNat 0) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 (x0.toByteArray.write 0 (x0.toByteArray.write 0 mem x10.toNat 32) (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32)) + (UInt256.ofNat 2)) (⟨0⟩ : UInt256))) (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039439137263839420088320)) (UInt256.land (UInt256.land (memLoad (x10 + (UInt256.ofNat 64)) ((UInt256.ofNat 1).toByteArray.write 0 (x0.toByteArray.write 0 (x0.toByteArray.write 0 mem x10.toNat 32) (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32)) (UInt256.ofNat 18446744073709551615)) (UInt256.ofNat 18446744073709551615)))) k' C' := by
  let r0 := h
  have d0 := Benchmarks.EAS.EAS.Bytecode.decodes_code immWords (t := 8511) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap8 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap14 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap10 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap4 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.swap12 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap3 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.swap9 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap6 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.swap5 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.swap13 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.swap1 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.pop d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.swap10 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.swap6 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.swap10 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.dup2 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.dup5 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := RD.genMstore r19 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.dup2 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.push1 (UInt256.ofNat 0) d21.head (by evm_ov)
  have d22 := d21.next 2 rfl
  have r23 := RD.genMstore r22 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.push1 (UInt256.ofNat 1) d23.head (by evm_ov)
  have d24 := d23.next 2 rfl
  have r25 := r24.push1 (UInt256.ofNat 32) d24.head (by evm_ov)
  have d25 := d24.next 2 rfl
  have r26 := RD.genMstore r25 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.push1 (UInt256.ofNat 64) d26.head (by evm_ov)
  have d27 := d26.next 2 rfl
  have r28 := r27.push1 (UInt256.ofNat 0) d27.head (by evm_ov)
  have d28 := d27.next 2 rfl
  have r29 := RD.genKeccak256 r28 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.dup5 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := RD.genMload r30 d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.dup2 d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  obtain ⟨_, _, r33⟩ := RD.sstore r32 hperm d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.push1 (UInt256.ofNat 32) d33.head (by evm_ov)
  have d34 := d33.next 2 rfl
  have r35 := r34.dup6 d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.add d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := RD.genMload r36 d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.push1 (UInt256.ofNat 1) d37.head (by evm_ov)
  have d38 := d37.next 2 rfl
  have r39 := r38.dup3 d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.add d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  obtain ⟨_, _, r41⟩ := RD.sstore r40 hperm d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.push2 (UInt256.ofNat 8775) d41.head (by evm_ov)
  have d42 := d41.next 3 rfl
  have r43 := r42.push1 (UInt256.ofNat 2) d42.head (by evm_ov)
  have d43 := d42.next 2 rfl
  have r44 := r43.dup3 d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.add d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := r45.pushConst (UInt256.ofNat 18446744073709551615) (width := 8) (op := .PUSH8) (by decide) d45.head (by evm_ov)
  have d46 := d45.next (Nat.succ 8) rfl
  have r47 := r46.dup1 d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := r47.push1 (UInt256.ofNat 64) d47.head (by evm_ov)
  have d48 := d47.next 2 rfl
  have r49 := r48.dup10 d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := r49.add d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := RD.genMload r50 d50.head (by evm_ov)
  have d51 := d50.next 1 rfl
  have r52 := r51.and d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := r52.and d52.head (by evm_ov)
  have d53 := d52.next 1 rfl
  have r54 := r53.pushConst (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039439137263839420088320) (width := 32) (op := .PUSH32) (by decide) d53.head (by evm_ov)
  have d54 := d53.next (Nat.succ 32) rfl
  have r55 := r54.dup3 d54.head (by evm_ov)
  have d55 := d54.next 1 rfl
  obtain ⟨_, _, r56⟩ := RD.sload r55 d55.head (by evm_ov)
  have d56 := d55.next 1 rfl
  have r57 := r56.and d56.head (by evm_ov)
  have d57 := d56.next 1 rfl
  have r58 := r57.or d57.head (by evm_ov)
  have d58 := d57.next 1 rfl
  have r59 := r58.dup2 d58.head (by evm_ov)
  have d59 := d58.next 1 rfl
  obtain ⟨_, _, r60⟩ := RD.sstore r59 hperm d59.head (by evm_ov)
  have d60 := d59.next 1 rfl
  have r61 := r60.push1 (UInt256.ofNat 96) d60.head (by evm_ov)
  have d61 := d60.next 2 rfl
  have r62 := r61.dup8 d61.head (by evm_ov)
  have d62 := d61.next 1 rfl
  have r63 := r62.add d62.head (by evm_ov)
  have d63 := d62.next 1 rfl
  have r64 := RD.genMload r63 d63.head (by evm_ov)
  exact ⟨_, _, r64⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem eas_block_8511_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : UInt256} {R : List UInt256}
    (hstack : R.length + 21 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 8511) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: x14 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 8627) (eas_block_8511_stack (mem := mem) (x0 := x0) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (x11 := x11) (x12 := x12) (x13 := x13) (x14 := x14) (R := R)) (eas_block_8511_memory (mem := mem) (x0 := x0) (x10 := x10)) aw' rdata (sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner σ (keccakWord (UInt256.ofNat 0) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 (x0.toByteArray.write 0 (x0.toByteArray.write 0 mem x10.toNat 32) (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32)) (memLoad x10 ((UInt256.ofNat 1).toByteArray.write 0 (x0.toByteArray.write 0 (x0.toByteArray.write 0 mem x10.toNat 32) (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32))) ((keccakWord (UInt256.ofNat 0) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 (x0.toByteArray.write 0 (x0.toByteArray.write 0 mem x10.toNat 32) (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32)) + (UInt256.ofNat 1)) (memLoad (x10 + (UInt256.ofNat 32)) ((UInt256.ofNat 1).toByteArray.write 0 (x0.toByteArray.write 0 (x0.toByteArray.write 0 mem x10.toNat 32) (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32))) ((keccakWord (UInt256.ofNat 0) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 (x0.toByteArray.write 0 (x0.toByteArray.write 0 mem x10.toNat 32) (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32)) + (UInt256.ofNat 2)) (UInt256.lor (UInt256.land ((sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner σ (keccakWord (UInt256.ofNat 0) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 (x0.toByteArray.write 0 (x0.toByteArray.write 0 mem x10.toNat 32) (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32)) (memLoad x10 ((UInt256.ofNat 1).toByteArray.write 0 (x0.toByteArray.write 0 (x0.toByteArray.write 0 mem x10.toNat 32) (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32))) ((keccakWord (UInt256.ofNat 0) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 (x0.toByteArray.write 0 (x0.toByteArray.write 0 mem x10.toNat 32) (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32)) + (UInt256.ofNat 1)) (memLoad (x10 + (UInt256.ofNat 32)) ((UInt256.ofNat 1).toByteArray.write 0 (x0.toByteArray.write 0 (x0.toByteArray.write 0 mem x10.toNat 32) (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((keccakWord (UInt256.ofNat 0) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 (x0.toByteArray.write 0 (x0.toByteArray.write 0 mem x10.toNat 32) (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32)) + (UInt256.ofNat 2)) (⟨0⟩ : UInt256))) (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039439137263839420088320)) (UInt256.land (UInt256.land (memLoad (x10 + (UInt256.ofNat 64)) ((UInt256.ofNat 1).toByteArray.write 0 (x0.toByteArray.write 0 (x0.toByteArray.write 0 mem x10.toNat 32) (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32)) (UInt256.ofNat 18446744073709551615)) (UInt256.ofNat 18446744073709551615)))) k' C' := by
  obtain ⟨k0, C0, h0⟩ := eas_block_8511 hstack hperm h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

end easBlocks
