import Reasoning.Reach
import Reasoning.Initcode
import Benchmarks.Safe.V1_0227664.CreationBytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace Benchmarks.Safe.V1_0227664.CreationBlocks

set_option maxRecDepth 10000

private abbrev j := Reasoning.Theory.D_J_contains_append_left Benchmarks.Safe.V1_0227664.safeCreationBytecode

/-- Final stack for bytecode block summary `safeCreation_block_0_taken`. -/
def safeCreation_block_0_taken_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  (ee.weiValue :: R)

/-- Final memory for bytecode block summary `safeCreation_block_0_taken`. -/
def safeCreation_block_0_taken_memory {mem : ByteArray} : ByteArray :=
  ((UInt256.ofNat 128).toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem safeCreation_block_0_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero ee.weiValue) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Safe.V1_0227664.safeCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : RD fork (Benchmarks.Safe.V1_0227664.safeCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 14) (safeCreation_block_0_taken_stack (ee := ee) (R := R)) (safeCreation_block_0_taken_memory (mem := mem)) (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata σ (k + 8) (C + ((30) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.Safe.V1_0227664.CreationBytecode.decodes_code tail (t := 0) rfl
  have r1 := r0.push1 (UInt256.ofNat 128) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.callvalue d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.iszero d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 14) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.jumpiT d7.head hcond (Benchmarks.Safe.V1_0227664.CreationBytecode.jumpdest_code tail (t := 14) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem safeCreation_block_0_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero ee.weiValue) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Safe.V1_0227664.safeCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Safe.V1_0227664.safeCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 14) (safeCreation_block_0_taken_stack (ee := ee) (R := R)) (safeCreation_block_0_taken_memory (mem := mem)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (safeCreation_block_0_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `safeCreation_block_0_fallthrough`. -/
def safeCreation_block_0_fallthrough_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  (ee.weiValue :: R)

/-- Final memory for bytecode block summary `safeCreation_block_0_fallthrough`. -/
def safeCreation_block_0_fallthrough_memory {mem : ByteArray} : ByteArray :=
  ((UInt256.ofNat 128).toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem safeCreation_block_0_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero ee.weiValue) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Safe.V1_0227664.safeCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : RD fork (Benchmarks.Safe.V1_0227664.safeCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 11) (safeCreation_block_0_fallthrough_stack (ee := ee) (R := R)) (safeCreation_block_0_fallthrough_memory (mem := mem)) (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata σ (k + 8) (C + ((30) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.Safe.V1_0227664.CreationBytecode.decodes_code tail (t := 0) rfl
  have r1 := r0.push1 (UInt256.ofNat 128) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.callvalue d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.iszero d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 14) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.jumpiNT d7.head hcond (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem safeCreation_block_0_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero ee.weiValue) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Safe.V1_0227664.safeCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Safe.V1_0227664.safeCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 11) (safeCreation_block_0_fallthrough_stack (ee := ee) (R := R)) (safeCreation_block_0_fallthrough_memory (mem := mem)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (safeCreation_block_0_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 11. -/
theorem safeCreation_block_11 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (Benchmarks.Safe.V1_0227664.safeCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 11) R mem aw rdata σ k C)
    : RDrev fork (Benchmarks.Safe.V1_0227664.safeCreationBytecode ++ tail) g s0 := by
  let r0 := h
  have d0 := (Benchmarks.Safe.V1_0227664.CreationBytecode.decodes_code tail (t := 0) rfl).drop 8 11 rfl
  have r1 := r0.push0 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 14. -/
theorem safeCreation_block_14 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork (Benchmarks.Safe.V1_0227664.safeCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 14) (x0 :: R) mem aw rdata σ k C)
    : RDret fork (Benchmarks.Safe.V1_0227664.safeCreationBytecode ++ tail) g s0 (sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 4) (UInt256.ofNat 1)) (((Benchmarks.Safe.V1_0227664.safeCreationBytecode ++ tail).write (UInt256.ofNat 33).toNat mem (⟨0⟩ : UInt256).toNat (UInt256.ofNat 11499).toNat).readWithPadding (⟨0⟩ : UInt256).toNat (UInt256.ofNat 11499).toNat) := by
  let r0 := h
  have d0 := Benchmarks.Safe.V1_0227664.CreationBytecode.decodes_code tail (t := 14) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 1) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.push1 (UInt256.ofNat 4) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  obtain ⟨_, _, r5⟩ := RD.sstore r4 hperm d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 11499) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.dup1 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (UInt256.ofNat 33) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.push0 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := RD.genCodecopy r9 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push0 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  exact RD.genRet r11 d11.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 32. -/
theorem safeCreation_block_32 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (h : RD fork (Benchmarks.Safe.V1_0227664.safeCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 32) R mem aw rdata σ k C)
    : RDinvalid fork (Benchmarks.Safe.V1_0227664.safeCreationBytecode ++ tail) g s0 := by
  let r0 := h
  have d0 := (Benchmarks.Safe.V1_0227664.CreationBytecode.decodes_code tail (t := 14) rfl).drop 12 32 rfl
  exact RD.invalid r0 d0.head

end Benchmarks.Safe.V1_0227664.CreationBlocks
