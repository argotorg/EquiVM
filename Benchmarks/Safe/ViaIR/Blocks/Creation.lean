import Reasoning.Reach
import Reasoning.Initcode
import Benchmarks.Safe.ViaIR.CreationBytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace Benchmarks.Safe.ViaIR.CreationBlocks

set_option maxRecDepth 10000

private abbrev j := Reasoning.Theory.D_J_contains_append_left Benchmarks.Safe.ViaIR.safeCreationBytecode

/-- Final stack for bytecode block summary `safeCreation_block_0_taken`. -/
def safeCreation_block_0_taken_stack {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 128) :: R)

/-- Final memory for bytecode block summary `safeCreation_block_0_taken`. -/
def safeCreation_block_0_taken_memory {mem : ByteArray} : ByteArray :=
  ((UInt256.ofNat 128).toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem safeCreation_block_0_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : ee.weiValue ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Safe.ViaIR.safeCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : RD fork (Benchmarks.Safe.ViaIR.safeCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 26) (safeCreation_block_0_taken_stack (R := R)) (safeCreation_block_0_taken_memory (mem := mem)) (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata σ (k + 7) (C + ((27) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.Safe.ViaIR.CreationBytecode.decodes_code tail (t := 0) rfl
  have r1 := r0.push1 (UInt256.ofNat 128) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.dup1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 64) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := RD.genMstore r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.callvalue d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 26) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.jumpiT d6.head hcond (Benchmarks.Safe.ViaIR.CreationBytecode.jumpdest_code tail (t := 26) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem safeCreation_block_0_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : ee.weiValue ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Safe.ViaIR.safeCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Safe.ViaIR.safeCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 26) (safeCreation_block_0_taken_stack (R := R)) (safeCreation_block_0_taken_memory (mem := mem)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (safeCreation_block_0_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `safeCreation_block_0_fallthrough`. -/
def safeCreation_block_0_fallthrough_stack {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 128) :: R)

/-- Final memory for bytecode block summary `safeCreation_block_0_fallthrough`. -/
def safeCreation_block_0_fallthrough_memory {mem : ByteArray} : ByteArray :=
  ((UInt256.ofNat 128).toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem safeCreation_block_0_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : ee.weiValue = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Safe.ViaIR.safeCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : RD fork (Benchmarks.Safe.ViaIR.safeCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10) (safeCreation_block_0_fallthrough_stack (R := R)) (safeCreation_block_0_fallthrough_memory (mem := mem)) (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata σ (k + 7) (C + ((27) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.Safe.ViaIR.CreationBytecode.decodes_code tail (t := 0) rfl
  have r1 := r0.push1 (UInt256.ofNat 128) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.dup1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 64) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := RD.genMstore r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.callvalue d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 26) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.jumpiNT d6.head hcond (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem safeCreation_block_0_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : ee.weiValue = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Safe.ViaIR.safeCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Safe.ViaIR.safeCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10) (safeCreation_block_0_fallthrough_stack (R := R)) (safeCreation_block_0_fallthrough_memory (mem := mem)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (safeCreation_block_0_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 10. -/
theorem safeCreation_block_10 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork (Benchmarks.Safe.ViaIR.safeCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 10) (x0 :: R) mem aw rdata σ k C)
    : RDret fork (Benchmarks.Safe.ViaIR.safeCreationBytecode ++ tail) g s0 (sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 4) (UInt256.ofNat 1)) (((Benchmarks.Safe.ViaIR.safeCreationBytecode ++ tail).write (UInt256.ofNat 31).toNat mem x0.toNat (UInt256.ofNat 11003).toNat).readWithPadding x0.toNat (UInt256.ofNat 11003).toNat) := by
  let r0 := h
  have d0 := (Benchmarks.Safe.ViaIR.CreationBytecode.decodes_code tail (t := 0) rfl).drop 7 10 rfl
  have r1 := r0.push1 (UInt256.ofNat 1) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.push1 (UInt256.ofNat 4) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  obtain ⟨_, _, r3⟩ := RD.sstore r2 hperm d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 11003) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.swap1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup2 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 31) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.dup3 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := RD.genCodecopy r8 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  exact RD.genRet r9 d9.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 26. -/
theorem safeCreation_block_26 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (Benchmarks.Safe.ViaIR.safeCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 26) R mem aw rdata σ k C)
    : RDrev fork (Benchmarks.Safe.ViaIR.safeCreationBytecode ++ tail) g s0 := by
  let r0 := h
  have d0 := Benchmarks.Safe.ViaIR.CreationBytecode.decodes_code tail (t := 26) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  exact RD.genRev r3 d3.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 30. -/
theorem safeCreation_block_30 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (h : RD fork (Benchmarks.Safe.ViaIR.safeCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 30) R mem aw rdata σ k C)
    : RDinvalid fork (Benchmarks.Safe.ViaIR.safeCreationBytecode ++ tail) g s0 := by
  let r0 := h
  have d0 := (Benchmarks.Safe.ViaIR.CreationBytecode.decodes_code tail (t := 26) rfl).drop 4 30 rfl
  exact RD.invalid r0 d0.head

end Benchmarks.Safe.ViaIR.CreationBlocks
