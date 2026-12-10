import Reasoning.Reach
import Benchmarks.CurveVault.Bytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace vaultBlocks

set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `vault_block_441_taken`. -/
def vault_block_441_taken_stack {mem : ByteArray} {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((memLoad ((UInt256.ofNat 288) + (memLoad (UInt256.ofNat 288) mem)) mem) :: ((UInt256.ofNat 288) + (memLoad (UInt256.ofNat 288) mem)) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 441. -/
theorem vault_block_441_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.gt (((UInt256.ofNat 288) + (memLoad (UInt256.ofNat 288) mem)) + ((UInt256.ofNat 32) + (memLoad ((UInt256.ofNat 288) + (memLoad (UInt256.ofNat 288) mem)) mem))) ((UInt256.ofNat 288) + x0)) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 441) (x0 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 8284) (vault_block_441_taken_stack (mem := mem) (x0 := x0) (R := R)) mem (M (M (M aw (UInt256.ofNat 288) (⟨32⟩ : UInt256)) ((UInt256.ofNat 288) + (memLoad (UInt256.ofNat 288) mem)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 288) + (memLoad (UInt256.ofNat 288) mem)) (⟨32⟩ : UInt256)) rdata σ (k + 18) (C + ((61) + (memExpansionCost aw (UInt256.ofNat 288) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 288) (⟨32⟩ : UInt256)) ((UInt256.ofNat 288) + (memLoad (UInt256.ofNat 288) mem)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 288) (⟨32⟩ : UInt256)) ((UInt256.ofNat 288) + (memLoad (UInt256.ofNat 288) mem)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 288) + (memLoad (UInt256.ofNat 288) mem)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Benchmarks.CurveVault.Bytecode.decodes_code (t := 400) rfl).drop 25 441 rfl
  have r1 := r0.push2 (UInt256.ofNat 288) d0.head (by evm_ov)
  have d1 := d0.next 3 rfl
  have r2 := RD.genMload r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 288) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genMload r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup3 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (UInt256.ofNat 288) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.add d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup3 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := RD.genMload r10 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 32) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.add d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup4 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.add d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.gt d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push2 (UInt256.ofNat 8284) d16.head (by evm_ov)
  have d17 := d16.next 3 rfl
  have r18 := r17.jumpiT d17.head hcond (Benchmarks.CurveVault.Bytecode.jumpdest_code (t := 8284) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r18 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_441_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.gt (((UInt256.ofNat 288) + (memLoad (UInt256.ofNat 288) mem)) + ((UInt256.ofNat 32) + (memLoad ((UInt256.ofNat 288) + (memLoad (UInt256.ofNat 288) mem)) mem))) ((UInt256.ofNat 288) + x0)) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 441) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 8284) (vault_block_441_taken_stack (mem := mem) (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_441_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vault_block_441_fallthrough`. -/
def vault_block_441_fallthrough_stack {mem : ByteArray} {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((memLoad ((UInt256.ofNat 288) + (memLoad (UInt256.ofNat 288) mem)) mem) :: ((UInt256.ofNat 288) + (memLoad (UInt256.ofNat 288) mem)) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 441. -/
theorem vault_block_441_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.gt (((UInt256.ofNat 288) + (memLoad (UInt256.ofNat 288) mem)) + ((UInt256.ofNat 32) + (memLoad ((UInt256.ofNat 288) + (memLoad (UInt256.ofNat 288) mem)) mem))) ((UInt256.ofNat 288) + x0)) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 441) (x0 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 468) (vault_block_441_fallthrough_stack (mem := mem) (x0 := x0) (R := R)) mem (M (M (M aw (UInt256.ofNat 288) (⟨32⟩ : UInt256)) ((UInt256.ofNat 288) + (memLoad (UInt256.ofNat 288) mem)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 288) + (memLoad (UInt256.ofNat 288) mem)) (⟨32⟩ : UInt256)) rdata σ (k + 18) (C + ((61) + (memExpansionCost aw (UInt256.ofNat 288) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 288) (⟨32⟩ : UInt256)) ((UInt256.ofNat 288) + (memLoad (UInt256.ofNat 288) mem)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 288) (⟨32⟩ : UInt256)) ((UInt256.ofNat 288) + (memLoad (UInt256.ofNat 288) mem)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 288) + (memLoad (UInt256.ofNat 288) mem)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Benchmarks.CurveVault.Bytecode.decodes_code (t := 400) rfl).drop 25 441 rfl
  have r1 := r0.push2 (UInt256.ofNat 288) d0.head (by evm_ov)
  have d1 := d0.next 3 rfl
  have r2 := RD.genMload r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 288) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genMload r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup3 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (UInt256.ofNat 288) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.add d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup3 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := RD.genMload r10 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 32) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.add d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup4 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.add d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.gt d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push2 (UInt256.ofNat 8284) d16.head (by evm_ov)
  have d17 := d16.next 3 rfl
  have r18 := r17.jumpiNT d17.head hcond (by evm_ov)
  exact RD.normalizeCounters r18 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_441_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.gt (((UInt256.ofNat 288) + (memLoad (UInt256.ofNat 288) mem)) + ((UInt256.ofNat 32) + (memLoad ((UInt256.ofNat 288) + (memLoad (UInt256.ofNat 288) mem)) mem))) ((UInt256.ofNat 288) + x0)) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 441) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 468) (vault_block_441_fallthrough_stack (mem := mem) (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_441_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 468. -/
theorem vault_block_468_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.gt x0 (UInt256.ofNat 32)) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 468) (x0 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 8284) (x0 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (Benchmarks.CurveVault.Bytecode.decodes_code (t := 400) rfl).drop 43 468 rfl
  have r1 := r0.push1 (UInt256.ofNat 32) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.dup2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.gt d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 8284) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Benchmarks.CurveVault.Bytecode.jumpdest_code (t := 8284) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_468_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.gt x0 (UInt256.ofNat 32)) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 468) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 8284) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_468_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 468. -/
theorem vault_block_468_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.gt x0 (UInt256.ofNat 32)) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 468) (x0 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 476) (x0 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (Benchmarks.CurveVault.Bytecode.decodes_code (t := 400) rfl).drop 43 468 rfl
  have r1 := r0.push1 (UInt256.ofNat 32) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.dup2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.gt d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 8284) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_468_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.gt x0 (UInt256.ofNat 32)) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 468) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 476) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_468_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vault_block_476`. -/
def vault_block_476_stack {mem : ByteArray} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 352) :: (((⟨0⟩ : UInt256) + (memLoad (UInt256.ofNat 288) ((UInt256.ofNat 30512471952665004139033967429211496598118903519306648920024834264573625237504).toByteArray.write 0 ((UInt256.ofNat 16).toByteArray.write 0 ((mem.write x1.toNat mem (UInt256.ofNat 416).toNat (UInt256.ofNat 64).toNat).write (UInt256.ofNat 416).toNat (mem.write x1.toNat mem (UInt256.ofNat 416).toNat (UInt256.ofNat 64).toNat) (UInt256.ofNat 224).toNat (UInt256.ofNat 64).toNat) (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32))) + (memLoad (UInt256.ofNat 224) ((memLoad ((UInt256.ofNat 288) + (UInt256.ofNat 32)) ((UInt256.ofNat 30512471952665004139033967429211496598118903519306648920024834264573625237504).toByteArray.write 0 ((UInt256.ofNat 16).toByteArray.write 0 ((mem.write x1.toNat mem (UInt256.ofNat 416).toNat (UInt256.ofNat 64).toNat).write (UInt256.ofNat 416).toNat (mem.write x1.toNat mem (UInt256.ofNat 416).toNat (UInt256.ofNat 64).toNat) (UInt256.ofNat 224).toNat (UInt256.ofNat 64).toNat) (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 30512471952665004139033967429211496598118903519306648920024834264573625237504).toByteArray.write 0 ((UInt256.ofNat 16).toByteArray.write 0 ((mem.write x1.toNat mem (UInt256.ofNat 416).toNat (UInt256.ofNat 64).toNat).write (UInt256.ofNat 416).toNat (mem.write x1.toNat mem (UInt256.ofNat 416).toNat (UInt256.ofNat 64).toNat) (UInt256.ofNat 224).toNat (UInt256.ofNat 64).toNat) (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32) ((UInt256.ofNat 384) + (⟨0⟩ : UInt256)).toNat 32))) :: R)

/-- Final memory for bytecode block summary `vault_block_476`. -/
def vault_block_476_memory {mem : ByteArray} {x1 : UInt256} : ByteArray :=
  ((((⟨0⟩ : UInt256) + (memLoad (UInt256.ofNat 288) ((UInt256.ofNat 30512471952665004139033967429211496598118903519306648920024834264573625237504).toByteArray.write 0 ((UInt256.ofNat 16).toByteArray.write 0 ((mem.write x1.toNat mem (UInt256.ofNat 416).toNat (UInt256.ofNat 64).toNat).write (UInt256.ofNat 416).toNat (mem.write x1.toNat mem (UInt256.ofNat 416).toNat (UInt256.ofNat 64).toNat) (UInt256.ofNat 224).toNat (UInt256.ofNat 64).toNat) (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32))) + (memLoad (UInt256.ofNat 224) ((memLoad ((UInt256.ofNat 288) + (UInt256.ofNat 32)) ((UInt256.ofNat 30512471952665004139033967429211496598118903519306648920024834264573625237504).toByteArray.write 0 ((UInt256.ofNat 16).toByteArray.write 0 ((mem.write x1.toNat mem (UInt256.ofNat 416).toNat (UInt256.ofNat 64).toNat).write (UInt256.ofNat 416).toNat (mem.write x1.toNat mem (UInt256.ofNat 416).toNat (UInt256.ofNat 64).toNat) (UInt256.ofNat 224).toNat (UInt256.ofNat 64).toNat) (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 30512471952665004139033967429211496598118903519306648920024834264573625237504).toByteArray.write 0 ((UInt256.ofNat 16).toByteArray.write 0 ((mem.write x1.toNat mem (UInt256.ofNat 416).toNat (UInt256.ofNat 64).toNat).write (UInt256.ofNat 416).toNat (mem.write x1.toNat mem (UInt256.ofNat 416).toNat (UInt256.ofNat 64).toNat) (UInt256.ofNat 224).toNat (UInt256.ofNat 64).toNat) (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32) ((UInt256.ofNat 384) + (⟨0⟩ : UInt256)).toNat 32))).toByteArray.write 0 ((memLoad (UInt256.ofNat 256) ((memLoad ((UInt256.ofNat 288) + (UInt256.ofNat 32)) ((UInt256.ofNat 30512471952665004139033967429211496598118903519306648920024834264573625237504).toByteArray.write 0 ((UInt256.ofNat 16).toByteArray.write 0 ((mem.write x1.toNat mem (UInt256.ofNat 416).toNat (UInt256.ofNat 64).toNat).write (UInt256.ofNat 416).toNat (mem.write x1.toNat mem (UInt256.ofNat 416).toNat (UInt256.ofNat 64).toNat) (UInt256.ofNat 224).toNat (UInt256.ofNat 64).toNat) (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 30512471952665004139033967429211496598118903519306648920024834264573625237504).toByteArray.write 0 ((UInt256.ofNat 16).toByteArray.write 0 ((mem.write x1.toNat mem (UInt256.ofNat 416).toNat (UInt256.ofNat 64).toNat).write (UInt256.ofNat 416).toNat (mem.write x1.toNat mem (UInt256.ofNat 416).toNat (UInt256.ofNat 64).toNat) (UInt256.ofNat 224).toNat (UInt256.ofNat 64).toNat) (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32) ((UInt256.ofNat 384) + (⟨0⟩ : UInt256)).toNat 32)).toByteArray.write 0 ((memLoad ((UInt256.ofNat 288) + (UInt256.ofNat 32)) ((UInt256.ofNat 30512471952665004139033967429211496598118903519306648920024834264573625237504).toByteArray.write 0 ((UInt256.ofNat 16).toByteArray.write 0 ((mem.write x1.toNat mem (UInt256.ofNat 416).toNat (UInt256.ofNat 64).toNat).write (UInt256.ofNat 416).toNat (mem.write x1.toNat mem (UInt256.ofNat 416).toNat (UInt256.ofNat 64).toNat) (UInt256.ofNat 224).toNat (UInt256.ofNat 64).toNat) (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 30512471952665004139033967429211496598118903519306648920024834264573625237504).toByteArray.write 0 ((UInt256.ofNat 16).toByteArray.write 0 ((mem.write x1.toNat mem (UInt256.ofNat 416).toNat (UInt256.ofNat 64).toNat).write (UInt256.ofNat 416).toNat (mem.write x1.toNat mem (UInt256.ofNat 416).toNat (UInt256.ofNat 64).toNat) (UInt256.ofNat 224).toNat (UInt256.ofNat 64).toNat) (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32) ((UInt256.ofNat 384) + (⟨0⟩ : UInt256)).toNat 32) ((UInt256.ofNat 384) + ((⟨0⟩ : UInt256) + (memLoad (UInt256.ofNat 288) ((UInt256.ofNat 30512471952665004139033967429211496598118903519306648920024834264573625237504).toByteArray.write 0 ((UInt256.ofNat 16).toByteArray.write 0 ((mem.write x1.toNat mem (UInt256.ofNat 416).toNat (UInt256.ofNat 64).toNat).write (UInt256.ofNat 416).toNat (mem.write x1.toNat mem (UInt256.ofNat 416).toNat (UInt256.ofNat 64).toNat) (UInt256.ofNat 224).toNat (UInt256.ofNat 64).toNat) (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32)))).toNat 32) (UInt256.ofNat 352).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 476. -/
theorem vault_block_476 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 476) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 598) (vault_block_476_stack (mem := mem) (x1 := x1) (R := R)) (vault_block_476_memory (mem := mem) (x1 := x1)) (M (M (M (M (M (M (M (M (M (Mmcopy (Mmcopy aw (UInt256.ofNat 416) x1 (UInt256.ofNat 64)) (UInt256.ofNat 224) (UInt256.ofNat 416) (UInt256.ofNat 64)) (UInt256.ofNat 288) (⟨32⟩ : UInt256)) (UInt256.ofNat 320) (⟨32⟩ : UInt256)) (UInt256.ofNat 288) (⟨32⟩ : UInt256)) ((UInt256.ofNat 288) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 384) + (⟨0⟩ : UInt256)) (⟨32⟩ : UInt256)) (UInt256.ofNat 224) (⟨32⟩ : UInt256)) (UInt256.ofNat 256) (⟨32⟩ : UInt256)) ((UInt256.ofNat 384) + ((⟨0⟩ : UInt256) + (memLoad (UInt256.ofNat 288) ((UInt256.ofNat 30512471952665004139033967429211496598118903519306648920024834264573625237504).toByteArray.write 0 ((UInt256.ofNat 16).toByteArray.write 0 ((mem.write x1.toNat mem (UInt256.ofNat 416).toNat (UInt256.ofNat 64).toNat).write (UInt256.ofNat 416).toNat (mem.write x1.toNat mem (UInt256.ofNat 416).toNat (UInt256.ofNat 64).toNat) (UInt256.ofNat 224).toNat (UInt256.ofNat 64).toNat) (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32)))) (⟨32⟩ : UInt256)) (UInt256.ofNat 352) (⟨32⟩ : UInt256)) rdata σ (k + 64) (C + ((172) + (mcopyExpansionCost aw (UInt256.ofNat 416) x1 (UInt256.ofNat 64)) + (3 + 3 * (((UInt256.ofNat 64).toNat + 31) / 32)) + (mcopyExpansionCost (Mmcopy aw (UInt256.ofNat 416) x1 (UInt256.ofNat 64)) (UInt256.ofNat 224) (UInt256.ofNat 416) (UInt256.ofNat 64)) + (3 + 3 * (((UInt256.ofNat 64).toNat + 31) / 32)) + (memExpansionCost (Mmcopy (Mmcopy aw (UInt256.ofNat 416) x1 (UInt256.ofNat 64)) (UInt256.ofNat 224) (UInt256.ofNat 416) (UInt256.ofNat 64)) (UInt256.ofNat 288) (⟨32⟩ : UInt256)) + (memExpansionCost (M (Mmcopy (Mmcopy aw (UInt256.ofNat 416) x1 (UInt256.ofNat 64)) (UInt256.ofNat 224) (UInt256.ofNat 416) (UInt256.ofNat 64)) (UInt256.ofNat 288) (⟨32⟩ : UInt256)) (UInt256.ofNat 320) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (Mmcopy (Mmcopy aw (UInt256.ofNat 416) x1 (UInt256.ofNat 64)) (UInt256.ofNat 224) (UInt256.ofNat 416) (UInt256.ofNat 64)) (UInt256.ofNat 288) (⟨32⟩ : UInt256)) (UInt256.ofNat 320) (⟨32⟩ : UInt256)) (UInt256.ofNat 288) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (Mmcopy (Mmcopy aw (UInt256.ofNat 416) x1 (UInt256.ofNat 64)) (UInt256.ofNat 224) (UInt256.ofNat 416) (UInt256.ofNat 64)) (UInt256.ofNat 288) (⟨32⟩ : UInt256)) (UInt256.ofNat 320) (⟨32⟩ : UInt256)) (UInt256.ofNat 288) (⟨32⟩ : UInt256)) ((UInt256.ofNat 288) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (Mmcopy (Mmcopy aw (UInt256.ofNat 416) x1 (UInt256.ofNat 64)) (UInt256.ofNat 224) (UInt256.ofNat 416) (UInt256.ofNat 64)) (UInt256.ofNat 288) (⟨32⟩ : UInt256)) (UInt256.ofNat 320) (⟨32⟩ : UInt256)) (UInt256.ofNat 288) (⟨32⟩ : UInt256)) ((UInt256.ofNat 288) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 384) + (⟨0⟩ : UInt256)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (Mmcopy (Mmcopy aw (UInt256.ofNat 416) x1 (UInt256.ofNat 64)) (UInt256.ofNat 224) (UInt256.ofNat 416) (UInt256.ofNat 64)) (UInt256.ofNat 288) (⟨32⟩ : UInt256)) (UInt256.ofNat 320) (⟨32⟩ : UInt256)) (UInt256.ofNat 288) (⟨32⟩ : UInt256)) ((UInt256.ofNat 288) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 384) + (⟨0⟩ : UInt256)) (⟨32⟩ : UInt256)) (UInt256.ofNat 224) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (Mmcopy (Mmcopy aw (UInt256.ofNat 416) x1 (UInt256.ofNat 64)) (UInt256.ofNat 224) (UInt256.ofNat 416) (UInt256.ofNat 64)) (UInt256.ofNat 288) (⟨32⟩ : UInt256)) (UInt256.ofNat 320) (⟨32⟩ : UInt256)) (UInt256.ofNat 288) (⟨32⟩ : UInt256)) ((UInt256.ofNat 288) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 384) + (⟨0⟩ : UInt256)) (⟨32⟩ : UInt256)) (UInt256.ofNat 224) (⟨32⟩ : UInt256)) (UInt256.ofNat 256) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (Mmcopy (Mmcopy aw (UInt256.ofNat 416) x1 (UInt256.ofNat 64)) (UInt256.ofNat 224) (UInt256.ofNat 416) (UInt256.ofNat 64)) (UInt256.ofNat 288) (⟨32⟩ : UInt256)) (UInt256.ofNat 320) (⟨32⟩ : UInt256)) (UInt256.ofNat 288) (⟨32⟩ : UInt256)) ((UInt256.ofNat 288) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 384) + (⟨0⟩ : UInt256)) (⟨32⟩ : UInt256)) (UInt256.ofNat 224) (⟨32⟩ : UInt256)) (UInt256.ofNat 256) (⟨32⟩ : UInt256)) ((UInt256.ofNat 384) + ((⟨0⟩ : UInt256) + (memLoad (UInt256.ofNat 288) ((UInt256.ofNat 30512471952665004139033967429211496598118903519306648920024834264573625237504).toByteArray.write 0 ((UInt256.ofNat 16).toByteArray.write 0 ((mem.write x1.toNat mem (UInt256.ofNat 416).toNat (UInt256.ofNat 64).toNat).write (UInt256.ofNat 416).toNat (mem.write x1.toNat mem (UInt256.ofNat 416).toNat (UInt256.ofNat 64).toNat) (UInt256.ofNat 224).toNat (UInt256.ofNat 64).toNat) (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32)))) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M (Mmcopy (Mmcopy aw (UInt256.ofNat 416) x1 (UInt256.ofNat 64)) (UInt256.ofNat 224) (UInt256.ofNat 416) (UInt256.ofNat 64)) (UInt256.ofNat 288) (⟨32⟩ : UInt256)) (UInt256.ofNat 320) (⟨32⟩ : UInt256)) (UInt256.ofNat 288) (⟨32⟩ : UInt256)) ((UInt256.ofNat 288) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 384) + (⟨0⟩ : UInt256)) (⟨32⟩ : UInt256)) (UInt256.ofNat 224) (⟨32⟩ : UInt256)) (UInt256.ofNat 256) (⟨32⟩ : UInt256)) ((UInt256.ofNat 384) + ((⟨0⟩ : UInt256) + (memLoad (UInt256.ofNat 288) ((UInt256.ofNat 30512471952665004139033967429211496598118903519306648920024834264573625237504).toByteArray.write 0 ((UInt256.ofNat 16).toByteArray.write 0 ((mem.write x1.toNat mem (UInt256.ofNat 416).toNat (UInt256.ofNat 64).toNat).write (UInt256.ofNat 416).toNat (mem.write x1.toNat mem (UInt256.ofNat 416).toNat (UInt256.ofNat 64).toNat) (UInt256.ofNat 224).toNat (UInt256.ofNat 64).toNat) (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32)))) (⟨32⟩ : UInt256)) (UInt256.ofNat 352) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Benchmarks.CurveVault.Bytecode.decodes_code (t := 400) rfl).drop 48 476 rfl
  have r1 := r0.pop d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 416) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := RD.genMcopy r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.pop d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.pop d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (UInt256.ofNat 416) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.swap1 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.pop d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (UInt256.ofNat 64) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.dup2 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 224) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := RD.genMcopy r13 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.pop d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push0 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (UInt256.ofNat 16) d16.head (by evm_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.push2 (UInt256.ofNat 288) d17.head (by evm_ov)
  have d18 := d17.next 3 rfl
  have r19 := RD.genMstore r18 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.pushConst (UInt256.ofNat 30512471952665004139033967429211496598118903519306648920024834264573625237504) (width := 32) (op := .PUSH32) (by decide) d19.head (by evm_ov)
  have d20 := d19.next (Nat.succ 32) rfl
  have r21 := r20.push2 (UInt256.ofNat 320) d20.head (by evm_ov)
  have d21 := d20.next 3 rfl
  have r22 := RD.genMstore r21 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.push2 (UInt256.ofNat 288) d22.head (by evm_ov)
  have d23 := d22.next 3 rfl
  have r24 := r23.dup1 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := RD.genMload r24 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.push1 (UInt256.ofNat 32) d25.head (by evm_ov)
  have d26 := d25.next 2 rfl
  have r27 := r26.dup3 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.add d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.dup4 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.push2 (UInt256.ofNat 384) d29.head (by evm_ov)
  have d30 := d29.next 3 rfl
  have r31 := r30.add d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.dup2 d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := RD.genMload r32 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.dup2 d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := RD.genMstore r34 d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.pop d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.pop d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.dup1 d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.dup4 d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.add d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.swap3 d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.pop d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.pop d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.pop d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.push1 (UInt256.ofNat 224) d44.head (by evm_ov)
  have d45 := d44.next 2 rfl
  have r46 := RD.genMload r45 d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.dup2 d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := r47.push2 (UInt256.ofNat 384) d47.head (by evm_ov)
  have d48 := d47.next 3 rfl
  have r49 := r48.add d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := r49.push2 (UInt256.ofNat 256) d49.head (by evm_ov)
  have d50 := d49.next 3 rfl
  have r51 := RD.genMload r50 d50.head (by evm_ov)
  have d51 := d50.next 1 rfl
  have r52 := r51.dup2 d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := RD.genMstore r52 d52.head (by evm_ov)
  have d53 := d52.next 1 rfl
  have r54 := r53.pop d53.head (by evm_ov)
  have d54 := d53.next 1 rfl
  have r55 := r54.dup1 d54.head (by evm_ov)
  have d55 := d54.next 1 rfl
  have r56 := r55.dup3 d55.head (by evm_ov)
  have d56 := d55.next 1 rfl
  have r57 := r56.add d56.head (by evm_ov)
  have d57 := d56.next 1 rfl
  have r58 := r57.swap2 d57.head (by evm_ov)
  have d58 := d57.next 1 rfl
  have r59 := r58.pop d58.head (by evm_ov)
  have d59 := d58.next 1 rfl
  have r60 := r59.pop d59.head (by evm_ov)
  have d60 := d59.next 1 rfl
  have r61 := r60.dup1 d60.head (by evm_ov)
  have d61 := d60.next 1 rfl
  have r62 := r61.push2 (UInt256.ofNat 352) d61.head (by evm_ov)
  have d62 := d61.next 3 rfl
  have r63 := RD.genMstore r62 d62.head (by evm_ov)
  have d63 := d62.next 1 rfl
  have r64 := r63.push2 (UInt256.ofNat 352) d63.head (by evm_ov)
  exact RD.normalizeCounters r64 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_476_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 476) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 598) (vault_block_476_stack (mem := mem) (x1 := x1) (R := R)) (vault_block_476_memory (mem := mem) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_476 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vault_block_598_taken`. -/
def vault_block_598_taken_stack {mem : ByteArray} {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftRight ((UInt256.ofNat 31) + ((memLoad x0 mem) + (UInt256.ofNat 32))) (UInt256.ofNat 5)) :: (⟨0⟩ : UInt256) :: ((memLoad x0 mem) + (UInt256.ofNat 32)) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 598. -/
theorem vault_block_598_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.shiftRight ((UInt256.ofNat 31) + ((memLoad x0 mem) + (UInt256.ofNat 32))) (UInt256.ofNat 5)) (UInt256.ofNat 3)) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 598) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 8284) (vault_block_598_taken_stack (mem := mem) (x0 := x0) (R := R)) mem (M aw x0 (⟨32⟩ : UInt256)) rdata σ (k + 17) (C + ((56) + (memExpansionCost aw x0 (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Benchmarks.CurveVault.Bytecode.decodes_code (t := 400) rfl).drop 112 598 rfl
  have r1 := r0.swap1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 32) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.dup2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := RD.genMload r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.add d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push0 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup2 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 31) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (UInt256.ofNat 5) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.shr d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 3) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.dup2 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.gt d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push2 (UInt256.ofNat 8284) d15.head (by evm_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.jumpiT d16.head hcond (Benchmarks.CurveVault.Bytecode.jumpdest_code (t := 8284) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r17 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_598_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.shiftRight ((UInt256.ofNat 31) + ((memLoad x0 mem) + (UInt256.ofNat 32))) (UInt256.ofNat 5)) (UInt256.ofNat 3)) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 598) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 8284) (vault_block_598_taken_stack (mem := mem) (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_598_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vault_block_598_fallthrough`. -/
def vault_block_598_fallthrough_stack {mem : ByteArray} {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftRight ((UInt256.ofNat 31) + ((memLoad x0 mem) + (UInt256.ofNat 32))) (UInt256.ofNat 5)) :: (⟨0⟩ : UInt256) :: ((memLoad x0 mem) + (UInt256.ofNat 32)) :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 598. -/
theorem vault_block_598_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.shiftRight ((UInt256.ofNat 31) + ((memLoad x0 mem) + (UInt256.ofNat 32))) (UInt256.ofNat 5)) (UInt256.ofNat 3)) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 598) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 621) (vault_block_598_fallthrough_stack (mem := mem) (x0 := x0) (R := R)) mem (M aw x0 (⟨32⟩ : UInt256)) rdata σ (k + 17) (C + ((56) + (memExpansionCost aw x0 (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Benchmarks.CurveVault.Bytecode.decodes_code (t := 400) rfl).drop 112 598 rfl
  have r1 := r0.swap1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 32) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.dup2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := RD.genMload r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.add d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push0 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup2 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 31) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (UInt256.ofNat 5) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.shr d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 3) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.dup2 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.gt d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push2 (UInt256.ofNat 8284) d15.head (by evm_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.jumpiNT d16.head hcond (by evm_ov)
  exact RD.normalizeCounters r17 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_598_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.shiftRight ((UInt256.ofNat 31) + ((memLoad x0 mem) + (UInt256.ofNat 32))) (UInt256.ofNat 5)) (UInt256.ofNat 3)) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 598) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 621) (vault_block_598_fallthrough_stack (mem := mem) (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_598_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 621. -/
theorem vault_block_621_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero x0) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 621) (x0 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 651) (x0 :: R) mem aw rdata σ (k + 4) (C + ((19))) := by
  let r0 := h
  have d0 := (Benchmarks.CurveVault.Bytecode.decodes_code (t := 400) rfl).drop 129 621 rfl
  have r1 := r0.dup1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.iszero d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 651) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.jumpiT d3.head hcond (Benchmarks.CurveVault.Bytecode.jumpdest_code (t := 651) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r4 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_621_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero x0) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 621) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 651) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_621_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 621. -/
theorem vault_block_621_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero x0) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 621) (x0 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 627) (x0 :: R) mem aw rdata σ (k + 4) (C + ((19))) := by
  let r0 := h
  have d0 := (Benchmarks.CurveVault.Bytecode.decodes_code (t := 400) rfl).drop 129 621 rfl
  have r1 := r0.dup1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.iszero d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 651) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.jumpiNT d3.head hcond (by evm_ov)
  exact RD.normalizeCounters r4 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_621_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero x0) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 621) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 627) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_621_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vault_block_627`. -/
def vault_block_627_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  (x1 :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 627. -/
theorem vault_block_627 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 627) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 628) (vault_block_627_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 1) (C + ((3))) := by
  let r0 := h
  have d0 := (Benchmarks.CurveVault.Bytecode.decodes_code (t := 400) rfl).drop 133 627 rfl
  have r1 := r0.swap1 d0.head (by evm_ov)
  exact RD.normalizeCounters r1 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_627_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 627) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 628) (vault_block_627_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_627 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vault_block_628_taken`. -/
def vault_block_628_taken_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  (((UInt256.ofNat 1) + x0) :: x1 :: x2 :: x3 :: R)

/-- Automatically generated RD summary for bytecode block at pc 628. -/
theorem vault_block_628_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hperm : ee.perm = true)
    (hcond : (UInt256.xor ((UInt256.ofNat 1) + x0) x1) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 628) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 628) (vault_block_628_taken_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) mem (M aw (x3 + (UInt256.shiftLeft x0 (UInt256.ofNat 5))) (⟨32⟩ : UInt256)) rdata (sstoreAccountMap ee.codeOwner σ ((UInt256.ofNat 6) + x0) (memLoad (x3 + (UInt256.shiftLeft x0 (UInt256.ofNat 5))) mem)) k' C' := by
  let r0 := h
  have d0 := Benchmarks.CurveVault.Bytecode.decodes_code (t := 628) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 5) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.shl d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup5 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.add d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := RD.genMload r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup2 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 6) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  obtain ⟨_, _, r11⟩ := RD.sstore r10 hperm d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 1) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.add d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup2 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup2 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.xor d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push2 (UInt256.ofNat 628) d16.head (by evm_ov)
  have d17 := d16.next 3 rfl
  have r18 := r17.jumpiT d17.head hcond (Benchmarks.CurveVault.Bytecode.jumpdest_code (t := 628) rfl rfl) (by evm_ov)
  exact ⟨_, _, r18⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_628_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hperm : ee.perm = true)
    (hcond : (UInt256.xor ((UInt256.ofNat 1) + x0) x1) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 628) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 628) (vault_block_628_taken_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) mem aw' rdata (sstoreAccountMap ee.codeOwner σ ((UInt256.ofNat 6) + x0) (memLoad (x3 + (UInt256.shiftLeft x0 (UInt256.ofNat 5))) mem)) k' C' := by
  obtain ⟨k0, C0, h0⟩ := vault_block_628_taken hstack hperm hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vault_block_628_fallthrough`. -/
def vault_block_628_fallthrough_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  (((UInt256.ofNat 1) + x0) :: x1 :: x2 :: x3 :: R)

/-- Automatically generated RD summary for bytecode block at pc 628. -/
theorem vault_block_628_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hperm : ee.perm = true)
    (hcond : (UInt256.xor ((UInt256.ofNat 1) + x0) x1) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 628) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 651) (vault_block_628_fallthrough_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) mem (M aw (x3 + (UInt256.shiftLeft x0 (UInt256.ofNat 5))) (⟨32⟩ : UInt256)) rdata (sstoreAccountMap ee.codeOwner σ ((UInt256.ofNat 6) + x0) (memLoad (x3 + (UInt256.shiftLeft x0 (UInt256.ofNat 5))) mem)) k' C' := by
  let r0 := h
  have d0 := Benchmarks.CurveVault.Bytecode.decodes_code (t := 628) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 5) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.shl d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup5 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.add d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := RD.genMload r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup2 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 6) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  obtain ⟨_, _, r11⟩ := RD.sstore r10 hperm d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 1) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.add d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup2 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup2 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.xor d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push2 (UInt256.ofNat 628) d16.head (by evm_ov)
  have d17 := d16.next 3 rfl
  have r18 := r17.jumpiNT d17.head hcond (by evm_ov)
  exact ⟨_, _, r18⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_628_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hperm : ee.perm = true)
    (hcond : (UInt256.xor ((UInt256.ofNat 1) + x0) x1) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 628) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 651) (vault_block_628_fallthrough_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) mem aw' rdata (sstoreAccountMap ee.codeOwner σ ((UInt256.ofNat 6) + x0) (memLoad (x3 + (UInt256.shiftLeft x0 (UInt256.ofNat 5))) mem)) k' C' := by
  obtain ⟨k0, C0, h0⟩ := vault_block_628_fallthrough hstack hperm hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vault_block_651`. -/
def vault_block_651_stack {mem : ByteArray} {R : List UInt256} : List UInt256 :=
  (((UInt256.ofNat 31) + ((memLoad (UInt256.ofNat 352) ((((⟨0⟩ : UInt256) + (memLoad (UInt256.ofNat 288) ((UInt256.ofNat 44987459963387221799849920963916191249999394982247009911692337097312684736512).toByteArray.write 0 ((UInt256.ofNat 2).toByteArray.write 0 mem (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32))) + (memLoad (UInt256.ofNat 224) ((memLoad ((UInt256.ofNat 288) + (UInt256.ofNat 32)) ((UInt256.ofNat 44987459963387221799849920963916191249999394982247009911692337097312684736512).toByteArray.write 0 ((UInt256.ofNat 2).toByteArray.write 0 mem (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 44987459963387221799849920963916191249999394982247009911692337097312684736512).toByteArray.write 0 ((UInt256.ofNat 2).toByteArray.write 0 mem (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32) ((UInt256.ofNat 384) + (⟨0⟩ : UInt256)).toNat 32))).toByteArray.write 0 ((memLoad (UInt256.ofNat 256) ((memLoad ((UInt256.ofNat 288) + (UInt256.ofNat 32)) ((UInt256.ofNat 44987459963387221799849920963916191249999394982247009911692337097312684736512).toByteArray.write 0 ((UInt256.ofNat 2).toByteArray.write 0 mem (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 44987459963387221799849920963916191249999394982247009911692337097312684736512).toByteArray.write 0 ((UInt256.ofNat 2).toByteArray.write 0 mem (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32) ((UInt256.ofNat 384) + (⟨0⟩ : UInt256)).toNat 32)).toByteArray.write 0 ((memLoad ((UInt256.ofNat 288) + (UInt256.ofNat 32)) ((UInt256.ofNat 44987459963387221799849920963916191249999394982247009911692337097312684736512).toByteArray.write 0 ((UInt256.ofNat 2).toByteArray.write 0 mem (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 44987459963387221799849920963916191249999394982247009911692337097312684736512).toByteArray.write 0 ((UInt256.ofNat 2).toByteArray.write 0 mem (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32) ((UInt256.ofNat 384) + (⟨0⟩ : UInt256)).toNat 32) ((UInt256.ofNat 384) + ((⟨0⟩ : UInt256) + (memLoad (UInt256.ofNat 288) ((UInt256.ofNat 44987459963387221799849920963916191249999394982247009911692337097312684736512).toByteArray.write 0 ((UInt256.ofNat 2).toByteArray.write 0 mem (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32)))).toNat 32) (UInt256.ofNat 352).toNat 32)) + (UInt256.ofNat 32))) :: (⟨0⟩ : UInt256) :: ((memLoad (UInt256.ofNat 352) ((((⟨0⟩ : UInt256) + (memLoad (UInt256.ofNat 288) ((UInt256.ofNat 44987459963387221799849920963916191249999394982247009911692337097312684736512).toByteArray.write 0 ((UInt256.ofNat 2).toByteArray.write 0 mem (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32))) + (memLoad (UInt256.ofNat 224) ((memLoad ((UInt256.ofNat 288) + (UInt256.ofNat 32)) ((UInt256.ofNat 44987459963387221799849920963916191249999394982247009911692337097312684736512).toByteArray.write 0 ((UInt256.ofNat 2).toByteArray.write 0 mem (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 44987459963387221799849920963916191249999394982247009911692337097312684736512).toByteArray.write 0 ((UInt256.ofNat 2).toByteArray.write 0 mem (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32) ((UInt256.ofNat 384) + (⟨0⟩ : UInt256)).toNat 32))).toByteArray.write 0 ((memLoad (UInt256.ofNat 256) ((memLoad ((UInt256.ofNat 288) + (UInt256.ofNat 32)) ((UInt256.ofNat 44987459963387221799849920963916191249999394982247009911692337097312684736512).toByteArray.write 0 ((UInt256.ofNat 2).toByteArray.write 0 mem (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 44987459963387221799849920963916191249999394982247009911692337097312684736512).toByteArray.write 0 ((UInt256.ofNat 2).toByteArray.write 0 mem (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32) ((UInt256.ofNat 384) + (⟨0⟩ : UInt256)).toNat 32)).toByteArray.write 0 ((memLoad ((UInt256.ofNat 288) + (UInt256.ofNat 32)) ((UInt256.ofNat 44987459963387221799849920963916191249999394982247009911692337097312684736512).toByteArray.write 0 ((UInt256.ofNat 2).toByteArray.write 0 mem (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 44987459963387221799849920963916191249999394982247009911692337097312684736512).toByteArray.write 0 ((UInt256.ofNat 2).toByteArray.write 0 mem (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32) ((UInt256.ofNat 384) + (⟨0⟩ : UInt256)).toNat 32) ((UInt256.ofNat 384) + ((⟨0⟩ : UInt256) + (memLoad (UInt256.ofNat 288) ((UInt256.ofNat 44987459963387221799849920963916191249999394982247009911692337097312684736512).toByteArray.write 0 ((UInt256.ofNat 2).toByteArray.write 0 mem (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32)))).toNat 32) (UInt256.ofNat 352).toNat 32)) + (UInt256.ofNat 32)) :: (UInt256.ofNat 352) :: R)

/-- Final memory for bytecode block summary `vault_block_651`. -/
def vault_block_651_memory {mem : ByteArray} : ByteArray :=
  ((((⟨0⟩ : UInt256) + (memLoad (UInt256.ofNat 288) ((UInt256.ofNat 44987459963387221799849920963916191249999394982247009911692337097312684736512).toByteArray.write 0 ((UInt256.ofNat 2).toByteArray.write 0 mem (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32))) + (memLoad (UInt256.ofNat 224) ((memLoad ((UInt256.ofNat 288) + (UInt256.ofNat 32)) ((UInt256.ofNat 44987459963387221799849920963916191249999394982247009911692337097312684736512).toByteArray.write 0 ((UInt256.ofNat 2).toByteArray.write 0 mem (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 44987459963387221799849920963916191249999394982247009911692337097312684736512).toByteArray.write 0 ((UInt256.ofNat 2).toByteArray.write 0 mem (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32) ((UInt256.ofNat 384) + (⟨0⟩ : UInt256)).toNat 32))).toByteArray.write 0 ((memLoad (UInt256.ofNat 256) ((memLoad ((UInt256.ofNat 288) + (UInt256.ofNat 32)) ((UInt256.ofNat 44987459963387221799849920963916191249999394982247009911692337097312684736512).toByteArray.write 0 ((UInt256.ofNat 2).toByteArray.write 0 mem (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 44987459963387221799849920963916191249999394982247009911692337097312684736512).toByteArray.write 0 ((UInt256.ofNat 2).toByteArray.write 0 mem (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32) ((UInt256.ofNat 384) + (⟨0⟩ : UInt256)).toNat 32)).toByteArray.write 0 ((memLoad ((UInt256.ofNat 288) + (UInt256.ofNat 32)) ((UInt256.ofNat 44987459963387221799849920963916191249999394982247009911692337097312684736512).toByteArray.write 0 ((UInt256.ofNat 2).toByteArray.write 0 mem (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 44987459963387221799849920963916191249999394982247009911692337097312684736512).toByteArray.write 0 ((UInt256.ofNat 2).toByteArray.write 0 mem (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32) ((UInt256.ofNat 384) + (⟨0⟩ : UInt256)).toNat 32) ((UInt256.ofNat 384) + ((⟨0⟩ : UInt256) + (memLoad (UInt256.ofNat 288) ((UInt256.ofNat 44987459963387221799849920963916191249999394982247009911692337097312684736512).toByteArray.write 0 ((UInt256.ofNat 2).toByteArray.write 0 mem (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32)))).toNat 32) (UInt256.ofNat 352).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 651. -/
theorem vault_block_651 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 651) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 768) (vault_block_651_stack (mem := mem) (R := R)) (vault_block_651_memory (mem := mem)) (M (M (M (M (M (M (M (M (M (M aw (UInt256.ofNat 288) (⟨32⟩ : UInt256)) (UInt256.ofNat 320) (⟨32⟩ : UInt256)) (UInt256.ofNat 288) (⟨32⟩ : UInt256)) ((UInt256.ofNat 288) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 384) + (⟨0⟩ : UInt256)) (⟨32⟩ : UInt256)) (UInt256.ofNat 224) (⟨32⟩ : UInt256)) (UInt256.ofNat 256) (⟨32⟩ : UInt256)) ((UInt256.ofNat 384) + ((⟨0⟩ : UInt256) + (memLoad (UInt256.ofNat 288) ((UInt256.ofNat 44987459963387221799849920963916191249999394982247009911692337097312684736512).toByteArray.write 0 ((UInt256.ofNat 2).toByteArray.write 0 mem (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32)))) (⟨32⟩ : UInt256)) (UInt256.ofNat 352) (⟨32⟩ : UInt256)) (UInt256.ofNat 352) (⟨32⟩ : UInt256)) rdata σ (k + 64) (C + ((175) + (memExpansionCost aw (UInt256.ofNat 288) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 288) (⟨32⟩ : UInt256)) (UInt256.ofNat 320) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 288) (⟨32⟩ : UInt256)) (UInt256.ofNat 320) (⟨32⟩ : UInt256)) (UInt256.ofNat 288) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw (UInt256.ofNat 288) (⟨32⟩ : UInt256)) (UInt256.ofNat 320) (⟨32⟩ : UInt256)) (UInt256.ofNat 288) (⟨32⟩ : UInt256)) ((UInt256.ofNat 288) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M aw (UInt256.ofNat 288) (⟨32⟩ : UInt256)) (UInt256.ofNat 320) (⟨32⟩ : UInt256)) (UInt256.ofNat 288) (⟨32⟩ : UInt256)) ((UInt256.ofNat 288) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 384) + (⟨0⟩ : UInt256)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw (UInt256.ofNat 288) (⟨32⟩ : UInt256)) (UInt256.ofNat 320) (⟨32⟩ : UInt256)) (UInt256.ofNat 288) (⟨32⟩ : UInt256)) ((UInt256.ofNat 288) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 384) + (⟨0⟩ : UInt256)) (⟨32⟩ : UInt256)) (UInt256.ofNat 224) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M aw (UInt256.ofNat 288) (⟨32⟩ : UInt256)) (UInt256.ofNat 320) (⟨32⟩ : UInt256)) (UInt256.ofNat 288) (⟨32⟩ : UInt256)) ((UInt256.ofNat 288) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 384) + (⟨0⟩ : UInt256)) (⟨32⟩ : UInt256)) (UInt256.ofNat 224) (⟨32⟩ : UInt256)) (UInt256.ofNat 256) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M aw (UInt256.ofNat 288) (⟨32⟩ : UInt256)) (UInt256.ofNat 320) (⟨32⟩ : UInt256)) (UInt256.ofNat 288) (⟨32⟩ : UInt256)) ((UInt256.ofNat 288) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 384) + (⟨0⟩ : UInt256)) (⟨32⟩ : UInt256)) (UInt256.ofNat 224) (⟨32⟩ : UInt256)) (UInt256.ofNat 256) (⟨32⟩ : UInt256)) ((UInt256.ofNat 384) + ((⟨0⟩ : UInt256) + (memLoad (UInt256.ofNat 288) ((UInt256.ofNat 44987459963387221799849920963916191249999394982247009911692337097312684736512).toByteArray.write 0 ((UInt256.ofNat 2).toByteArray.write 0 mem (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32)))) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M aw (UInt256.ofNat 288) (⟨32⟩ : UInt256)) (UInt256.ofNat 320) (⟨32⟩ : UInt256)) (UInt256.ofNat 288) (⟨32⟩ : UInt256)) ((UInt256.ofNat 288) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 384) + (⟨0⟩ : UInt256)) (⟨32⟩ : UInt256)) (UInt256.ofNat 224) (⟨32⟩ : UInt256)) (UInt256.ofNat 256) (⟨32⟩ : UInt256)) ((UInt256.ofNat 384) + ((⟨0⟩ : UInt256) + (memLoad (UInt256.ofNat 288) ((UInt256.ofNat 44987459963387221799849920963916191249999394982247009911692337097312684736512).toByteArray.write 0 ((UInt256.ofNat 2).toByteArray.write 0 mem (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32)))) (⟨32⟩ : UInt256)) (UInt256.ofNat 352) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M (M aw (UInt256.ofNat 288) (⟨32⟩ : UInt256)) (UInt256.ofNat 320) (⟨32⟩ : UInt256)) (UInt256.ofNat 288) (⟨32⟩ : UInt256)) ((UInt256.ofNat 288) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 384) + (⟨0⟩ : UInt256)) (⟨32⟩ : UInt256)) (UInt256.ofNat 224) (⟨32⟩ : UInt256)) (UInt256.ofNat 256) (⟨32⟩ : UInt256)) ((UInt256.ofNat 384) + ((⟨0⟩ : UInt256) + (memLoad (UInt256.ofNat 288) ((UInt256.ofNat 44987459963387221799849920963916191249999394982247009911692337097312684736512).toByteArray.write 0 ((UInt256.ofNat 2).toByteArray.write 0 mem (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32)))) (⟨32⟩ : UInt256)) (UInt256.ofNat 352) (⟨32⟩ : UInt256)) (UInt256.ofNat 352) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.CurveVault.Bytecode.decodes_code (t := 651) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push0 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 2) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push2 (UInt256.ofNat 288) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := RD.genMstore r8 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.pushConst (UInt256.ofNat 44987459963387221799849920963916191249999394982247009911692337097312684736512) (width := 32) (op := .PUSH32) (by decide) d9.head (by evm_ov)
  have d10 := d9.next (Nat.succ 32) rfl
  have r11 := r10.push2 (UInt256.ofNat 320) d10.head (by evm_ov)
  have d11 := d10.next 3 rfl
  have r12 := RD.genMstore r11 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push2 (UInt256.ofNat 288) d12.head (by evm_ov)
  have d13 := d12.next 3 rfl
  have r14 := r13.dup1 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := RD.genMload r14 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push1 (UInt256.ofNat 32) d15.head (by evm_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.dup3 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.add d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.dup4 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.push2 (UInt256.ofNat 384) d19.head (by evm_ov)
  have d20 := d19.next 3 rfl
  have r21 := r20.add d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.dup2 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := RD.genMload r22 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.dup2 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := RD.genMstore r24 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.pop d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.pop d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.dup1 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.dup4 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.add d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.swap3 d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.pop d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.pop d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.pop d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.push1 (UInt256.ofNat 224) d34.head (by evm_ov)
  have d35 := d34.next 2 rfl
  have r36 := RD.genMload r35 d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.dup2 d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.push2 (UInt256.ofNat 384) d37.head (by evm_ov)
  have d38 := d37.next 3 rfl
  have r39 := r38.add d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.push2 (UInt256.ofNat 256) d39.head (by evm_ov)
  have d40 := d39.next 3 rfl
  have r41 := RD.genMload r40 d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.dup2 d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := RD.genMstore r42 d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.pop d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.dup1 d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := r45.dup3 d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.add d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := r47.swap2 d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  have r49 := r48.pop d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := r49.pop d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := r50.dup1 d50.head (by evm_ov)
  have d51 := d50.next 1 rfl
  have r52 := r51.push2 (UInt256.ofNat 352) d51.head (by evm_ov)
  have d52 := d51.next 3 rfl
  have r53 := RD.genMstore r52 d52.head (by evm_ov)
  have d53 := d52.next 1 rfl
  have r54 := r53.push2 (UInt256.ofNat 352) d53.head (by evm_ov)
  have d54 := d53.next 3 rfl
  have r55 := r54.swap1 d54.head (by evm_ov)
  have d55 := d54.next 1 rfl
  have r56 := r55.pop d55.head (by evm_ov)
  have d56 := d55.next 1 rfl
  have r57 := r56.push1 (UInt256.ofNat 32) d56.head (by evm_ov)
  have d57 := d56.next 2 rfl
  have r58 := r57.dup2 d57.head (by evm_ov)
  have d58 := d57.next 1 rfl
  have r59 := RD.genMload r58 d58.head (by evm_ov)
  have d59 := d58.next 1 rfl
  have r60 := r59.add d59.head (by evm_ov)
  have d60 := d59.next 1 rfl
  have r61 := r60.push0 d60.head (by evm_ov)
  have d61 := d60.next 1 rfl
  have r62 := r61.dup2 d61.head (by evm_ov)
  have d62 := d61.next 1 rfl
  have r63 := r62.push1 (UInt256.ofNat 31) d62.head (by evm_ov)
  have d63 := d62.next 2 rfl
  have r64 := r63.add d63.head (by evm_ov)
  exact RD.normalizeCounters r64 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_651_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 651) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 768) (vault_block_651_stack (mem := mem) (R := R)) (vault_block_651_memory (mem := mem)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_651 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vault_block_768_taken`. -/
def vault_block_768_taken_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftRight x0 (UInt256.ofNat 5)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 768. -/
theorem vault_block_768_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.shiftRight x0 (UInt256.ofNat 5)) (UInt256.ofNat 3)) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 768) (x0 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 8284) (vault_block_768_taken_stack (x0 := x0) (R := R)) mem aw rdata σ (k + 7) (C + ((28))) := by
  let r0 := h
  have d0 := (Benchmarks.CurveVault.Bytecode.decodes_code (t := 651) rfl).drop 64 768 rfl
  have r1 := r0.push1 (UInt256.ofNat 5) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.shr d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 3) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.dup2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.gt d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 8284) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (Benchmarks.CurveVault.Bytecode.jumpdest_code (t := 8284) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_768_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.shiftRight x0 (UInt256.ofNat 5)) (UInt256.ofNat 3)) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 768) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 8284) (vault_block_768_taken_stack (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_768_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vault_block_768_fallthrough`. -/
def vault_block_768_fallthrough_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftRight x0 (UInt256.ofNat 5)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 768. -/
theorem vault_block_768_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.shiftRight x0 (UInt256.ofNat 5)) (UInt256.ofNat 3)) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 768) (x0 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 779) (vault_block_768_fallthrough_stack (x0 := x0) (R := R)) mem aw rdata σ (k + 7) (C + ((28))) := by
  let r0 := h
  have d0 := (Benchmarks.CurveVault.Bytecode.decodes_code (t := 651) rfl).drop 64 768 rfl
  have r1 := r0.push1 (UInt256.ofNat 5) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.shr d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 3) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.dup2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.gt d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 8284) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_768_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.shiftRight x0 (UInt256.ofNat 5)) (UInt256.ofNat 3)) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 768) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 779) (vault_block_768_fallthrough_stack (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_768_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 779. -/
theorem vault_block_779_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero x0) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 779) (x0 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 809) (x0 :: R) mem aw rdata σ (k + 4) (C + ((19))) := by
  let r0 := h
  have d0 := (Benchmarks.CurveVault.Bytecode.decodes_code (t := 651) rfl).drop 71 779 rfl
  have r1 := r0.dup1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.iszero d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 809) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.jumpiT d3.head hcond (Benchmarks.CurveVault.Bytecode.jumpdest_code (t := 809) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r4 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_779_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero x0) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 779) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 809) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_779_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 779. -/
theorem vault_block_779_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero x0) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 779) (x0 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 785) (x0 :: R) mem aw rdata σ (k + 4) (C + ((19))) := by
  let r0 := h
  have d0 := (Benchmarks.CurveVault.Bytecode.decodes_code (t := 651) rfl).drop 71 779 rfl
  have r1 := r0.dup1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.iszero d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 809) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.jumpiNT d3.head hcond (by evm_ov)
  exact RD.normalizeCounters r4 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_779_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero x0) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 779) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 785) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_779_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vault_block_785`. -/
def vault_block_785_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  (x1 :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 785. -/
theorem vault_block_785 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 785) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 786) (vault_block_785_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 1) (C + ((3))) := by
  let r0 := h
  have d0 := (Benchmarks.CurveVault.Bytecode.decodes_code (t := 651) rfl).drop 75 785 rfl
  have r1 := r0.swap1 d0.head (by evm_ov)
  exact RD.normalizeCounters r1 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_785_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 785) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 786) (vault_block_785_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_785 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vault_block_786_taken`. -/
def vault_block_786_taken_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  (((UInt256.ofNat 1) + x0) :: x1 :: x2 :: x3 :: R)

/-- Automatically generated RD summary for bytecode block at pc 786. -/
theorem vault_block_786_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hperm : ee.perm = true)
    (hcond : (UInt256.xor ((UInt256.ofNat 1) + x0) x1) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 786) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 786) (vault_block_786_taken_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) mem (M aw (x3 + (UInt256.shiftLeft x0 (UInt256.ofNat 5))) (⟨32⟩ : UInt256)) rdata (sstoreAccountMap ee.codeOwner σ ((UInt256.ofNat 9) + x0) (memLoad (x3 + (UInt256.shiftLeft x0 (UInt256.ofNat 5))) mem)) k' C' := by
  let r0 := h
  have d0 := Benchmarks.CurveVault.Bytecode.decodes_code (t := 786) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 5) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.shl d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup5 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.add d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := RD.genMload r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup2 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 9) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  obtain ⟨_, _, r11⟩ := RD.sstore r10 hperm d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 1) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.add d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup2 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup2 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.xor d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push2 (UInt256.ofNat 786) d16.head (by evm_ov)
  have d17 := d16.next 3 rfl
  have r18 := r17.jumpiT d17.head hcond (Benchmarks.CurveVault.Bytecode.jumpdest_code (t := 786) rfl rfl) (by evm_ov)
  exact ⟨_, _, r18⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_786_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hperm : ee.perm = true)
    (hcond : (UInt256.xor ((UInt256.ofNat 1) + x0) x1) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 786) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 786) (vault_block_786_taken_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) mem aw' rdata (sstoreAccountMap ee.codeOwner σ ((UInt256.ofNat 9) + x0) (memLoad (x3 + (UInt256.shiftLeft x0 (UInt256.ofNat 5))) mem)) k' C' := by
  obtain ⟨k0, C0, h0⟩ := vault_block_786_taken hstack hperm hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vault_block_786_fallthrough`. -/
def vault_block_786_fallthrough_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  (((UInt256.ofNat 1) + x0) :: x1 :: x2 :: x3 :: R)

/-- Automatically generated RD summary for bytecode block at pc 786. -/
theorem vault_block_786_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hperm : ee.perm = true)
    (hcond : (UInt256.xor ((UInt256.ofNat 1) + x0) x1) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 786) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 809) (vault_block_786_fallthrough_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) mem (M aw (x3 + (UInt256.shiftLeft x0 (UInt256.ofNat 5))) (⟨32⟩ : UInt256)) rdata (sstoreAccountMap ee.codeOwner σ ((UInt256.ofNat 9) + x0) (memLoad (x3 + (UInt256.shiftLeft x0 (UInt256.ofNat 5))) mem)) k' C' := by
  let r0 := h
  have d0 := Benchmarks.CurveVault.Bytecode.decodes_code (t := 786) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 5) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.shl d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup5 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.add d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := RD.genMload r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup2 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 9) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  obtain ⟨_, _, r11⟩ := RD.sstore r10 hperm d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 1) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.add d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup2 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup2 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.xor d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push2 (UInt256.ofNat 786) d16.head (by evm_ov)
  have d17 := d16.next 3 rfl
  have r18 := r17.jumpiNT d17.head hcond (by evm_ov)
  exact ⟨_, _, r18⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_786_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hperm : ee.perm = true)
    (hcond : (UInt256.xor ((UInt256.ofNat 1) + x0) x1) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 786) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.CurveVault.vaultBytecode ee g s0 (UInt256.ofNat 809) (vault_block_786_fallthrough_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) mem aw' rdata (sstoreAccountMap ee.codeOwner σ ((UInt256.ofNat 9) + x0) (memLoad (x3 + (UInt256.shiftLeft x0 (UInt256.ofNat 5))) mem)) k' C' := by
  obtain ⟨k0, C0, h0⟩ := vault_block_786_fallthrough hstack hperm hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

end vaultBlocks
