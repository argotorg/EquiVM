import Reasoning.Reach
import Reasoning.Initcode
import Benchmarks.CompoundIII.Comet.CreationBytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace cometWithExtendedAssetListCreationBlocks

set_option maxRecDepth 10000

private abbrev j := Reasoning.Theory.D_J_contains_append_left Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode

/-- Final stack for bytecode block summary `cometWithExtendedAssetListCreation_block_301`. -/
def cometWithExtendedAssetListCreation_block_301_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  (((x1 + x2) + (UInt256.ofNat 320)) :: (UInt256.ofNat 324) :: x1 :: x2 :: x3 :: x4 :: R)

/-- Final memory for bytecode block summary `cometWithExtendedAssetListCreation_block_301`. -/
def cometWithExtendedAssetListCreation_block_301_memory {mem : ByteArray} {x0 : UInt256} {x4 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (x4 + (UInt256.ofNat 288)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 301. -/
theorem cometWithExtendedAssetListCreation_block_301 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 301) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 2768) (cometWithExtendedAssetListCreation_block_301_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (cometWithExtendedAssetListCreation_block_301_memory (mem := mem) (x0 := x0) (x4 := x4)) (M aw (x4 + (UInt256.ofNat 288)) (⟨32⟩ : UInt256)) rdata σ (k + 13) (C + ((42) + (memExpansionCost aw (x4 + (UInt256.ofNat 288)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.CompoundIII.Comet.CreationBytecode.decodes_code tail (t := 301) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 288) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup6 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := RD.genMstore r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.pushConst (UInt256.ofNat 324) (width := 3) (op := .PUSH3) (by decide) d5.head (by evm_ov)
  have d6 := d5.next (Nat.succ 3) rfl
  have r7 := r6.push2 (UInt256.ofNat 320) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.dup4 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup4 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.add d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.pushConst (UInt256.ofNat 2768) (width := 3) (op := .PUSH3) (by decide) d11.head (by evm_ov)
  have d12 := d11.next (Nat.succ 3) rfl
  have r13 := r12.jump d12.head (Benchmarks.CompoundIII.Comet.CreationBytecode.jumpdest_code tail (t := 2768) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r13 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem cometWithExtendedAssetListCreation_block_301_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 301) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 2768) (cometWithExtendedAssetListCreation_block_301_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (cometWithExtendedAssetListCreation_block_301_memory (mem := mem) (x0 := x0) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (cometWithExtendedAssetListCreation_block_301 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `cometWithExtendedAssetListCreation_block_324`. -/
def cometWithExtendedAssetListCreation_block_324_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  (((x1 + x2) + (UInt256.ofNat 352)) :: (UInt256.ofNat 347) :: x1 :: x2 :: x3 :: x4 :: R)

/-- Final memory for bytecode block summary `cometWithExtendedAssetListCreation_block_324`. -/
def cometWithExtendedAssetListCreation_block_324_memory {mem : ByteArray} {x0 : UInt256} {x4 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (x4 + (UInt256.ofNat 320)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 324. -/
theorem cometWithExtendedAssetListCreation_block_324 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 324) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 2768) (cometWithExtendedAssetListCreation_block_324_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (cometWithExtendedAssetListCreation_block_324_memory (mem := mem) (x0 := x0) (x4 := x4)) (M aw (x4 + (UInt256.ofNat 320)) (⟨32⟩ : UInt256)) rdata σ (k + 13) (C + ((42) + (memExpansionCost aw (x4 + (UInt256.ofNat 320)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.CompoundIII.Comet.CreationBytecode.decodes_code tail (t := 324) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 320) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup6 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := RD.genMstore r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.pushConst (UInt256.ofNat 347) (width := 3) (op := .PUSH3) (by decide) d5.head (by evm_ov)
  have d6 := d5.next (Nat.succ 3) rfl
  have r7 := r6.push2 (UInt256.ofNat 352) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.dup4 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup4 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.add d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.pushConst (UInt256.ofNat 2768) (width := 3) (op := .PUSH3) (by decide) d11.head (by evm_ov)
  have d12 := d11.next (Nat.succ 3) rfl
  have r13 := r12.jump d12.head (Benchmarks.CompoundIII.Comet.CreationBytecode.jumpdest_code tail (t := 2768) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r13 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem cometWithExtendedAssetListCreation_block_324_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 324) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 2768) (cometWithExtendedAssetListCreation_block_324_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (cometWithExtendedAssetListCreation_block_324_memory (mem := mem) (x0 := x0) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (cometWithExtendedAssetListCreation_block_324 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `cometWithExtendedAssetListCreation_block_347`. -/
def cometWithExtendedAssetListCreation_block_347_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  (((x1 + x2) + (UInt256.ofNat 384)) :: (UInt256.ofNat 370) :: x1 :: x2 :: x3 :: x4 :: R)

/-- Final memory for bytecode block summary `cometWithExtendedAssetListCreation_block_347`. -/
def cometWithExtendedAssetListCreation_block_347_memory {mem : ByteArray} {x0 : UInt256} {x4 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (x4 + (UInt256.ofNat 352)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 347. -/
theorem cometWithExtendedAssetListCreation_block_347 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 347) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 2768) (cometWithExtendedAssetListCreation_block_347_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (cometWithExtendedAssetListCreation_block_347_memory (mem := mem) (x0 := x0) (x4 := x4)) (M aw (x4 + (UInt256.ofNat 352)) (⟨32⟩ : UInt256)) rdata σ (k + 13) (C + ((42) + (memExpansionCost aw (x4 + (UInt256.ofNat 352)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.CompoundIII.Comet.CreationBytecode.decodes_code tail (t := 347) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 352) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup6 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := RD.genMstore r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.pushConst (UInt256.ofNat 370) (width := 3) (op := .PUSH3) (by decide) d5.head (by evm_ov)
  have d6 := d5.next (Nat.succ 3) rfl
  have r7 := r6.push2 (UInt256.ofNat 384) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.dup4 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup4 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.add d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.pushConst (UInt256.ofNat 2768) (width := 3) (op := .PUSH3) (by decide) d11.head (by evm_ov)
  have d12 := d11.next (Nat.succ 3) rfl
  have r13 := r12.jump d12.head (Benchmarks.CompoundIII.Comet.CreationBytecode.jumpdest_code tail (t := 2768) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r13 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem cometWithExtendedAssetListCreation_block_347_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 347) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 2768) (cometWithExtendedAssetListCreation_block_347_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (cometWithExtendedAssetListCreation_block_347_memory (mem := mem) (x0 := x0) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (cometWithExtendedAssetListCreation_block_347 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `cometWithExtendedAssetListCreation_block_370`. -/
def cometWithExtendedAssetListCreation_block_370_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  (((x1 + x2) + (UInt256.ofNat 416)) :: (UInt256.ofNat 393) :: x1 :: x2 :: x3 :: x4 :: R)

/-- Final memory for bytecode block summary `cometWithExtendedAssetListCreation_block_370`. -/
def cometWithExtendedAssetListCreation_block_370_memory {mem : ByteArray} {x0 : UInt256} {x4 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (x4 + (UInt256.ofNat 384)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 370. -/
theorem cometWithExtendedAssetListCreation_block_370 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 370) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 2768) (cometWithExtendedAssetListCreation_block_370_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (cometWithExtendedAssetListCreation_block_370_memory (mem := mem) (x0 := x0) (x4 := x4)) (M aw (x4 + (UInt256.ofNat 384)) (⟨32⟩ : UInt256)) rdata σ (k + 13) (C + ((42) + (memExpansionCost aw (x4 + (UInt256.ofNat 384)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.CompoundIII.Comet.CreationBytecode.decodes_code tail (t := 370) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 384) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup6 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := RD.genMstore r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.pushConst (UInt256.ofNat 393) (width := 3) (op := .PUSH3) (by decide) d5.head (by evm_ov)
  have d6 := d5.next (Nat.succ 3) rfl
  have r7 := r6.push2 (UInt256.ofNat 416) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.dup4 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup4 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.add d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.pushConst (UInt256.ofNat 2768) (width := 3) (op := .PUSH3) (by decide) d11.head (by evm_ov)
  have d12 := d11.next (Nat.succ 3) rfl
  have r13 := r12.jump d12.head (Benchmarks.CompoundIII.Comet.CreationBytecode.jumpdest_code tail (t := 2768) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r13 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem cometWithExtendedAssetListCreation_block_370_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 370) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 2768) (cometWithExtendedAssetListCreation_block_370_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (cometWithExtendedAssetListCreation_block_370_memory (mem := mem) (x0 := x0) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (cometWithExtendedAssetListCreation_block_370 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `cometWithExtendedAssetListCreation_block_393`. -/
def cometWithExtendedAssetListCreation_block_393_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  (((x1 + x2) + (UInt256.ofNat 448)) :: (UInt256.ofNat 416) :: x1 :: x2 :: x3 :: x4 :: R)

/-- Final memory for bytecode block summary `cometWithExtendedAssetListCreation_block_393`. -/
def cometWithExtendedAssetListCreation_block_393_memory {mem : ByteArray} {x0 : UInt256} {x4 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (x4 + (UInt256.ofNat 416)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 393. -/
theorem cometWithExtendedAssetListCreation_block_393 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 393) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 2768) (cometWithExtendedAssetListCreation_block_393_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (cometWithExtendedAssetListCreation_block_393_memory (mem := mem) (x0 := x0) (x4 := x4)) (M aw (x4 + (UInt256.ofNat 416)) (⟨32⟩ : UInt256)) rdata σ (k + 13) (C + ((42) + (memExpansionCost aw (x4 + (UInt256.ofNat 416)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.CompoundIII.Comet.CreationBytecode.decodes_code tail (t := 393) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 416) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup6 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := RD.genMstore r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.pushConst (UInt256.ofNat 416) (width := 3) (op := .PUSH3) (by decide) d5.head (by evm_ov)
  have d6 := d5.next (Nat.succ 3) rfl
  have r7 := r6.push2 (UInt256.ofNat 448) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.dup4 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup4 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.add d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.pushConst (UInt256.ofNat 2768) (width := 3) (op := .PUSH3) (by decide) d11.head (by evm_ov)
  have d12 := d11.next (Nat.succ 3) rfl
  have r13 := r12.jump d12.head (Benchmarks.CompoundIII.Comet.CreationBytecode.jumpdest_code tail (t := 2768) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r13 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem cometWithExtendedAssetListCreation_block_393_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 393) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 2768) (cometWithExtendedAssetListCreation_block_393_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (cometWithExtendedAssetListCreation_block_393_memory (mem := mem) (x0 := x0) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (cometWithExtendedAssetListCreation_block_393 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `cometWithExtendedAssetListCreation_block_416`. -/
def cometWithExtendedAssetListCreation_block_416_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  (((x1 + x2) + (UInt256.ofNat 480)) :: (UInt256.ofNat 439) :: x1 :: x2 :: x3 :: x4 :: R)

/-- Final memory for bytecode block summary `cometWithExtendedAssetListCreation_block_416`. -/
def cometWithExtendedAssetListCreation_block_416_memory {mem : ByteArray} {x0 : UInt256} {x4 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (x4 + (UInt256.ofNat 448)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 416. -/
theorem cometWithExtendedAssetListCreation_block_416 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 416) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 2768) (cometWithExtendedAssetListCreation_block_416_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (cometWithExtendedAssetListCreation_block_416_memory (mem := mem) (x0 := x0) (x4 := x4)) (M aw (x4 + (UInt256.ofNat 448)) (⟨32⟩ : UInt256)) rdata σ (k + 13) (C + ((42) + (memExpansionCost aw (x4 + (UInt256.ofNat 448)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.CompoundIII.Comet.CreationBytecode.decodes_code tail (t := 416) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 448) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup6 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := RD.genMstore r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.pushConst (UInt256.ofNat 439) (width := 3) (op := .PUSH3) (by decide) d5.head (by evm_ov)
  have d6 := d5.next (Nat.succ 3) rfl
  have r7 := r6.push2 (UInt256.ofNat 480) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.dup4 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup4 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.add d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.pushConst (UInt256.ofNat 2768) (width := 3) (op := .PUSH3) (by decide) d11.head (by evm_ov)
  have d12 := d11.next (Nat.succ 3) rfl
  have r13 := r12.jump d12.head (Benchmarks.CompoundIII.Comet.CreationBytecode.jumpdest_code tail (t := 2768) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r13 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem cometWithExtendedAssetListCreation_block_416_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 416) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 2768) (cometWithExtendedAssetListCreation_block_416_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (cometWithExtendedAssetListCreation_block_416_memory (mem := mem) (x0 := x0) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (cometWithExtendedAssetListCreation_block_416 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `cometWithExtendedAssetListCreation_block_439`. -/
def cometWithExtendedAssetListCreation_block_439_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  (((x1 + x2) + (UInt256.ofNat 512)) :: (UInt256.ofNat 462) :: x1 :: x2 :: x3 :: x4 :: R)

/-- Final memory for bytecode block summary `cometWithExtendedAssetListCreation_block_439`. -/
def cometWithExtendedAssetListCreation_block_439_memory {mem : ByteArray} {x0 : UInt256} {x4 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (x4 + (UInt256.ofNat 480)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 439. -/
theorem cometWithExtendedAssetListCreation_block_439 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 439) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 2768) (cometWithExtendedAssetListCreation_block_439_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (cometWithExtendedAssetListCreation_block_439_memory (mem := mem) (x0 := x0) (x4 := x4)) (M aw (x4 + (UInt256.ofNat 480)) (⟨32⟩ : UInt256)) rdata σ (k + 13) (C + ((42) + (memExpansionCost aw (x4 + (UInt256.ofNat 480)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.CompoundIII.Comet.CreationBytecode.decodes_code tail (t := 439) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 480) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup6 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := RD.genMstore r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.pushConst (UInt256.ofNat 462) (width := 3) (op := .PUSH3) (by decide) d5.head (by evm_ov)
  have d6 := d5.next (Nat.succ 3) rfl
  have r7 := r6.push2 (UInt256.ofNat 512) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.dup4 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup4 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.add d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.pushConst (UInt256.ofNat 2768) (width := 3) (op := .PUSH3) (by decide) d11.head (by evm_ov)
  have d12 := d11.next (Nat.succ 3) rfl
  have r13 := r12.jump d12.head (Benchmarks.CompoundIII.Comet.CreationBytecode.jumpdest_code tail (t := 2768) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r13 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem cometWithExtendedAssetListCreation_block_439_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 439) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 2768) (cometWithExtendedAssetListCreation_block_439_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (cometWithExtendedAssetListCreation_block_439_memory (mem := mem) (x0 := x0) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (cometWithExtendedAssetListCreation_block_439 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `cometWithExtendedAssetListCreation_block_462`. -/
def cometWithExtendedAssetListCreation_block_462_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  (((x1 + x2) + (UInt256.ofNat 544)) :: (UInt256.ofNat 485) :: x1 :: x2 :: x3 :: x4 :: R)

/-- Final memory for bytecode block summary `cometWithExtendedAssetListCreation_block_462`. -/
def cometWithExtendedAssetListCreation_block_462_memory {mem : ByteArray} {x0 : UInt256} {x4 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (x4 + (UInt256.ofNat 512)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 462. -/
theorem cometWithExtendedAssetListCreation_block_462 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 462) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 2789) (cometWithExtendedAssetListCreation_block_462_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (cometWithExtendedAssetListCreation_block_462_memory (mem := mem) (x0 := x0) (x4 := x4)) (M aw (x4 + (UInt256.ofNat 512)) (⟨32⟩ : UInt256)) rdata σ (k + 13) (C + ((42) + (memExpansionCost aw (x4 + (UInt256.ofNat 512)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.CompoundIII.Comet.CreationBytecode.decodes_code tail (t := 462) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 512) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup6 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := RD.genMstore r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.pushConst (UInt256.ofNat 485) (width := 3) (op := .PUSH3) (by decide) d5.head (by evm_ov)
  have d6 := d5.next (Nat.succ 3) rfl
  have r7 := r6.push2 (UInt256.ofNat 544) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.dup4 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup4 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.add d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.pushConst (UInt256.ofNat 2789) (width := 3) (op := .PUSH3) (by decide) d11.head (by evm_ov)
  have d12 := d11.next (Nat.succ 3) rfl
  have r13 := r12.jump d12.head (Benchmarks.CompoundIII.Comet.CreationBytecode.jumpdest_code tail (t := 2789) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r13 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem cometWithExtendedAssetListCreation_block_462_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 462) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 2789) (cometWithExtendedAssetListCreation_block_462_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (cometWithExtendedAssetListCreation_block_462_memory (mem := mem) (x0 := x0) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (cometWithExtendedAssetListCreation_block_462 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `cometWithExtendedAssetListCreation_block_485`. -/
def cometWithExtendedAssetListCreation_block_485_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  (((x1 + x2) + (UInt256.ofNat 576)) :: (UInt256.ofNat 508) :: x1 :: x2 :: x3 :: x4 :: R)

/-- Final memory for bytecode block summary `cometWithExtendedAssetListCreation_block_485`. -/
def cometWithExtendedAssetListCreation_block_485_memory {mem : ByteArray} {x0 : UInt256} {x4 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (x4 + (UInt256.ofNat 544)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 485. -/
theorem cometWithExtendedAssetListCreation_block_485 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 485) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 2789) (cometWithExtendedAssetListCreation_block_485_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (cometWithExtendedAssetListCreation_block_485_memory (mem := mem) (x0 := x0) (x4 := x4)) (M aw (x4 + (UInt256.ofNat 544)) (⟨32⟩ : UInt256)) rdata σ (k + 13) (C + ((42) + (memExpansionCost aw (x4 + (UInt256.ofNat 544)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.CompoundIII.Comet.CreationBytecode.decodes_code tail (t := 485) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 544) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup6 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := RD.genMstore r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.pushConst (UInt256.ofNat 508) (width := 3) (op := .PUSH3) (by decide) d5.head (by evm_ov)
  have d6 := d5.next (Nat.succ 3) rfl
  have r7 := r6.push2 (UInt256.ofNat 576) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.dup4 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup4 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.add d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.pushConst (UInt256.ofNat 2789) (width := 3) (op := .PUSH3) (by decide) d11.head (by evm_ov)
  have d12 := d11.next (Nat.succ 3) rfl
  have r13 := r12.jump d12.head (Benchmarks.CompoundIII.Comet.CreationBytecode.jumpdest_code tail (t := 2789) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r13 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem cometWithExtendedAssetListCreation_block_485_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 485) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 2789) (cometWithExtendedAssetListCreation_block_485_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (cometWithExtendedAssetListCreation_block_485_memory (mem := mem) (x0 := x0) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (cometWithExtendedAssetListCreation_block_485 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `cometWithExtendedAssetListCreation_block_508`. -/
def cometWithExtendedAssetListCreation_block_508_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  (((x1 + x2) + (UInt256.ofNat 608)) :: (UInt256.ofNat 531) :: x1 :: x2 :: x3 :: x4 :: R)

/-- Final memory for bytecode block summary `cometWithExtendedAssetListCreation_block_508`. -/
def cometWithExtendedAssetListCreation_block_508_memory {mem : ByteArray} {x0 : UInt256} {x4 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (x4 + (UInt256.ofNat 576)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 508. -/
theorem cometWithExtendedAssetListCreation_block_508 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 508) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 2789) (cometWithExtendedAssetListCreation_block_508_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (cometWithExtendedAssetListCreation_block_508_memory (mem := mem) (x0 := x0) (x4 := x4)) (M aw (x4 + (UInt256.ofNat 576)) (⟨32⟩ : UInt256)) rdata σ (k + 13) (C + ((42) + (memExpansionCost aw (x4 + (UInt256.ofNat 576)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.CompoundIII.Comet.CreationBytecode.decodes_code tail (t := 508) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 576) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup6 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := RD.genMstore r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.pushConst (UInt256.ofNat 531) (width := 3) (op := .PUSH3) (by decide) d5.head (by evm_ov)
  have d6 := d5.next (Nat.succ 3) rfl
  have r7 := r6.push2 (UInt256.ofNat 608) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.dup4 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup4 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.add d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.pushConst (UInt256.ofNat 2789) (width := 3) (op := .PUSH3) (by decide) d11.head (by evm_ov)
  have d12 := d11.next (Nat.succ 3) rfl
  have r13 := r12.jump d12.head (Benchmarks.CompoundIII.Comet.CreationBytecode.jumpdest_code tail (t := 2789) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r13 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem cometWithExtendedAssetListCreation_block_508_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 508) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 2789) (cometWithExtendedAssetListCreation_block_508_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (cometWithExtendedAssetListCreation_block_508_memory (mem := mem) (x0 := x0) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (cometWithExtendedAssetListCreation_block_508 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `cometWithExtendedAssetListCreation_block_531_taken`. -/
def cometWithExtendedAssetListCreation_block_531_taken_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  (x3 :: x1 :: x2 :: (memLoad ((UInt256.ofNat 640) + (x2 + x1)) (x0.toByteArray.write 0 mem (x4 + (UInt256.ofNat 608)).toNat 32)) :: x4 :: R)

/-- Final memory for bytecode block summary `cometWithExtendedAssetListCreation_block_531_taken`. -/
def cometWithExtendedAssetListCreation_block_531_taken_memory {mem : ByteArray} {x0 : UInt256} {x4 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (x4 + (UInt256.ofNat 608)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 531. -/
theorem cometWithExtendedAssetListCreation_block_531_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.gt (memLoad ((UInt256.ofNat 640) + (x2 + x1)) (x0.toByteArray.write 0 mem (x4 + (UInt256.ofNat 608)).toNat 32)) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1))) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 531) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 2684) (cometWithExtendedAssetListCreation_block_531_taken_stack (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (cometWithExtendedAssetListCreation_block_531_taken_memory (mem := mem) (x0 := x0) (x4 := x4)) (M (M aw (x4 + (UInt256.ofNat 608)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 640) + (x2 + x1)) (⟨32⟩ : UInt256)) rdata σ (k + 21) (C + ((68) + (memExpansionCost aw (x4 + (UInt256.ofNat 608)) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (x4 + (UInt256.ofNat 608)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 640) + (x2 + x1)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.CompoundIII.Comet.CreationBytecode.decodes_code tail (t := 531) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 608) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup6 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := RD.genMstore r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup3 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.add d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (UInt256.ofNat 640) d8.head (by evm_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := RD.genMload r10 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.swap3 d11.head (by evm_ov)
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
  have r18 := r17.dup5 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.gt d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.pushConst (UInt256.ofNat 2684) (width := 3) (op := .PUSH3) (by decide) d19.head (by evm_ov)
  have d20 := d19.next (Nat.succ 3) rfl
  have r21 := r20.jumpiT d20.head hcond (Benchmarks.CompoundIII.Comet.CreationBytecode.jumpdest_code tail (t := 2684) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r21 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem cometWithExtendedAssetListCreation_block_531_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.gt (memLoad ((UInt256.ofNat 640) + (x2 + x1)) (x0.toByteArray.write 0 mem (x4 + (UInt256.ofNat 608)).toNat 32)) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1))) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 531) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 2684) (cometWithExtendedAssetListCreation_block_531_taken_stack (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (cometWithExtendedAssetListCreation_block_531_taken_memory (mem := mem) (x0 := x0) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (cometWithExtendedAssetListCreation_block_531_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `cometWithExtendedAssetListCreation_block_531_fallthrough`. -/
def cometWithExtendedAssetListCreation_block_531_fallthrough_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  (x3 :: x1 :: x2 :: (memLoad ((UInt256.ofNat 640) + (x2 + x1)) (x0.toByteArray.write 0 mem (x4 + (UInt256.ofNat 608)).toNat 32)) :: x4 :: R)

/-- Final memory for bytecode block summary `cometWithExtendedAssetListCreation_block_531_fallthrough`. -/
def cometWithExtendedAssetListCreation_block_531_fallthrough_memory {mem : ByteArray} {x0 : UInt256} {x4 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (x4 + (UInt256.ofNat 608)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 531. -/
theorem cometWithExtendedAssetListCreation_block_531_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.gt (memLoad ((UInt256.ofNat 640) + (x2 + x1)) (x0.toByteArray.write 0 mem (x4 + (UInt256.ofNat 608)).toNat 32)) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1))) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 531) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 562) (cometWithExtendedAssetListCreation_block_531_fallthrough_stack (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (cometWithExtendedAssetListCreation_block_531_fallthrough_memory (mem := mem) (x0 := x0) (x4 := x4)) (M (M aw (x4 + (UInt256.ofNat 608)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 640) + (x2 + x1)) (⟨32⟩ : UInt256)) rdata σ (k + 21) (C + ((68) + (memExpansionCost aw (x4 + (UInt256.ofNat 608)) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (x4 + (UInt256.ofNat 608)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 640) + (x2 + x1)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.CompoundIII.Comet.CreationBytecode.decodes_code tail (t := 531) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 608) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup6 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := RD.genMstore r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup3 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.add d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (UInt256.ofNat 640) d8.head (by evm_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := RD.genMload r10 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.swap3 d11.head (by evm_ov)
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
  have r18 := r17.dup5 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.gt d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.pushConst (UInt256.ofNat 2684) (width := 3) (op := .PUSH3) (by decide) d19.head (by evm_ov)
  have d20 := d19.next (Nat.succ 3) rfl
  have r21 := r20.jumpiNT d20.head hcond (by evm_ov)
  exact RD.normalizeCounters r21 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem cometWithExtendedAssetListCreation_block_531_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.gt (memLoad ((UInt256.ofNat 640) + (x2 + x1)) (x0.toByteArray.write 0 mem (x4 + (UInt256.ofNat 608)).toNat 32)) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1))) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 531) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 562) (cometWithExtendedAssetListCreation_block_531_fallthrough_stack (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) (cometWithExtendedAssetListCreation_block_531_fallthrough_memory (mem := mem) (x0 := x0) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (cometWithExtendedAssetListCreation_block_531_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 562. -/
theorem cometWithExtendedAssetListCreation_block_562_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.slt (((x1 + x2) + x3) + (UInt256.ofNat 31)) (x1 + x0))) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 562) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 2684) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ (k + 14) (C + ((49))) := by
  let r0 := h
  have d0 := (Benchmarks.CompoundIII.Comet.CreationBytecode.decodes_code tail (t := 531) rfl).drop 21 562 rfl
  have r1 := r0.dup1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup3 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.add d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 31) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.dup6 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup6 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.add d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.add d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.slt d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.iszero d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.pushConst (UInt256.ofNat 2684) (width := 3) (op := .PUSH3) (by decide) d12.head (by evm_ov)
  have d13 := d12.next (Nat.succ 3) rfl
  have r14 := r13.jumpiT d13.head hcond (Benchmarks.CompoundIII.Comet.CreationBytecode.jumpdest_code tail (t := 2684) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r14 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem cometWithExtendedAssetListCreation_block_562_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.slt (((x1 + x2) + x3) + (UInt256.ofNat 31)) (x1 + x0))) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 562) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 2684) (x0 :: x1 :: x2 :: x3 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (cometWithExtendedAssetListCreation_block_562_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 562. -/
theorem cometWithExtendedAssetListCreation_block_562_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.slt (((x1 + x2) + x3) + (UInt256.ofNat 31)) (x1 + x0))) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 562) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 580) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ (k + 14) (C + ((49))) := by
  let r0 := h
  have d0 := (Benchmarks.CompoundIII.Comet.CreationBytecode.decodes_code tail (t := 531) rfl).drop 21 562 rfl
  have r1 := r0.dup1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup3 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.add d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 31) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.dup6 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup6 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.add d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.add d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.slt d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.iszero d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.pushConst (UInt256.ofNat 2684) (width := 3) (op := .PUSH3) (by decide) d12.head (by evm_ov)
  have d13 := d12.next (Nat.succ 3) rfl
  have r14 := r13.jumpiNT d13.head hcond (by evm_ov)
  exact RD.normalizeCounters r14 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem cometWithExtendedAssetListCreation_block_562_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.slt (((x1 + x2) + x3) + (UInt256.ofNat 31)) (x1 + x0))) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 562) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 580) (x0 :: x1 :: x2 :: x3 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (cometWithExtendedAssetListCreation_block_562_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `cometWithExtendedAssetListCreation_block_580_taken`. -/
def cometWithExtendedAssetListCreation_block_580_taken_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  (x1 :: x0 :: (memLoad (x3 + (x2 + x1)) mem) :: x2 :: x3 :: R)

/-- Automatically generated RD summary for bytecode block at pc 580. -/
theorem cometWithExtendedAssetListCreation_block_580_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.gt (memLoad (x3 + (x2 + x1)) mem) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1))) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 580) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 2689) (cometWithExtendedAssetListCreation_block_580_taken_stack (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) mem (M aw (x3 + (x2 + x1)) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((55) + (memExpansionCost aw (x3 + (x2 + x1)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Benchmarks.CompoundIII.Comet.CreationBytecode.decodes_code tail (t := 531) rfl).drop 35 580 rfl
  have r1 := r0.dup2 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup4 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.add d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup5 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.add d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genMload r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.swap2 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (UInt256.ofNat 1) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.push1 (UInt256.ofNat 1) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.push1 (UInt256.ofNat 64) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.shl d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.sub d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.dup4 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.gt d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.pushConst (UInt256.ofNat 2689) (width := 3) (op := .PUSH3) (by decide) d14.head (by evm_ov)
  have d15 := d14.next (Nat.succ 3) rfl
  have r16 := r15.jumpiT d15.head hcond (Benchmarks.CompoundIII.Comet.CreationBytecode.jumpdest_code tail (t := 2689) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem cometWithExtendedAssetListCreation_block_580_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.gt (memLoad (x3 + (x2 + x1)) mem) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1))) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 580) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 2689) (cometWithExtendedAssetListCreation_block_580_taken_stack (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (cometWithExtendedAssetListCreation_block_580_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `cometWithExtendedAssetListCreation_block_580_fallthrough`. -/
def cometWithExtendedAssetListCreation_block_580_fallthrough_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  (x1 :: x0 :: (memLoad (x3 + (x2 + x1)) mem) :: x2 :: x3 :: R)

/-- Automatically generated RD summary for bytecode block at pc 580. -/
theorem cometWithExtendedAssetListCreation_block_580_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.gt (memLoad (x3 + (x2 + x1)) mem) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1))) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 580) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 602) (cometWithExtendedAssetListCreation_block_580_fallthrough_stack (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) mem (M aw (x3 + (x2 + x1)) (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((55) + (memExpansionCost aw (x3 + (x2 + x1)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Benchmarks.CompoundIII.Comet.CreationBytecode.decodes_code tail (t := 531) rfl).drop 35 580 rfl
  have r1 := r0.dup2 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup4 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.add d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup5 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.add d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genMload r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.swap2 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (UInt256.ofNat 1) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.push1 (UInt256.ofNat 1) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.push1 (UInt256.ofNat 64) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.shl d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.sub d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.dup4 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.gt d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.pushConst (UInt256.ofNat 2689) (width := 3) (op := .PUSH3) (by decide) d14.head (by evm_ov)
  have d15 := d14.next (Nat.succ 3) rfl
  have r16 := r15.jumpiNT d15.head hcond (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem cometWithExtendedAssetListCreation_block_580_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.gt (memLoad (x3 + (x2 + x1)) mem) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1))) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 580) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 602) (cometWithExtendedAssetListCreation_block_580_fallthrough_stack (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (cometWithExtendedAssetListCreation_block_580_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `cometWithExtendedAssetListCreation_block_602`. -/
def cometWithExtendedAssetListCreation_block_602_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  ((memLoad (UInt256.ofNat 64) mem) :: ((UInt256.shiftLeft x2 (UInt256.ofNat 5)) + (UInt256.ofNat 32)) :: (UInt256.ofNat 623) :: x4 :: x0 :: x1 :: x2 :: x3 :: (memLoad (UInt256.ofNat 64) mem) :: R)

/-- Automatically generated RD summary for bytecode block at pc 602. -/
theorem cometWithExtendedAssetListCreation_block_602 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 10 ≤ 1024)
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 602) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 2711) (cometWithExtendedAssetListCreation_block_602_stack (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata σ (k + 12) (C + ((41) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Benchmarks.CompoundIII.Comet.CreationBytecode.decodes_code tail (t := 531) rfl).drop 51 602 rfl
  have r1 := r0.push1 (UInt256.ofNat 64) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := RD.genMload r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap5 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 623) (width := 3) (op := .PUSH3) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 3) rfl
  have r5 := r4.push1 (UInt256.ofNat 32) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.dup6 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 5) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.shl d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.add d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup8 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.pushConst (UInt256.ofNat 2711) (width := 3) (op := .PUSH3) (by decide) d10.head (by evm_ov)
  have d11 := d10.next (Nat.succ 3) rfl
  have r12 := r11.jump d11.head (Benchmarks.CompoundIII.Comet.CreationBytecode.jumpdest_code tail (t := 2711) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r12 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem cometWithExtendedAssetListCreation_block_602_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 10 ≤ 1024)
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 602) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 2711) (cometWithExtendedAssetListCreation_block_602_stack (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (cometWithExtendedAssetListCreation_block_602 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `cometWithExtendedAssetListCreation_block_623_taken`. -/
def cometWithExtendedAssetListCreation_block_623_taken_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {R : List UInt256} : List UInt256 :=
  (x4 :: x0 :: x1 :: x2 :: x3 :: (x5 + (UInt256.ofNat 32)) :: x5 :: R)

/-- Final memory for bytecode block summary `cometWithExtendedAssetListCreation_block_623_taken`. -/
def cometWithExtendedAssetListCreation_block_623_taken_memory {mem : ByteArray} {x3 : UInt256} {x5 : UInt256} : ByteArray :=
  (x3.toByteArray.write 0 mem x5.toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 623. -/
theorem cometWithExtendedAssetListCreation_block_623_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 13 ≤ 1024)
    (hcond : (UInt256.gt ((((x1 + x4) + x0) + (UInt256.mul x3 (UInt256.ofNat 224))) + (UInt256.ofNat 32)) (x1 + x2)) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 623) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 2684) (cometWithExtendedAssetListCreation_block_623_taken_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (cometWithExtendedAssetListCreation_block_623_taken_memory (mem := mem) (x3 := x3) (x5 := x5)) (M aw x5 (⟨32⟩ : UInt256)) rdata σ (k + 25) (C + ((82) + (memExpansionCost aw x5 (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.CompoundIII.Comet.CreationBytecode.decodes_code tail (t := 623) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup4 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup7 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := RD.genMstore r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 32) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.dup7 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.add d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap5 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup4 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup4 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.add d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 32) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.push1 (UInt256.ofNat 224) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.dup8 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.mul d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.dup5 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.dup5 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.dup8 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.add d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.add d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.add d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.add d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.gt d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.pushConst (UInt256.ofNat 2684) (width := 3) (op := .PUSH3) (by decide) d23.head (by evm_ov)
  have d24 := d23.next (Nat.succ 3) rfl
  have r25 := r24.jumpiT d24.head hcond (Benchmarks.CompoundIII.Comet.CreationBytecode.jumpdest_code tail (t := 2684) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r25 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem cometWithExtendedAssetListCreation_block_623_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 13 ≤ 1024)
    (hcond : (UInt256.gt ((((x1 + x4) + x0) + (UInt256.mul x3 (UInt256.ofNat 224))) + (UInt256.ofNat 32)) (x1 + x2)) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 623) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 2684) (cometWithExtendedAssetListCreation_block_623_taken_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (cometWithExtendedAssetListCreation_block_623_taken_memory (mem := mem) (x3 := x3) (x5 := x5)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (cometWithExtendedAssetListCreation_block_623_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `cometWithExtendedAssetListCreation_block_623_fallthrough`. -/
def cometWithExtendedAssetListCreation_block_623_fallthrough_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {R : List UInt256} : List UInt256 :=
  (x4 :: x0 :: x1 :: x2 :: x3 :: (x5 + (UInt256.ofNat 32)) :: x5 :: R)

/-- Final memory for bytecode block summary `cometWithExtendedAssetListCreation_block_623_fallthrough`. -/
def cometWithExtendedAssetListCreation_block_623_fallthrough_memory {mem : ByteArray} {x3 : UInt256} {x5 : UInt256} : ByteArray :=
  (x3.toByteArray.write 0 mem x5.toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 623. -/
theorem cometWithExtendedAssetListCreation_block_623_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 13 ≤ 1024)
    (hcond : (UInt256.gt ((((x1 + x4) + x0) + (UInt256.mul x3 (UInt256.ofNat 224))) + (UInt256.ofNat 32)) (x1 + x2)) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 623) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 654) (cometWithExtendedAssetListCreation_block_623_fallthrough_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (cometWithExtendedAssetListCreation_block_623_fallthrough_memory (mem := mem) (x3 := x3) (x5 := x5)) (M aw x5 (⟨32⟩ : UInt256)) rdata σ (k + 25) (C + ((82) + (memExpansionCost aw x5 (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.CompoundIII.Comet.CreationBytecode.decodes_code tail (t := 623) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup4 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup7 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := RD.genMstore r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 32) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.dup7 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.add d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap5 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup4 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup4 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.add d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 32) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.push1 (UInt256.ofNat 224) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.dup8 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.mul d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.dup5 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.dup5 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.dup8 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.add d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.add d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.add d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.add d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.gt d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.pushConst (UInt256.ofNat 2684) (width := 3) (op := .PUSH3) (by decide) d23.head (by evm_ov)
  have d24 := d23.next (Nat.succ 3) rfl
  have r25 := r24.jumpiNT d24.head hcond (by evm_ov)
  exact RD.normalizeCounters r25 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem cometWithExtendedAssetListCreation_block_623_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 13 ≤ 1024)
    (hcond : (UInt256.gt ((((x1 + x4) + x0) + (UInt256.mul x3 (UInt256.ofNat 224))) + (UInt256.ofNat 32)) (x1 + x2)) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 623) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 654) (cometWithExtendedAssetListCreation_block_623_fallthrough_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (cometWithExtendedAssetListCreation_block_623_fallthrough_memory (mem := mem) (x3 := x3) (x5 := x5)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (cometWithExtendedAssetListCreation_block_623_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `cometWithExtendedAssetListCreation_block_654`. -/
def cometWithExtendedAssetListCreation_block_654_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {R : List UInt256} : List UInt256 :=
  (x1 :: x0 :: x5 :: x2 :: x3 :: x4 :: ((UInt256.ofNat 32) + (x1 + (x0 + x2))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 654. -/
theorem cometWithExtendedAssetListCreation_block_654 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 654) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 664) (cometWithExtendedAssetListCreation_block_654_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) mem aw rdata σ (k + 9) (C + ((27))) := by
  let r0 := h
  have d0 := (Benchmarks.CompoundIII.Comet.CreationBytecode.decodes_code tail (t := 623) rfl).drop 25 654 rfl
  have r1 := r0.dup3 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.add d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.add d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 32) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.add d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap6 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.swap2 d8.head (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem cometWithExtendedAssetListCreation_block_654_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 654) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 664) (cometWithExtendedAssetListCreation_block_654_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (cometWithExtendedAssetListCreation_block_654 hstack h)
  exact ⟨_, k', C', h'⟩

end cometWithExtendedAssetListCreationBlocks
