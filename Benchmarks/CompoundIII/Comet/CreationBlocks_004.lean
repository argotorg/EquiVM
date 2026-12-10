import Reasoning.Reach
import Reasoning.Initcode
import Benchmarks.CompoundIII.Comet.CreationBytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace cometWithExtendedAssetListCreationBlocks

set_option maxRecDepth 10000

private abbrev j := Reasoning.Theory.D_J_contains_append_left Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode

/-- Final stack for bytecode block summary `cometWithExtendedAssetListCreation_block_888_taken`. -/
def cometWithExtendedAssetListCreation_block_888_taken_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 888. -/
theorem cometWithExtendedAssetListCreation_block_888_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.sub (UInt256.land x1 (UInt256.ofNat 255)) (UInt256.ofNat 8)) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 888) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 2285) (cometWithExtendedAssetListCreation_block_888_taken_stack (R := R)) mem aw rdata σ (k + 9) (C + ((31))) := by
  let r0 := h
  have d0 := Benchmarks.CompoundIII.Comet.CreationBytecode.decodes_code tail (t := 888) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 255) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.push1 (UInt256.ofNat 8) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.swap2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.and d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.sub d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.pushConst (UInt256.ofNat 2285) (width := 3) (op := .PUSH3) (by decide) d7.head (by evm_ov)
  have d8 := d7.next (Nat.succ 3) rfl
  have r9 := r8.jumpiT d8.head hcond (Benchmarks.CompoundIII.Comet.CreationBytecode.jumpdest_code tail (t := 2285) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem cometWithExtendedAssetListCreation_block_888_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.sub (UInt256.land x1 (UInt256.ofNat 255)) (UInt256.ofNat 8)) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 888) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 2285) (cometWithExtendedAssetListCreation_block_888_taken_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (cometWithExtendedAssetListCreation_block_888_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `cometWithExtendedAssetListCreation_block_888_fallthrough`. -/
def cometWithExtendedAssetListCreation_block_888_fallthrough_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 888. -/
theorem cometWithExtendedAssetListCreation_block_888_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.sub (UInt256.land x1 (UInt256.ofNat 255)) (UInt256.ofNat 8)) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 888) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 902) (cometWithExtendedAssetListCreation_block_888_fallthrough_stack (R := R)) mem aw rdata σ (k + 9) (C + ((31))) := by
  let r0 := h
  have d0 := Benchmarks.CompoundIII.Comet.CreationBytecode.decodes_code tail (t := 888) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 255) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.push1 (UInt256.ofNat 8) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.swap2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.and d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.sub d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.pushConst (UInt256.ofNat 2285) (width := 3) (op := .PUSH3) (by decide) d7.head (by evm_ov)
  have d8 := d7.next (Nat.succ 3) rfl
  have r9 := r8.jumpiNT d8.head hcond (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem cometWithExtendedAssetListCreation_block_888_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.sub (UInt256.land x1 (UInt256.ofNat 255)) (UInt256.ofNat 8)) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 888) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 902) (cometWithExtendedAssetListCreation_block_888_fallthrough_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (cometWithExtendedAssetListCreation_block_888_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `cometWithExtendedAssetListCreation_block_902`. -/
def cometWithExtendedAssetListCreation_block_902_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1)) :: (UInt256.ofNat 255) :: x0 :: x1 :: R)

/-- Final memory for bytecode block summary `cometWithExtendedAssetListCreation_block_902`. -/
def cometWithExtendedAssetListCreation_block_902_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1)) (memLoad (x1 + (UInt256.ofNat 416)) ((UInt256.land (memLoad (x1 + (UInt256.ofNat 128)) ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad (x1 + (UInt256.ofNat 96)) ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad (x1 + (UInt256.ofNat 64)) ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad (x1 + (UInt256.ofNat 32)) ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad x1 mem)).toByteArray.write 0 mem (UInt256.ofNat 128).toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad x1 mem)).toByteArray.write 0 mem (UInt256.ofNat 128).toNat 32) (UInt256.ofNat 160).toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad (x1 + (UInt256.ofNat 32)) ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad x1 mem)).toByteArray.write 0 mem (UInt256.ofNat 128).toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad x1 mem)).toByteArray.write 0 mem (UInt256.ofNat 128).toNat 32) (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 192).toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad (x1 + (UInt256.ofNat 64)) ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad (x1 + (UInt256.ofNat 32)) ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad x1 mem)).toByteArray.write 0 mem (UInt256.ofNat 128).toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad x1 mem)).toByteArray.write 0 mem (UInt256.ofNat 128).toNat 32) (UInt256.ofNat 160).toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad (x1 + (UInt256.ofNat 32)) ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad x1 mem)).toByteArray.write 0 mem (UInt256.ofNat 128).toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad x1 mem)).toByteArray.write 0 mem (UInt256.ofNat 128).toNat 32) (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 224).toNat 32)) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad (x1 + (UInt256.ofNat 96)) ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad (x1 + (UInt256.ofNat 64)) ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad (x1 + (UInt256.ofNat 32)) ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad x1 mem)).toByteArray.write 0 mem (UInt256.ofNat 128).toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad x1 mem)).toByteArray.write 0 mem (UInt256.ofNat 128).toNat 32) (UInt256.ofNat 160).toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad (x1 + (UInt256.ofNat 32)) ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad x1 mem)).toByteArray.write 0 mem (UInt256.ofNat 128).toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad x1 mem)).toByteArray.write 0 mem (UInt256.ofNat 128).toNat 32) (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 192).toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad (x1 + (UInt256.ofNat 64)) ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad (x1 + (UInt256.ofNat 32)) ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad x1 mem)).toByteArray.write 0 mem (UInt256.ofNat 128).toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad x1 mem)).toByteArray.write 0 mem (UInt256.ofNat 128).toNat 32) (UInt256.ofNat 160).toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad (x1 + (UInt256.ofNat 32)) ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad x1 mem)).toByteArray.write 0 mem (UInt256.ofNat 128).toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad x1 mem)).toByteArray.write 0 mem (UInt256.ofNat 128).toNat 32) (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 224).toNat 32) (UInt256.ofNat 256).toNat 32))).toByteArray.write 0 ((UInt256.land (memLoad (x1 + (UInt256.ofNat 128)) ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad (x1 + (UInt256.ofNat 96)) ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad (x1 + (UInt256.ofNat 64)) ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad (x1 + (UInt256.ofNat 32)) ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad x1 mem)).toByteArray.write 0 mem (UInt256.ofNat 128).toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad x1 mem)).toByteArray.write 0 mem (UInt256.ofNat 128).toNat 32) (UInt256.ofNat 160).toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad (x1 + (UInt256.ofNat 32)) ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad x1 mem)).toByteArray.write 0 mem (UInt256.ofNat 128).toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad x1 mem)).toByteArray.write 0 mem (UInt256.ofNat 128).toNat 32) (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 192).toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad (x1 + (UInt256.ofNat 64)) ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad (x1 + (UInt256.ofNat 32)) ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad x1 mem)).toByteArray.write 0 mem (UInt256.ofNat 128).toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad x1 mem)).toByteArray.write 0 mem (UInt256.ofNat 128).toNat 32) (UInt256.ofNat 160).toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad (x1 + (UInt256.ofNat 32)) ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad x1 mem)).toByteArray.write 0 mem (UInt256.ofNat 128).toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad x1 mem)).toByteArray.write 0 mem (UInt256.ofNat 128).toNat 32) (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 224).toNat 32)) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad (x1 + (UInt256.ofNat 96)) ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad (x1 + (UInt256.ofNat 64)) ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad (x1 + (UInt256.ofNat 32)) ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad x1 mem)).toByteArray.write 0 mem (UInt256.ofNat 128).toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad x1 mem)).toByteArray.write 0 mem (UInt256.ofNat 128).toNat 32) (UInt256.ofNat 160).toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad (x1 + (UInt256.ofNat 32)) ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad x1 mem)).toByteArray.write 0 mem (UInt256.ofNat 128).toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad x1 mem)).toByteArray.write 0 mem (UInt256.ofNat 128).toNat 32) (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 192).toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad (x1 + (UInt256.ofNat 64)) ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad (x1 + (UInt256.ofNat 32)) ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad x1 mem)).toByteArray.write 0 mem (UInt256.ofNat 128).toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad x1 mem)).toByteArray.write 0 mem (UInt256.ofNat 128).toNat 32) (UInt256.ofNat 160).toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad (x1 + (UInt256.ofNat 32)) ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad x1 mem)).toByteArray.write 0 mem (UInt256.ofNat 128).toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad x1 mem)).toByteArray.write 0 mem (UInt256.ofNat 128).toNat 32) (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 224).toNat 32) (UInt256.ofNat 256).toNat 32) (UInt256.ofNat 544).toNat 32) (UInt256.ofNat 800).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 902. -/
theorem cometWithExtendedAssetListCreation_block_902 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 902) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 988) (cometWithExtendedAssetListCreation_block_902_stack (x0 := x0) (x1 := x1) (R := R)) (cometWithExtendedAssetListCreation_block_902_memory (mem := mem) (x0 := x0) (x1 := x1)) (M (M (M (M (M (M (M (M (M (M (M (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.ofNat 128) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (UInt256.ofNat 160) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) (UInt256.ofNat 192) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) (UInt256.ofNat 224) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 128)) (⟨32⟩ : UInt256)) (UInt256.ofNat 256) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 416)) (⟨32⟩ : UInt256)) (UInt256.ofNat 544) (⟨32⟩ : UInt256)) (UInt256.ofNat 800) (⟨32⟩ : UInt256)) rdata σ (k + 64) (C + ((192) + (memExpansionCost aw x1 (⟨32⟩ : UInt256)) + (memExpansionCost (M aw x1 (⟨32⟩ : UInt256)) (UInt256.ofNat 128) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.ofNat 128) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.ofNat 128) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (UInt256.ofNat 160) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.ofNat 128) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (UInt256.ofNat 160) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.ofNat 128) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (UInt256.ofNat 160) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) (UInt256.ofNat 192) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.ofNat 128) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (UInt256.ofNat 160) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) (UInt256.ofNat 192) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.ofNat 128) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (UInt256.ofNat 160) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) (UInt256.ofNat 192) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) (UInt256.ofNat 224) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.ofNat 128) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (UInt256.ofNat 160) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) (UInt256.ofNat 192) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) (UInt256.ofNat 224) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 128)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.ofNat 128) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (UInt256.ofNat 160) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) (UInt256.ofNat 192) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) (UInt256.ofNat 224) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 128)) (⟨32⟩ : UInt256)) (UInt256.ofNat 256) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.ofNat 128) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (UInt256.ofNat 160) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) (UInt256.ofNat 192) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) (UInt256.ofNat 224) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 128)) (⟨32⟩ : UInt256)) (UInt256.ofNat 256) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 416)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M (M (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.ofNat 128) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (UInt256.ofNat 160) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) (UInt256.ofNat 192) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) (UInt256.ofNat 224) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 128)) (⟨32⟩ : UInt256)) (UInt256.ofNat 256) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 416)) (⟨32⟩ : UInt256)) (UInt256.ofNat 544) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M (M (M (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.ofNat 128) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (UInt256.ofNat 160) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) (UInt256.ofNat 192) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) (UInt256.ofNat 224) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 128)) (⟨32⟩ : UInt256)) (UInt256.ofNat 256) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 416)) (⟨32⟩ : UInt256)) (UInt256.ofNat 544) (⟨32⟩ : UInt256)) (UInt256.ofNat 800) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Benchmarks.CompoundIII.Comet.CreationBytecode.decodes_code tail (t := 888) rfl).drop 9 902 rfl
  have r1 := r0.dup2 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := RD.genMload r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 1) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.push1 (UInt256.ofNat 1) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.push1 (UInt256.ofNat 160) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.shl d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.sub d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap1 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup2 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.and d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (UInt256.ofNat 128) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.swap1 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.dup2 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := RD.genMstore r13 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push1 (UInt256.ofNat 32) d14.head (by evm_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.dup5 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.add d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := RD.genMload r17 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.dup3 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.and d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push1 (UInt256.ofNat 160) d20.head (by evm_ov)
  have d21 := d20.next 2 rfl
  have r22 := RD.genMstore r21 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.push1 (UInt256.ofNat 64) d22.head (by evm_ov)
  have d23 := d22.next 2 rfl
  have r24 := r23.dup5 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.add d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := RD.genMload r25 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.dup3 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.and d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.push1 (UInt256.ofNat 192) d28.head (by evm_ov)
  have d29 := d28.next 2 rfl
  have r30 := RD.genMstore r29 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.push1 (UInt256.ofNat 96) d30.head (by evm_ov)
  have d31 := d30.next 2 rfl
  have r32 := r31.dup5 d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.add d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := RD.genMload r33 d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.dup3 d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.and d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.push1 (UInt256.ofNat 224) d36.head (by evm_ov)
  have d37 := d36.next 2 rfl
  have r38 := RD.genMstore r37 d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.dup4 d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.add d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := RD.genMload r40 d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.and d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.push2 (UInt256.ofNat 256) d42.head (by evm_ov)
  have d43 := d42.next 3 rfl
  have r44 := RD.genMstore r43 d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.push2 (UInt256.ofNat 416) d44.head (by evm_ov)
  have d45 := d44.next 3 rfl
  have r46 := r45.dup3 d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.add d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := RD.genMload r47 d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  have r49 := r48.push1 (UInt256.ofNat 1) d48.head (by evm_ov)
  have d49 := d48.next 2 rfl
  have r50 := r49.push1 (UInt256.ofNat 1) d49.head (by evm_ov)
  have d50 := d49.next 2 rfl
  have r51 := r50.push1 (UInt256.ofNat 64) d50.head (by evm_ov)
  have d51 := d50.next 2 rfl
  have r52 := r51.shl d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := r52.sub d52.head (by evm_ov)
  have d53 := d52.next 1 rfl
  have r54 := r53.swap1 d53.head (by evm_ov)
  have d54 := d53.next 1 rfl
  have r55 := r54.dup2 d54.head (by evm_ov)
  have d55 := d54.next 1 rfl
  have r56 := r55.and d55.head (by evm_ov)
  have d56 := d55.next 1 rfl
  have r57 := r56.push2 (UInt256.ofNat 544) d56.head (by evm_ov)
  have d57 := d56.next 3 rfl
  have r58 := RD.genMstore r57 d57.head (by evm_ov)
  have d58 := d57.next 1 rfl
  have r59 := r58.push2 (UInt256.ofNat 800) d58.head (by evm_ov)
  have d59 := d58.next 3 rfl
  have r60 := r59.dup3 d59.head (by evm_ov)
  have d60 := d59.next 1 rfl
  have r61 := r60.swap1 d60.head (by evm_ov)
  have d61 := d60.next 1 rfl
  have r62 := RD.genMstore r61 d61.head (by evm_ov)
  have d62 := d61.next 1 rfl
  have r63 := r62.push1 (UInt256.ofNat 255) d62.head (by evm_ov)
  have d63 := d62.next 2 rfl
  have r64 := r63.swap1 d63.head (by evm_ov)
  exact RD.normalizeCounters r64 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem cometWithExtendedAssetListCreation_block_902_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 902) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 988) (cometWithExtendedAssetListCreation_block_902_stack (x0 := x0) (x1 := x1) (R := R)) (cometWithExtendedAssetListCreation_block_902_memory (mem := mem) (x0 := x0) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (cometWithExtendedAssetListCreation_block_902 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `cometWithExtendedAssetListCreation_block_988_taken`. -/
def cometWithExtendedAssetListCreation_block_988_taken_stack {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  (x3 :: R)

/-- Final memory for bytecode block summary `cometWithExtendedAssetListCreation_block_988_taken`. -/
def cometWithExtendedAssetListCreation_block_988_taken_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} : ByteArray :=
  ((UInt256.land x0 (memLoad (x3 + (UInt256.ofNat 448)) ((UInt256.land x0 (UInt256.exp (UInt256.ofNat 10) (UInt256.land x2 x1))).toByteArray.write 0 mem (UInt256.ofNat 576).toNat 32))).toByteArray.write 0 ((UInt256.land x0 (UInt256.exp (UInt256.ofNat 10) (UInt256.land x2 x1))).toByteArray.write 0 mem (UInt256.ofNat 576).toNat 32) (UInt256.ofNat 608).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 988. -/
theorem cometWithExtendedAssetListCreation_block_988_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.ofNat 1000000) (UInt256.land x0 (UInt256.exp (UInt256.ofNat 10) (UInt256.land x2 x1)))) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 988) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 2285) (cometWithExtendedAssetListCreation_block_988_taken_stack (x3 := x3) (R := R)) (cometWithExtendedAssetListCreation_block_988_taken_memory (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3)) (M (M (M aw (UInt256.ofNat 576) (⟨32⟩ : UInt256)) (x3 + (UInt256.ofNat 448)) (⟨32⟩ : UInt256)) (UInt256.ofNat 608) (⟨32⟩ : UInt256)) rdata σ (k + 23) (C + ((73) + (expGasCost (UInt256.land x2 x1)) + (memExpansionCost aw (UInt256.ofNat 576) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 576) (⟨32⟩ : UInt256)) (x3 + (UInt256.ofNat 448)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 576) (⟨32⟩ : UInt256)) (x3 + (UInt256.ofNat 448)) (⟨32⟩ : UInt256)) (UInt256.ofNat 608) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Benchmarks.CompoundIII.Comet.CreationBytecode.decodes_code tail (t := 888) rfl).drop 73 988 rfl
  have r1 := r0.swap2 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.and d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 10) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.exp d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.and d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 576) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.dup2 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.swap1 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := RD.genMstore r9 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push2 (UInt256.ofNat 448) d10.head (by evm_ov)
  have d11 := d10.next 3 rfl
  have r12 := r11.dup4 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.add d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := RD.genMload r13 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.swap1 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.swap2 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.and d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.push2 (UInt256.ofNat 608) d17.head (by evm_ov)
  have d18 := d17.next 3 rfl
  have r19 := RD.genMstore r18 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.pushConst (UInt256.ofNat 1000000) (width := 3) (op := .PUSH3) (by decide) d19.head (by evm_ov)
  have d20 := d19.next (Nat.succ 3) rfl
  have r21 := r20.gt d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.pushConst (UInt256.ofNat 2285) (width := 3) (op := .PUSH3) (by decide) d21.head (by evm_ov)
  have d22 := d21.next (Nat.succ 3) rfl
  have r23 := r22.jumpiT d22.head hcond (Benchmarks.CompoundIII.Comet.CreationBytecode.jumpdest_code tail (t := 2285) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r23 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem cometWithExtendedAssetListCreation_block_988_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.ofNat 1000000) (UInt256.land x0 (UInt256.exp (UInt256.ofNat 10) (UInt256.land x2 x1)))) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 988) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 2285) (cometWithExtendedAssetListCreation_block_988_taken_stack (x3 := x3) (R := R)) (cometWithExtendedAssetListCreation_block_988_taken_memory (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (cometWithExtendedAssetListCreation_block_988_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `cometWithExtendedAssetListCreation_block_988_fallthrough`. -/
def cometWithExtendedAssetListCreation_block_988_fallthrough_stack {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  (x3 :: R)

/-- Final memory for bytecode block summary `cometWithExtendedAssetListCreation_block_988_fallthrough`. -/
def cometWithExtendedAssetListCreation_block_988_fallthrough_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} : ByteArray :=
  ((UInt256.land x0 (memLoad (x3 + (UInt256.ofNat 448)) ((UInt256.land x0 (UInt256.exp (UInt256.ofNat 10) (UInt256.land x2 x1))).toByteArray.write 0 mem (UInt256.ofNat 576).toNat 32))).toByteArray.write 0 ((UInt256.land x0 (UInt256.exp (UInt256.ofNat 10) (UInt256.land x2 x1))).toByteArray.write 0 mem (UInt256.ofNat 576).toNat 32) (UInt256.ofNat 608).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 988. -/
theorem cometWithExtendedAssetListCreation_block_988_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.ofNat 1000000) (UInt256.land x0 (UInt256.exp (UInt256.ofNat 10) (UInt256.land x2 x1)))) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 988) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1024) (cometWithExtendedAssetListCreation_block_988_fallthrough_stack (x3 := x3) (R := R)) (cometWithExtendedAssetListCreation_block_988_fallthrough_memory (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3)) (M (M (M aw (UInt256.ofNat 576) (⟨32⟩ : UInt256)) (x3 + (UInt256.ofNat 448)) (⟨32⟩ : UInt256)) (UInt256.ofNat 608) (⟨32⟩ : UInt256)) rdata σ (k + 23) (C + ((73) + (expGasCost (UInt256.land x2 x1)) + (memExpansionCost aw (UInt256.ofNat 576) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 576) (⟨32⟩ : UInt256)) (x3 + (UInt256.ofNat 448)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 576) (⟨32⟩ : UInt256)) (x3 + (UInt256.ofNat 448)) (⟨32⟩ : UInt256)) (UInt256.ofNat 608) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Benchmarks.CompoundIII.Comet.CreationBytecode.decodes_code tail (t := 888) rfl).drop 73 988 rfl
  have r1 := r0.swap2 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.and d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 10) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.exp d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.and d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 576) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.dup2 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.swap1 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := RD.genMstore r9 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push2 (UInt256.ofNat 448) d10.head (by evm_ov)
  have d11 := d10.next 3 rfl
  have r12 := r11.dup4 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.add d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := RD.genMload r13 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.swap1 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.swap2 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.and d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.push2 (UInt256.ofNat 608) d17.head (by evm_ov)
  have d18 := d17.next 3 rfl
  have r19 := RD.genMstore r18 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.pushConst (UInt256.ofNat 1000000) (width := 3) (op := .PUSH3) (by decide) d19.head (by evm_ov)
  have d20 := d19.next (Nat.succ 3) rfl
  have r21 := r20.gt d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.pushConst (UInt256.ofNat 2285) (width := 3) (op := .PUSH3) (by decide) d21.head (by evm_ov)
  have d22 := d21.next (Nat.succ 3) rfl
  have r23 := r22.jumpiNT d22.head hcond (by evm_ov)
  exact RD.normalizeCounters r23 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem cometWithExtendedAssetListCreation_block_988_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.ofNat 1000000) (UInt256.land x0 (UInt256.exp (UInt256.ofNat 10) (UInt256.land x2 x1)))) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 988) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1024) (cometWithExtendedAssetListCreation_block_988_fallthrough_stack (x3 := x3) (R := R)) (cometWithExtendedAssetListCreation_block_988_fallthrough_memory (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (cometWithExtendedAssetListCreation_block_988_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `cometWithExtendedAssetListCreation_block_1024`. -/
def cometWithExtendedAssetListCreation_block_1024_stack {mem : ByteArray} {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 768) :: (UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 104)) (UInt256.ofNat 1)) (memLoad (x0 + (UInt256.ofNat 608)) ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 104)) (UInt256.ofNat 1)) (memLoad (x0 + (UInt256.ofNat 576)) ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1)) (memLoad (x0 + (UInt256.ofNat 512)) ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1)) (memLoad (x0 + (UInt256.ofNat 480)) ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 104)) (UInt256.ofNat 1)) (memLoad (x0 + (UInt256.ofNat 544)) ((UInt256.div (memLoad (UInt256.ofNat 576) mem) (UInt256.ofNat 1000000)).toByteArray.write 0 mem (UInt256.ofNat 864).toNat 32))).toByteArray.write 0 ((UInt256.div (memLoad (UInt256.ofNat 576) mem) (UInt256.ofNat 1000000)).toByteArray.write 0 mem (UInt256.ofNat 864).toNat 32) (UInt256.ofNat 704).toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 104)) (UInt256.ofNat 1)) (memLoad (x0 + (UInt256.ofNat 544)) ((UInt256.div (memLoad (UInt256.ofNat 576) mem) (UInt256.ofNat 1000000)).toByteArray.write 0 mem (UInt256.ofNat 864).toNat 32))).toByteArray.write 0 ((UInt256.div (memLoad (UInt256.ofNat 576) mem) (UInt256.ofNat 1000000)).toByteArray.write 0 mem (UInt256.ofNat 864).toNat 32) (UInt256.ofNat 704).toNat 32) (UInt256.ofNat 640).toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1)) (memLoad (x0 + (UInt256.ofNat 480)) ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 104)) (UInt256.ofNat 1)) (memLoad (x0 + (UInt256.ofNat 544)) ((UInt256.div (memLoad (UInt256.ofNat 576) mem) (UInt256.ofNat 1000000)).toByteArray.write 0 mem (UInt256.ofNat 864).toNat 32))).toByteArray.write 0 ((UInt256.div (memLoad (UInt256.ofNat 576) mem) (UInt256.ofNat 1000000)).toByteArray.write 0 mem (UInt256.ofNat 864).toNat 32) (UInt256.ofNat 704).toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 104)) (UInt256.ofNat 1)) (memLoad (x0 + (UInt256.ofNat 544)) ((UInt256.div (memLoad (UInt256.ofNat 576) mem) (UInt256.ofNat 1000000)).toByteArray.write 0 mem (UInt256.ofNat 864).toNat 32))).toByteArray.write 0 ((UInt256.div (memLoad (UInt256.ofNat 576) mem) (UInt256.ofNat 1000000)).toByteArray.write 0 mem (UInt256.ofNat 864).toNat 32) (UInt256.ofNat 704).toNat 32) (UInt256.ofNat 640).toNat 32) (UInt256.ofNat 672).toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1)) (memLoad (x0 + (UInt256.ofNat 512)) ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1)) (memLoad (x0 + (UInt256.ofNat 480)) ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 104)) (UInt256.ofNat 1)) (memLoad (x0 + (UInt256.ofNat 544)) ((UInt256.div (memLoad (UInt256.ofNat 576) mem) (UInt256.ofNat 1000000)).toByteArray.write 0 mem (UInt256.ofNat 864).toNat 32))).toByteArray.write 0 ((UInt256.div (memLoad (UInt256.ofNat 576) mem) (UInt256.ofNat 1000000)).toByteArray.write 0 mem (UInt256.ofNat 864).toNat 32) (UInt256.ofNat 704).toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 104)) (UInt256.ofNat 1)) (memLoad (x0 + (UInt256.ofNat 544)) ((UInt256.div (memLoad (UInt256.ofNat 576) mem) (UInt256.ofNat 1000000)).toByteArray.write 0 mem (UInt256.ofNat 864).toNat 32))).toByteArray.write 0 ((UInt256.div (memLoad (UInt256.ofNat 576) mem) (UInt256.ofNat 1000000)).toByteArray.write 0 mem (UInt256.ofNat 864).toNat 32) (UInt256.ofNat 704).toNat 32) (UInt256.ofNat 640).toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1)) (memLoad (x0 + (UInt256.ofNat 480)) ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 104)) (UInt256.ofNat 1)) (memLoad (x0 + (UInt256.ofNat 544)) ((UInt256.div (memLoad (UInt256.ofNat 576) mem) (UInt256.ofNat 1000000)).toByteArray.write 0 mem (UInt256.ofNat 864).toNat 32))).toByteArray.write 0 ((UInt256.div (memLoad (UInt256.ofNat 576) mem) (UInt256.ofNat 1000000)).toByteArray.write 0 mem (UInt256.ofNat 864).toNat 32) (UInt256.ofNat 704).toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 104)) (UInt256.ofNat 1)) (memLoad (x0 + (UInt256.ofNat 544)) ((UInt256.div (memLoad (UInt256.ofNat 576) mem) (UInt256.ofNat 1000000)).toByteArray.write 0 mem (UInt256.ofNat 864).toNat 32))).toByteArray.write 0 ((UInt256.div (memLoad (UInt256.ofNat 576) mem) (UInt256.ofNat 1000000)).toByteArray.write 0 mem (UInt256.ofNat 864).toNat 32) (UInt256.ofNat 704).toNat 32) (UInt256.ofNat 640).toNat 32) (UInt256.ofNat 672).toNat 32) (UInt256.ofNat 736).toNat 32))) :: (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1)) :: (UInt256.ofNat 480) :: (UInt256.ofNat 640) :: (UInt256.ofNat 512) :: x0 :: R)

/-- Final memory for bytecode block summary `cometWithExtendedAssetListCreation_block_1024`. -/
def cometWithExtendedAssetListCreation_block_1024_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 104)) (UInt256.ofNat 1)) (memLoad (x0 + (UInt256.ofNat 576)) ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1)) (memLoad (x0 + (UInt256.ofNat 512)) ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1)) (memLoad (x0 + (UInt256.ofNat 480)) ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 104)) (UInt256.ofNat 1)) (memLoad (x0 + (UInt256.ofNat 544)) ((UInt256.div (memLoad (UInt256.ofNat 576) mem) (UInt256.ofNat 1000000)).toByteArray.write 0 mem (UInt256.ofNat 864).toNat 32))).toByteArray.write 0 ((UInt256.div (memLoad (UInt256.ofNat 576) mem) (UInt256.ofNat 1000000)).toByteArray.write 0 mem (UInt256.ofNat 864).toNat 32) (UInt256.ofNat 704).toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 104)) (UInt256.ofNat 1)) (memLoad (x0 + (UInt256.ofNat 544)) ((UInt256.div (memLoad (UInt256.ofNat 576) mem) (UInt256.ofNat 1000000)).toByteArray.write 0 mem (UInt256.ofNat 864).toNat 32))).toByteArray.write 0 ((UInt256.div (memLoad (UInt256.ofNat 576) mem) (UInt256.ofNat 1000000)).toByteArray.write 0 mem (UInt256.ofNat 864).toNat 32) (UInt256.ofNat 704).toNat 32) (UInt256.ofNat 640).toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1)) (memLoad (x0 + (UInt256.ofNat 480)) ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 104)) (UInt256.ofNat 1)) (memLoad (x0 + (UInt256.ofNat 544)) ((UInt256.div (memLoad (UInt256.ofNat 576) mem) (UInt256.ofNat 1000000)).toByteArray.write 0 mem (UInt256.ofNat 864).toNat 32))).toByteArray.write 0 ((UInt256.div (memLoad (UInt256.ofNat 576) mem) (UInt256.ofNat 1000000)).toByteArray.write 0 mem (UInt256.ofNat 864).toNat 32) (UInt256.ofNat 704).toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 104)) (UInt256.ofNat 1)) (memLoad (x0 + (UInt256.ofNat 544)) ((UInt256.div (memLoad (UInt256.ofNat 576) mem) (UInt256.ofNat 1000000)).toByteArray.write 0 mem (UInt256.ofNat 864).toNat 32))).toByteArray.write 0 ((UInt256.div (memLoad (UInt256.ofNat 576) mem) (UInt256.ofNat 1000000)).toByteArray.write 0 mem (UInt256.ofNat 864).toNat 32) (UInt256.ofNat 704).toNat 32) (UInt256.ofNat 640).toNat 32) (UInt256.ofNat 672).toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1)) (memLoad (x0 + (UInt256.ofNat 512)) ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1)) (memLoad (x0 + (UInt256.ofNat 480)) ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 104)) (UInt256.ofNat 1)) (memLoad (x0 + (UInt256.ofNat 544)) ((UInt256.div (memLoad (UInt256.ofNat 576) mem) (UInt256.ofNat 1000000)).toByteArray.write 0 mem (UInt256.ofNat 864).toNat 32))).toByteArray.write 0 ((UInt256.div (memLoad (UInt256.ofNat 576) mem) (UInt256.ofNat 1000000)).toByteArray.write 0 mem (UInt256.ofNat 864).toNat 32) (UInt256.ofNat 704).toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 104)) (UInt256.ofNat 1)) (memLoad (x0 + (UInt256.ofNat 544)) ((UInt256.div (memLoad (UInt256.ofNat 576) mem) (UInt256.ofNat 1000000)).toByteArray.write 0 mem (UInt256.ofNat 864).toNat 32))).toByteArray.write 0 ((UInt256.div (memLoad (UInt256.ofNat 576) mem) (UInt256.ofNat 1000000)).toByteArray.write 0 mem (UInt256.ofNat 864).toNat 32) (UInt256.ofNat 704).toNat 32) (UInt256.ofNat 640).toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1)) (memLoad (x0 + (UInt256.ofNat 480)) ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 104)) (UInt256.ofNat 1)) (memLoad (x0 + (UInt256.ofNat 544)) ((UInt256.div (memLoad (UInt256.ofNat 576) mem) (UInt256.ofNat 1000000)).toByteArray.write 0 mem (UInt256.ofNat 864).toNat 32))).toByteArray.write 0 ((UInt256.div (memLoad (UInt256.ofNat 576) mem) (UInt256.ofNat 1000000)).toByteArray.write 0 mem (UInt256.ofNat 864).toNat 32) (UInt256.ofNat 704).toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 104)) (UInt256.ofNat 1)) (memLoad (x0 + (UInt256.ofNat 544)) ((UInt256.div (memLoad (UInt256.ofNat 576) mem) (UInt256.ofNat 1000000)).toByteArray.write 0 mem (UInt256.ofNat 864).toNat 32))).toByteArray.write 0 ((UInt256.div (memLoad (UInt256.ofNat 576) mem) (UInt256.ofNat 1000000)).toByteArray.write 0 mem (UInt256.ofNat 864).toNat 32) (UInt256.ofNat 704).toNat 32) (UInt256.ofNat 640).toNat 32) (UInt256.ofNat 672).toNat 32) (UInt256.ofNat 736).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 1024. -/
theorem cometWithExtendedAssetListCreation_block_1024 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1024) (x0 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1119) (cometWithExtendedAssetListCreation_block_1024_stack (mem := mem) (x0 := x0) (R := R)) (cometWithExtendedAssetListCreation_block_1024_memory (mem := mem) (x0 := x0)) (M (M (M (M (M (M (M (M (M (M (M aw (UInt256.ofNat 576) (⟨32⟩ : UInt256)) (UInt256.ofNat 864) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 544)) (⟨32⟩ : UInt256)) (UInt256.ofNat 704) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 480)) (⟨32⟩ : UInt256)) (UInt256.ofNat 640) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 512)) (⟨32⟩ : UInt256)) (UInt256.ofNat 672) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 576)) (⟨32⟩ : UInt256)) (UInt256.ofNat 736) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 608)) (⟨32⟩ : UInt256)) rdata σ (k + 64) (C + ((194) + (memExpansionCost aw (UInt256.ofNat 576) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 576) (⟨32⟩ : UInt256)) (UInt256.ofNat 864) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 576) (⟨32⟩ : UInt256)) (UInt256.ofNat 864) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 544)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw (UInt256.ofNat 576) (⟨32⟩ : UInt256)) (UInt256.ofNat 864) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 544)) (⟨32⟩ : UInt256)) (UInt256.ofNat 704) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M aw (UInt256.ofNat 576) (⟨32⟩ : UInt256)) (UInt256.ofNat 864) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 544)) (⟨32⟩ : UInt256)) (UInt256.ofNat 704) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 480)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw (UInt256.ofNat 576) (⟨32⟩ : UInt256)) (UInt256.ofNat 864) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 544)) (⟨32⟩ : UInt256)) (UInt256.ofNat 704) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 480)) (⟨32⟩ : UInt256)) (UInt256.ofNat 640) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M aw (UInt256.ofNat 576) (⟨32⟩ : UInt256)) (UInt256.ofNat 864) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 544)) (⟨32⟩ : UInt256)) (UInt256.ofNat 704) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 480)) (⟨32⟩ : UInt256)) (UInt256.ofNat 640) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 512)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M aw (UInt256.ofNat 576) (⟨32⟩ : UInt256)) (UInt256.ofNat 864) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 544)) (⟨32⟩ : UInt256)) (UInt256.ofNat 704) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 480)) (⟨32⟩ : UInt256)) (UInt256.ofNat 640) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 512)) (⟨32⟩ : UInt256)) (UInt256.ofNat 672) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M aw (UInt256.ofNat 576) (⟨32⟩ : UInt256)) (UInt256.ofNat 864) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 544)) (⟨32⟩ : UInt256)) (UInt256.ofNat 704) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 480)) (⟨32⟩ : UInt256)) (UInt256.ofNat 640) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 512)) (⟨32⟩ : UInt256)) (UInt256.ofNat 672) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 576)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M (M aw (UInt256.ofNat 576) (⟨32⟩ : UInt256)) (UInt256.ofNat 864) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 544)) (⟨32⟩ : UInt256)) (UInt256.ofNat 704) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 480)) (⟨32⟩ : UInt256)) (UInt256.ofNat 640) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 512)) (⟨32⟩ : UInt256)) (UInt256.ofNat 672) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 576)) (⟨32⟩ : UInt256)) (UInt256.ofNat 736) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M (M (M aw (UInt256.ofNat 576) (⟨32⟩ : UInt256)) (UInt256.ofNat 864) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 544)) (⟨32⟩ : UInt256)) (UInt256.ofNat 704) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 480)) (⟨32⟩ : UInt256)) (UInt256.ofNat 640) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 512)) (⟨32⟩ : UInt256)) (UInt256.ofNat 672) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 576)) (⟨32⟩ : UInt256)) (UInt256.ofNat 736) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 608)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Benchmarks.CompoundIII.Comet.CreationBytecode.decodes_code tail (t := 888) rfl).drop 96 1024 rfl
  have r1 := r0.push2 (UInt256.ofNat 576) d0.head (by evm_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.dup1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := RD.genMload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 1000000) (width := 3) (op := .PUSH3) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 3) rfl
  have r5 := r4.swap1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.div d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 864) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := RD.genMstore r7 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (UInt256.ofNat 544) d8.head (by evm_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.dup3 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.add d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := RD.genMload r11 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 1) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.push1 (UInt256.ofNat 1) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.push1 (UInt256.ofNat 104) d14.head (by evm_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.shl d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.sub d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.swap1 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.dup2 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.and d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push2 (UInt256.ofNat 704) d20.head (by evm_ov)
  have d21 := d20.next 3 rfl
  have r22 := RD.genMstore r21 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.push2 (UInt256.ofNat 480) d22.head (by evm_ov)
  have d23 := d22.next 3 rfl
  have r24 := r23.dup1 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.dup5 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.add d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := RD.genMload r26 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.push1 (UInt256.ofNat 1) d27.head (by evm_ov)
  have d28 := d27.next 2 rfl
  have r29 := r28.push1 (UInt256.ofNat 1) d28.head (by evm_ov)
  have d29 := d28.next 2 rfl
  have r30 := r29.push1 (UInt256.ofNat 64) d29.head (by evm_ov)
  have d30 := d29.next 2 rfl
  have r31 := r30.shl d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.sub d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.swap1 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.dup2 d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.and d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.push2 (UInt256.ofNat 640) d35.head (by evm_ov)
  have d36 := d35.next 3 rfl
  have r37 := r36.swap1 d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.dup2 d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := RD.genMstore r38 d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.push2 (UInt256.ofNat 512) d39.head (by evm_ov)
  have d40 := d39.next 3 rfl
  have r41 := r40.dup1 d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.dup8 d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.add d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := RD.genMload r43 d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.dup4 d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := r45.and d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.push2 (UInt256.ofNat 672) d46.head (by evm_ov)
  have d47 := d46.next 3 rfl
  have r48 := RD.genMstore r47 d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  have r49 := r48.swap5 d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := r49.dup7 d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := r50.add d50.head (by evm_ov)
  have d51 := d50.next 1 rfl
  have r52 := RD.genMload r51 d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := r52.dup5 d52.head (by evm_ov)
  have d53 := d52.next 1 rfl
  have r54 := r53.and d53.head (by evm_ov)
  have d54 := d53.next 1 rfl
  have r55 := r54.push2 (UInt256.ofNat 736) d54.head (by evm_ov)
  have d55 := d54.next 3 rfl
  have r56 := RD.genMstore r55 d55.head (by evm_ov)
  have d56 := d55.next 1 rfl
  have r57 := r56.push2 (UInt256.ofNat 608) d56.head (by evm_ov)
  have d57 := d56.next 3 rfl
  have r58 := r57.dup7 d57.head (by evm_ov)
  have d58 := d57.next 1 rfl
  have r59 := r58.add d58.head (by evm_ov)
  have d59 := d58.next 1 rfl
  have r60 := RD.genMload r59 d59.head (by evm_ov)
  have d60 := d59.next 1 rfl
  have r61 := r60.swap1 d60.head (by evm_ov)
  have d61 := d60.next 1 rfl
  have r62 := r61.swap4 d61.head (by evm_ov)
  have d62 := d61.next 1 rfl
  have r63 := r62.and d62.head (by evm_ov)
  have d63 := d62.next 1 rfl
  have r64 := r63.push2 (UInt256.ofNat 768) d63.head (by evm_ov)
  exact RD.normalizeCounters r64 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem cometWithExtendedAssetListCreation_block_1024_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1024) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1119) (cometWithExtendedAssetListCreation_block_1024_stack (mem := mem) (x0 := x0) (R := R)) (cometWithExtendedAssetListCreation_block_1024_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (cometWithExtendedAssetListCreation_block_1024 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `cometWithExtendedAssetListCreation_block_1119`. -/
def cometWithExtendedAssetListCreation_block_1119_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {R : List UInt256} : List UInt256 :=
  (x2 :: (memLoad (x6 + (UInt256.ofNat 288)) ((UInt256.land x2 (UInt256.div (UInt256.land x2 (memLoad (x6 + (UInt256.ofNat 256)) ((UInt256.land x2 (UInt256.div (UInt256.land x2 (memLoad (x6 + (UInt256.ofNat 224)) ((UInt256.land x2 (UInt256.div (UInt256.land x2 (memLoad (x6 + (UInt256.ofNat 192)) ((UInt256.land x2 (memLoad (x6 + (UInt256.ofNat 160)) (x1.toByteArray.write 0 mem x0.toNat 32))).toByteArray.write 0 (x1.toByteArray.write 0 mem x0.toNat 32) (UInt256.ofNat 288).toNat 32))) (UInt256.ofNat 31536000))).toByteArray.write 0 ((UInt256.land x2 (memLoad (x6 + (UInt256.ofNat 160)) (x1.toByteArray.write 0 mem x0.toNat 32))).toByteArray.write 0 (x1.toByteArray.write 0 mem x0.toNat 32) (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32))) (UInt256.ofNat 31536000))).toByteArray.write 0 ((UInt256.land x2 (UInt256.div (UInt256.land x2 (memLoad (x6 + (UInt256.ofNat 192)) ((UInt256.land x2 (memLoad (x6 + (UInt256.ofNat 160)) (x1.toByteArray.write 0 mem x0.toNat 32))).toByteArray.write 0 (x1.toByteArray.write 0 mem x0.toNat 32) (UInt256.ofNat 288).toNat 32))) (UInt256.ofNat 31536000))).toByteArray.write 0 ((UInt256.land x2 (memLoad (x6 + (UInt256.ofNat 160)) (x1.toByteArray.write 0 mem x0.toNat 32))).toByteArray.write 0 (x1.toByteArray.write 0 mem x0.toNat 32) (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32) (UInt256.ofNat 352).toNat 32))) (UInt256.ofNat 31536000))).toByteArray.write 0 ((UInt256.land x2 (UInt256.div (UInt256.land x2 (memLoad (x6 + (UInt256.ofNat 224)) ((UInt256.land x2 (UInt256.div (UInt256.land x2 (memLoad (x6 + (UInt256.ofNat 192)) ((UInt256.land x2 (memLoad (x6 + (UInt256.ofNat 160)) (x1.toByteArray.write 0 mem x0.toNat 32))).toByteArray.write 0 (x1.toByteArray.write 0 mem x0.toNat 32) (UInt256.ofNat 288).toNat 32))) (UInt256.ofNat 31536000))).toByteArray.write 0 ((UInt256.land x2 (memLoad (x6 + (UInt256.ofNat 160)) (x1.toByteArray.write 0 mem x0.toNat 32))).toByteArray.write 0 (x1.toByteArray.write 0 mem x0.toNat 32) (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32))) (UInt256.ofNat 31536000))).toByteArray.write 0 ((UInt256.land x2 (UInt256.div (UInt256.land x2 (memLoad (x6 + (UInt256.ofNat 192)) ((UInt256.land x2 (memLoad (x6 + (UInt256.ofNat 160)) (x1.toByteArray.write 0 mem x0.toNat 32))).toByteArray.write 0 (x1.toByteArray.write 0 mem x0.toNat 32) (UInt256.ofNat 288).toNat 32))) (UInt256.ofNat 31536000))).toByteArray.write 0 ((UInt256.land x2 (memLoad (x6 + (UInt256.ofNat 160)) (x1.toByteArray.write 0 mem x0.toNat 32))).toByteArray.write 0 (x1.toByteArray.write 0 mem x0.toNat 32) (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32) (UInt256.ofNat 352).toNat 32) (UInt256.ofNat 384).toNat 32)) :: (UInt256.ofNat 256) :: (UInt256.ofNat 352) :: (UInt256.ofNat 320) :: (UInt256.ofNat 31536000) :: (UInt256.ofNat 384) :: x2 :: x3 :: x4 :: x5 :: x6 :: R)

/-- Final memory for bytecode block summary `cometWithExtendedAssetListCreation_block_1119`. -/
def cometWithExtendedAssetListCreation_block_1119_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x6 : UInt256} : ByteArray :=
  ((UInt256.land x2 (UInt256.div (UInt256.land x2 (memLoad (x6 + (UInt256.ofNat 256)) ((UInt256.land x2 (UInt256.div (UInt256.land x2 (memLoad (x6 + (UInt256.ofNat 224)) ((UInt256.land x2 (UInt256.div (UInt256.land x2 (memLoad (x6 + (UInt256.ofNat 192)) ((UInt256.land x2 (memLoad (x6 + (UInt256.ofNat 160)) (x1.toByteArray.write 0 mem x0.toNat 32))).toByteArray.write 0 (x1.toByteArray.write 0 mem x0.toNat 32) (UInt256.ofNat 288).toNat 32))) (UInt256.ofNat 31536000))).toByteArray.write 0 ((UInt256.land x2 (memLoad (x6 + (UInt256.ofNat 160)) (x1.toByteArray.write 0 mem x0.toNat 32))).toByteArray.write 0 (x1.toByteArray.write 0 mem x0.toNat 32) (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32))) (UInt256.ofNat 31536000))).toByteArray.write 0 ((UInt256.land x2 (UInt256.div (UInt256.land x2 (memLoad (x6 + (UInt256.ofNat 192)) ((UInt256.land x2 (memLoad (x6 + (UInt256.ofNat 160)) (x1.toByteArray.write 0 mem x0.toNat 32))).toByteArray.write 0 (x1.toByteArray.write 0 mem x0.toNat 32) (UInt256.ofNat 288).toNat 32))) (UInt256.ofNat 31536000))).toByteArray.write 0 ((UInt256.land x2 (memLoad (x6 + (UInt256.ofNat 160)) (x1.toByteArray.write 0 mem x0.toNat 32))).toByteArray.write 0 (x1.toByteArray.write 0 mem x0.toNat 32) (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32) (UInt256.ofNat 352).toNat 32))) (UInt256.ofNat 31536000))).toByteArray.write 0 ((UInt256.land x2 (UInt256.div (UInt256.land x2 (memLoad (x6 + (UInt256.ofNat 224)) ((UInt256.land x2 (UInt256.div (UInt256.land x2 (memLoad (x6 + (UInt256.ofNat 192)) ((UInt256.land x2 (memLoad (x6 + (UInt256.ofNat 160)) (x1.toByteArray.write 0 mem x0.toNat 32))).toByteArray.write 0 (x1.toByteArray.write 0 mem x0.toNat 32) (UInt256.ofNat 288).toNat 32))) (UInt256.ofNat 31536000))).toByteArray.write 0 ((UInt256.land x2 (memLoad (x6 + (UInt256.ofNat 160)) (x1.toByteArray.write 0 mem x0.toNat 32))).toByteArray.write 0 (x1.toByteArray.write 0 mem x0.toNat 32) (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32))) (UInt256.ofNat 31536000))).toByteArray.write 0 ((UInt256.land x2 (UInt256.div (UInt256.land x2 (memLoad (x6 + (UInt256.ofNat 192)) ((UInt256.land x2 (memLoad (x6 + (UInt256.ofNat 160)) (x1.toByteArray.write 0 mem x0.toNat 32))).toByteArray.write 0 (x1.toByteArray.write 0 mem x0.toNat 32) (UInt256.ofNat 288).toNat 32))) (UInt256.ofNat 31536000))).toByteArray.write 0 ((UInt256.land x2 (memLoad (x6 + (UInt256.ofNat 160)) (x1.toByteArray.write 0 mem x0.toNat 32))).toByteArray.write 0 (x1.toByteArray.write 0 mem x0.toNat 32) (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320).toNat 32) (UInt256.ofNat 352).toNat 32) (UInt256.ofNat 384).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 1119. -/
theorem cometWithExtendedAssetListCreation_block_1119 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 13 ≤ 1024)
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1119) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1200) (cometWithExtendedAssetListCreation_block_1119_stack (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) (cometWithExtendedAssetListCreation_block_1119_memory (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x6 := x6)) (M (M (M (M (M (M (M (M (M (M aw x0 (⟨32⟩ : UInt256)) (x6 + (UInt256.ofNat 160)) (⟨32⟩ : UInt256)) (UInt256.ofNat 288) (⟨32⟩ : UInt256)) (x6 + (UInt256.ofNat 192)) (⟨32⟩ : UInt256)) (UInt256.ofNat 320) (⟨32⟩ : UInt256)) (x6 + (UInt256.ofNat 224)) (⟨32⟩ : UInt256)) (UInt256.ofNat 352) (⟨32⟩ : UInt256)) (x6 + (UInt256.ofNat 256)) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) (x6 + (UInt256.ofNat 288)) (⟨32⟩ : UInt256)) rdata σ (k + 64) (C + ((198) + (memExpansionCost aw x0 (⟨32⟩ : UInt256)) + (memExpansionCost (M aw x0 (⟨32⟩ : UInt256)) (x6 + (UInt256.ofNat 160)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw x0 (⟨32⟩ : UInt256)) (x6 + (UInt256.ofNat 160)) (⟨32⟩ : UInt256)) (UInt256.ofNat 288) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw x0 (⟨32⟩ : UInt256)) (x6 + (UInt256.ofNat 160)) (⟨32⟩ : UInt256)) (UInt256.ofNat 288) (⟨32⟩ : UInt256)) (x6 + (UInt256.ofNat 192)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M aw x0 (⟨32⟩ : UInt256)) (x6 + (UInt256.ofNat 160)) (⟨32⟩ : UInt256)) (UInt256.ofNat 288) (⟨32⟩ : UInt256)) (x6 + (UInt256.ofNat 192)) (⟨32⟩ : UInt256)) (UInt256.ofNat 320) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw x0 (⟨32⟩ : UInt256)) (x6 + (UInt256.ofNat 160)) (⟨32⟩ : UInt256)) (UInt256.ofNat 288) (⟨32⟩ : UInt256)) (x6 + (UInt256.ofNat 192)) (⟨32⟩ : UInt256)) (UInt256.ofNat 320) (⟨32⟩ : UInt256)) (x6 + (UInt256.ofNat 224)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M aw x0 (⟨32⟩ : UInt256)) (x6 + (UInt256.ofNat 160)) (⟨32⟩ : UInt256)) (UInt256.ofNat 288) (⟨32⟩ : UInt256)) (x6 + (UInt256.ofNat 192)) (⟨32⟩ : UInt256)) (UInt256.ofNat 320) (⟨32⟩ : UInt256)) (x6 + (UInt256.ofNat 224)) (⟨32⟩ : UInt256)) (UInt256.ofNat 352) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M aw x0 (⟨32⟩ : UInt256)) (x6 + (UInt256.ofNat 160)) (⟨32⟩ : UInt256)) (UInt256.ofNat 288) (⟨32⟩ : UInt256)) (x6 + (UInt256.ofNat 192)) (⟨32⟩ : UInt256)) (UInt256.ofNat 320) (⟨32⟩ : UInt256)) (x6 + (UInt256.ofNat 224)) (⟨32⟩ : UInt256)) (UInt256.ofNat 352) (⟨32⟩ : UInt256)) (x6 + (UInt256.ofNat 256)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M aw x0 (⟨32⟩ : UInt256)) (x6 + (UInt256.ofNat 160)) (⟨32⟩ : UInt256)) (UInt256.ofNat 288) (⟨32⟩ : UInt256)) (x6 + (UInt256.ofNat 192)) (⟨32⟩ : UInt256)) (UInt256.ofNat 320) (⟨32⟩ : UInt256)) (x6 + (UInt256.ofNat 224)) (⟨32⟩ : UInt256)) (UInt256.ofNat 352) (⟨32⟩ : UInt256)) (x6 + (UInt256.ofNat 256)) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M (M aw x0 (⟨32⟩ : UInt256)) (x6 + (UInt256.ofNat 160)) (⟨32⟩ : UInt256)) (UInt256.ofNat 288) (⟨32⟩ : UInt256)) (x6 + (UInt256.ofNat 192)) (⟨32⟩ : UInt256)) (UInt256.ofNat 320) (⟨32⟩ : UInt256)) (x6 + (UInt256.ofNat 224)) (⟨32⟩ : UInt256)) (UInt256.ofNat 352) (⟨32⟩ : UInt256)) (x6 + (UInt256.ofNat 256)) (⟨32⟩ : UInt256)) (UInt256.ofNat 384) (⟨32⟩ : UInt256)) (x6 + (UInt256.ofNat 288)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Benchmarks.CompoundIII.Comet.CreationBytecode.decodes_code tail (t := 888) rfl).drop 160 1119 rfl
  have r1 := RD.genMstore r0 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 160) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup6 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := RD.genMload r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup2 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.and d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (UInt256.ofNat 288) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.swap1 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup2 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := RD.genMstore r10 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 192) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.dup7 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.add d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := RD.genMload r14 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push4 (UInt256.ofNat 31536000) d15.head (by evm_ov)
  have d16 := d15.next 5 rfl
  have r17 := r16.swap1 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.dup4 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.and d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.dup2 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.swap1 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.div d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.dup4 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.and d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.push2 (UInt256.ofNat 320) d24.head (by evm_ov)
  have d25 := d24.next 3 rfl
  have r26 := r25.swap1 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.dup2 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := RD.genMstore r27 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.push1 (UInt256.ofNat 224) d28.head (by evm_ov)
  have d29 := d28.next 2 rfl
  have r30 := r29.dup9 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.add d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := RD.genMload r31 d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.dup5 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.and d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.dup3 d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.swap1 d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.div d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.dup5 d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.and d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.push2 (UInt256.ofNat 352) d39.head (by evm_ov)
  have d40 := d39.next 3 rfl
  have r41 := r40.swap1 d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.dup2 d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := RD.genMstore r42 d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.push2 (UInt256.ofNat 256) d43.head (by evm_ov)
  have d44 := d43.next 3 rfl
  have r45 := r44.dup1 d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := r45.dup11 d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.add d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := RD.genMload r47 d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  have r49 := r48.dup7 d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := r49.and d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := r50.dup5 d50.head (by evm_ov)
  have d51 := d50.next 1 rfl
  have r52 := r51.swap1 d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := r52.div d52.head (by evm_ov)
  have d53 := d52.next 1 rfl
  have r54 := r53.dup7 d53.head (by evm_ov)
  have d54 := d53.next 1 rfl
  have r55 := r54.and d54.head (by evm_ov)
  have d55 := d54.next 1 rfl
  have r56 := r55.push2 (UInt256.ofNat 384) d55.head (by evm_ov)
  have d56 := d55.next 3 rfl
  have r57 := r56.swap1 d56.head (by evm_ov)
  have d57 := d56.next 1 rfl
  have r58 := r57.dup2 d57.head (by evm_ov)
  have d58 := d57.next 1 rfl
  have r59 := RD.genMstore r58 d58.head (by evm_ov)
  have d59 := d58.next 1 rfl
  have r60 := r59.swap5 d59.head (by evm_ov)
  have d60 := d59.next 1 rfl
  have r61 := r60.dup11 d60.head (by evm_ov)
  have d61 := d60.next 1 rfl
  have r62 := r61.add d61.head (by evm_ov)
  have d62 := d61.next 1 rfl
  have r63 := RD.genMload r62 d62.head (by evm_ov)
  have d63 := d62.next 1 rfl
  have r64 := r63.dup7 d63.head (by evm_ov)
  exact RD.normalizeCounters r64 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem cometWithExtendedAssetListCreation_block_1119_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 13 ≤ 1024)
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1119) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1200) (cometWithExtendedAssetListCreation_block_1119_stack (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) (cometWithExtendedAssetListCreation_block_1119_memory (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x6 := x6)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (cometWithExtendedAssetListCreation_block_1119 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `cometWithExtendedAssetListCreation_block_1200`. -/
def cometWithExtendedAssetListCreation_block_1200_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {x8 : UInt256} {x9 : UInt256} {x10 : UInt256} {x11 : UInt256} {R : List UInt256} : List UInt256 :=
  ((memLoad x2 ((UInt256.land (UInt256.ofNat 255) (memLoad (memLoad (x11 + x9) ((UInt256.land (UInt256.div (UInt256.land x7 (memLoad (x11 + x6) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32))) x5) x7).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32) x10.toNat 32)) ((UInt256.land (UInt256.div (UInt256.land x7 (memLoad (x11 + x6) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32))) x5) x7).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32) x10.toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.div (UInt256.land x7 (memLoad (x11 + x6) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32))) x5) x7).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32) x10.toNat 32) (UInt256.ofNat 832).toNat 32)) :: (UInt256.ofNat 4) :: (memLoad (UInt256.ofNat 64) ((UInt256.land (UInt256.ofNat 255) (memLoad (memLoad (x11 + x9) ((UInt256.land (UInt256.div (UInt256.land x7 (memLoad (x11 + x6) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32))) x5) x7).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32) x10.toNat 32)) ((UInt256.land (UInt256.div (UInt256.land x7 (memLoad (x11 + x6) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32))) x5) x7).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32) x10.toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.div (UInt256.land x7 (memLoad (x11 + x6) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32))) x5) x7).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32) x10.toNat 32) (UInt256.ofNat 832).toNat 32)) :: (UInt256.ofNat 32) :: x11 :: (memLoad (UInt256.ofNat 64) ((UInt256.land (UInt256.ofNat 255) (memLoad (memLoad (x11 + x9) ((UInt256.land (UInt256.div (UInt256.land x7 (memLoad (x11 + x6) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32))) x5) x7).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32) x10.toNat 32)) ((UInt256.land (UInt256.div (UInt256.land x7 (memLoad (x11 + x6) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32))) x5) x7).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32) x10.toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.div (UInt256.land x7 (memLoad (x11 + x6) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32))) x5) x7).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32) x10.toNat 32) (UInt256.ofNat 832).toNat 32)) :: R)

/-- Final memory for bytecode block summary `cometWithExtendedAssetListCreation_block_1200`. -/
def cometWithExtendedAssetListCreation_block_1200_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {x8 : UInt256} {x9 : UInt256} {x10 : UInt256} {x11 : UInt256} : ByteArray :=
  ((UInt256.shiftLeft (UInt256.ofNat 235428955) (UInt256.ofNat 227)).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 255) (memLoad (memLoad (x11 + x9) ((UInt256.land (UInt256.div (UInt256.land x7 (memLoad (x11 + x6) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32))) x5) x7).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32) x10.toNat 32)) ((UInt256.land (UInt256.div (UInt256.land x7 (memLoad (x11 + x6) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32))) x5) x7).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32) x10.toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.div (UInt256.land x7 (memLoad (x11 + x6) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32))) x5) x7).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32) x10.toNat 32) (UInt256.ofNat 832).toNat 32) (memLoad (UInt256.ofNat 64) ((UInt256.land (UInt256.ofNat 255) (memLoad (memLoad (x11 + x9) ((UInt256.land (UInt256.div (UInt256.land x7 (memLoad (x11 + x6) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32))) x5) x7).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32) x10.toNat 32)) ((UInt256.land (UInt256.div (UInt256.land x7 (memLoad (x11 + x6) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32))) x5) x7).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32) x10.toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.div (UInt256.land x7 (memLoad (x11 + x6) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32))) x5) x7).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32) x10.toNat 32) (UInt256.ofNat 832).toNat 32)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 1200. -/
theorem cometWithExtendedAssetListCreation_block_1200 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : UInt256} {R : List UInt256}
    (hstack : R.length + 12 ≤ 1024)
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1200) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1279) (cometWithExtendedAssetListCreation_block_1200_stack (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (x11 := x11) (R := R)) (cometWithExtendedAssetListCreation_block_1200_memory (mem := mem) (x0 := x0) (x1 := x1) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (x11 := x11)) (M (M (M (M (M (M (M (M (M (M (M (M (M aw (UInt256.ofNat 416) (⟨32⟩ : UInt256)) (x11 + x4) (⟨32⟩ : UInt256)) (UInt256.ofNat 448) (⟨32⟩ : UInt256)) (x11 + x3) (⟨32⟩ : UInt256)) x8 (⟨32⟩ : UInt256)) (x11 + x6) (⟨32⟩ : UInt256)) x10 (⟨32⟩ : UInt256)) (x11 + x9) (⟨32⟩ : UInt256)) (memLoad (x11 + x9) ((UInt256.land (UInt256.div (UInt256.land x7 (memLoad (x11 + x6) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32))) x5) x7).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32) x10.toNat 32)) (⟨32⟩ : UInt256)) (UInt256.ofNat 832) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) ((UInt256.land (UInt256.ofNat 255) (memLoad (memLoad (x11 + x9) ((UInt256.land (UInt256.div (UInt256.land x7 (memLoad (x11 + x6) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32))) x5) x7).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32) x10.toNat 32)) ((UInt256.land (UInt256.div (UInt256.land x7 (memLoad (x11 + x6) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32))) x5) x7).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32) x10.toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.div (UInt256.land x7 (memLoad (x11 + x6) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32))) x5) x7).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32) x10.toNat 32) (UInt256.ofNat 832).toNat 32)) (⟨32⟩ : UInt256)) rdata σ (k + 64) (C + ((198) + (memExpansionCost aw (UInt256.ofNat 416) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 416) (⟨32⟩ : UInt256)) (x11 + x4) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 416) (⟨32⟩ : UInt256)) (x11 + x4) (⟨32⟩ : UInt256)) (UInt256.ofNat 448) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw (UInt256.ofNat 416) (⟨32⟩ : UInt256)) (x11 + x4) (⟨32⟩ : UInt256)) (UInt256.ofNat 448) (⟨32⟩ : UInt256)) (x11 + x3) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M aw (UInt256.ofNat 416) (⟨32⟩ : UInt256)) (x11 + x4) (⟨32⟩ : UInt256)) (UInt256.ofNat 448) (⟨32⟩ : UInt256)) (x11 + x3) (⟨32⟩ : UInt256)) x8 (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw (UInt256.ofNat 416) (⟨32⟩ : UInt256)) (x11 + x4) (⟨32⟩ : UInt256)) (UInt256.ofNat 448) (⟨32⟩ : UInt256)) (x11 + x3) (⟨32⟩ : UInt256)) x8 (⟨32⟩ : UInt256)) (x11 + x6) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M aw (UInt256.ofNat 416) (⟨32⟩ : UInt256)) (x11 + x4) (⟨32⟩ : UInt256)) (UInt256.ofNat 448) (⟨32⟩ : UInt256)) (x11 + x3) (⟨32⟩ : UInt256)) x8 (⟨32⟩ : UInt256)) (x11 + x6) (⟨32⟩ : UInt256)) x10 (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M aw (UInt256.ofNat 416) (⟨32⟩ : UInt256)) (x11 + x4) (⟨32⟩ : UInt256)) (UInt256.ofNat 448) (⟨32⟩ : UInt256)) (x11 + x3) (⟨32⟩ : UInt256)) x8 (⟨32⟩ : UInt256)) (x11 + x6) (⟨32⟩ : UInt256)) x10 (⟨32⟩ : UInt256)) (x11 + x9) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M aw (UInt256.ofNat 416) (⟨32⟩ : UInt256)) (x11 + x4) (⟨32⟩ : UInt256)) (UInt256.ofNat 448) (⟨32⟩ : UInt256)) (x11 + x3) (⟨32⟩ : UInt256)) x8 (⟨32⟩ : UInt256)) (x11 + x6) (⟨32⟩ : UInt256)) x10 (⟨32⟩ : UInt256)) (x11 + x9) (⟨32⟩ : UInt256)) (memLoad (x11 + x9) ((UInt256.land (UInt256.div (UInt256.land x7 (memLoad (x11 + x6) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32))) x5) x7).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32) x10.toNat 32)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M (M aw (UInt256.ofNat 416) (⟨32⟩ : UInt256)) (x11 + x4) (⟨32⟩ : UInt256)) (UInt256.ofNat 448) (⟨32⟩ : UInt256)) (x11 + x3) (⟨32⟩ : UInt256)) x8 (⟨32⟩ : UInt256)) (x11 + x6) (⟨32⟩ : UInt256)) x10 (⟨32⟩ : UInt256)) (x11 + x9) (⟨32⟩ : UInt256)) (memLoad (x11 + x9) ((UInt256.land (UInt256.div (UInt256.land x7 (memLoad (x11 + x6) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32))) x5) x7).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32) x10.toNat 32)) (⟨32⟩ : UInt256)) (UInt256.ofNat 832) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M (M (M aw (UInt256.ofNat 416) (⟨32⟩ : UInt256)) (x11 + x4) (⟨32⟩ : UInt256)) (UInt256.ofNat 448) (⟨32⟩ : UInt256)) (x11 + x3) (⟨32⟩ : UInt256)) x8 (⟨32⟩ : UInt256)) (x11 + x6) (⟨32⟩ : UInt256)) x10 (⟨32⟩ : UInt256)) (x11 + x9) (⟨32⟩ : UInt256)) (memLoad (x11 + x9) ((UInt256.land (UInt256.div (UInt256.land x7 (memLoad (x11 + x6) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32))) x5) x7).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32) x10.toNat 32)) (⟨32⟩ : UInt256)) (UInt256.ofNat 832) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M (M (M (M aw (UInt256.ofNat 416) (⟨32⟩ : UInt256)) (x11 + x4) (⟨32⟩ : UInt256)) (UInt256.ofNat 448) (⟨32⟩ : UInt256)) (x11 + x3) (⟨32⟩ : UInt256)) x8 (⟨32⟩ : UInt256)) (x11 + x6) (⟨32⟩ : UInt256)) x10 (⟨32⟩ : UInt256)) (x11 + x9) (⟨32⟩ : UInt256)) (memLoad (x11 + x9) ((UInt256.land (UInt256.div (UInt256.land x7 (memLoad (x11 + x6) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32))) x5) x7).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32) x10.toNat 32)) (⟨32⟩ : UInt256)) (UInt256.ofNat 832) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M (M (M (M (M aw (UInt256.ofNat 416) (⟨32⟩ : UInt256)) (x11 + x4) (⟨32⟩ : UInt256)) (UInt256.ofNat 448) (⟨32⟩ : UInt256)) (x11 + x3) (⟨32⟩ : UInt256)) x8 (⟨32⟩ : UInt256)) (x11 + x6) (⟨32⟩ : UInt256)) x10 (⟨32⟩ : UInt256)) (x11 + x9) (⟨32⟩ : UInt256)) (memLoad (x11 + x9) ((UInt256.land (UInt256.div (UInt256.land x7 (memLoad (x11 + x6) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32))) x5) x7).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32) x10.toNat 32)) (⟨32⟩ : UInt256)) (UInt256.ofNat 832) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) ((UInt256.land (UInt256.ofNat 255) (memLoad (memLoad (x11 + x9) ((UInt256.land (UInt256.div (UInt256.land x7 (memLoad (x11 + x6) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32))) x5) x7).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32) x10.toNat 32)) ((UInt256.land (UInt256.div (UInt256.land x7 (memLoad (x11 + x6) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32))) x5) x7).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32) x10.toNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.div (UInt256.land x7 (memLoad (x11 + x6) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32))) x5) x7).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x3) ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x7 (UInt256.div (UInt256.land x7 (memLoad (x11 + x4) ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32))) x5)).toByteArray.write 0 ((UInt256.land x0 x1).toByteArray.write 0 mem (UInt256.ofNat 416).toNat 32) (UInt256.ofNat 448).toNat 32) x8.toNat 32) x10.toNat 32) (UInt256.ofNat 832).toNat 32)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Benchmarks.CompoundIII.Comet.CreationBytecode.decodes_code tail (t := 888) rfl).drop 224 1200 rfl
  have r1 := r0.and d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 416) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup10 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.add d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := RD.genMload r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup6 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.and d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup4 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.swap1 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.div d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.dup6 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.and d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 448) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := RD.genMstore r15 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.dup9 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.add d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := RD.genMload r18 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.dup5 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.and d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.dup3 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.swap1 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.div d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.dup5 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.and d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.swap1 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.swap5 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := RD.genMstore r28 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.swap1 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.dup7 d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.add d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := RD.genMload r32 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.dup3 d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.and d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.div d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.and d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.swap1 d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.swap3 d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := RD.genMstore r39 d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.dup3 d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.add d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := RD.genMload r42 d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := RD.genMload r43 d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.push1 (UInt256.ofNat 255) d44.head (by evm_ov)
  have d45 := d44.next 2 rfl
  have r46 := r45.and d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.push2 (UInt256.ofNat 832) d46.head (by evm_ov)
  have d47 := d46.next 3 rfl
  have r48 := RD.genMstore r47 d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  have r49 := RD.genMload r48 d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := r49.push1 (UInt256.ofNat 64) d49.head (by evm_ov)
  have d50 := d49.next 2 rfl
  have r51 := RD.genMload r50 d50.head (by evm_ov)
  have d51 := d50.next 1 rfl
  have r52 := r51.push4 (UInt256.ofNat 235428955) d51.head (by evm_ov)
  have d52 := d51.next 5 rfl
  have r53 := r52.push1 (UInt256.ofNat 227) d52.head (by evm_ov)
  have d53 := d52.next 2 rfl
  have r54 := r53.shl d53.head (by evm_ov)
  have d54 := d53.next 1 rfl
  have r55 := r54.dup2 d54.head (by evm_ov)
  have d55 := d54.next 1 rfl
  have r56 := RD.genMstore r55 d55.head (by evm_ov)
  have d56 := d55.next 1 rfl
  have r57 := r56.swap2 d56.head (by evm_ov)
  have d57 := d56.next 1 rfl
  have r58 := r57.swap1 d57.head (by evm_ov)
  have d58 := d57.next 1 rfl
  have r59 := r58.push1 (UInt256.ofNat 32) d58.head (by evm_ov)
  have d59 := d58.next 2 rfl
  have r60 := r59.swap1 d59.head (by evm_ov)
  have d60 := d59.next 1 rfl
  have r61 := r60.dup4 d60.head (by evm_ov)
  have d61 := d60.next 1 rfl
  have r62 := r61.swap1 d61.head (by evm_ov)
  have d62 := d61.next 1 rfl
  have r63 := r62.push1 (UInt256.ofNat 4) d62.head (by evm_ov)
  have d63 := d62.next 2 rfl
  have r64 := r63.swap1 d63.head (by evm_ov)
  exact RD.normalizeCounters r64 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem cometWithExtendedAssetListCreation_block_1200_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : UInt256} {R : List UInt256}
    (hstack : R.length + 12 ≤ 1024)
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1200) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1279) (cometWithExtendedAssetListCreation_block_1200_stack (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (x11 := x11) (R := R)) (cometWithExtendedAssetListCreation_block_1200_memory (mem := mem) (x0 := x0) (x1 := x1) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (x11 := x11)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (cometWithExtendedAssetListCreation_block_1200 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `cometWithExtendedAssetListCreation_block_1279`. -/
def cometWithExtendedAssetListCreation_block_1279_stack {g : Sat256} {C : ℕ} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  (((g.subNat (C + ((24)) + 2)).toUInt256) :: (UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) x0) :: x2 :: x1 :: x2 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1279. -/
theorem cometWithExtendedAssetListCreation_block_1279 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1279) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1291) (cometWithExtendedAssetListCreation_block_1279_stack (g := g) (C := C) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw rdata σ (k + 9) (C + ((26))) := by
  let r0 := h
  have d0 := (Benchmarks.CompoundIII.Comet.CreationBytecode.decodes_code tail (t := 888) rfl).drop 288 1279 rfl
  have r1 := r0.dup3 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 1) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.push1 (UInt256.ofNat 1) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.push1 (UInt256.ofNat 160) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.shl d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.sub d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.and d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := RD.genGas (RD.normalizeCounters (k' := k + 8) (C' := C + ((24))) r8 (by omega) (by omega)) d8.head (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem cometWithExtendedAssetListCreation_block_1279_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1279) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1291) (cometWithExtendedAssetListCreation_block_1279_stack (g := g) (C := C) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (cometWithExtendedAssetListCreation_block_1279 hstack h)
  exact ⟨_, k', C', h'⟩

/- Unsupported instruction boundary at pc 1291: staticcall (0xfa). No RD transition is asserted. Summaries resume at pc 1292 from a fresh symbolic RD state. -/

/-- Final stack for bytecode block summary `cometWithExtendedAssetListCreation_block_1292_taken`. -/
def cometWithExtendedAssetListCreation_block_1292_taken_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  (x2 :: x1 :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1292. -/
theorem cometWithExtendedAssetListCreation_block_1292_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.isZero x0) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1292) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 2063) (cometWithExtendedAssetListCreation_block_1292_taken_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (Benchmarks.CompoundIII.Comet.CreationBytecode.decodes_code tail (t := 888) rfl).drop 298 1292 rfl
  have r1 := r0.swap2 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup3 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.iszero d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 2063) (width := 3) (op := .PUSH3) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 3) rfl
  have r5 := r4.jumpiT d4.head hcond (Benchmarks.CompoundIII.Comet.CreationBytecode.jumpdest_code tail (t := 2063) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem cometWithExtendedAssetListCreation_block_1292_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.isZero x0) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1292) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 2063) (cometWithExtendedAssetListCreation_block_1292_taken_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (cometWithExtendedAssetListCreation_block_1292_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `cometWithExtendedAssetListCreation_block_1292_fallthrough`. -/
def cometWithExtendedAssetListCreation_block_1292_fallthrough_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  (x2 :: x1 :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1292. -/
theorem cometWithExtendedAssetListCreation_block_1292_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.isZero x0) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1292) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1300) (cometWithExtendedAssetListCreation_block_1292_fallthrough_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (Benchmarks.CompoundIII.Comet.CreationBytecode.decodes_code tail (t := 888) rfl).drop 298 1292 rfl
  have r1 := r0.swap2 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup3 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.iszero d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 2063) (width := 3) (op := .PUSH3) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 3) rfl
  have r5 := r4.jumpiNT d4.head hcond (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem cometWithExtendedAssetListCreation_block_1292_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.isZero x0) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1292) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1300) (cometWithExtendedAssetListCreation_block_1292_fallthrough_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (cometWithExtendedAssetListCreation_block_1292_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `cometWithExtendedAssetListCreation_block_1300_taken`. -/
def cometWithExtendedAssetListCreation_block_1300_taken_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: x1 :: (UInt256.ofNat 0) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1300. -/
theorem cometWithExtendedAssetListCreation_block_1300_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : x2 ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1300) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 2211) (cometWithExtendedAssetListCreation_block_1300_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 4) (C + ((19))) := by
  let r0 := h
  have d0 := (Benchmarks.CompoundIII.Comet.CreationBytecode.decodes_code tail (t := 888) rfl).drop 303 1300 rfl
  have r1 := r0.push1 (UInt256.ofNat 0) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.swap3 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pushConst (UInt256.ofNat 2211) (width := 3) (op := .PUSH3) (by decide) d2.head (by evm_ov)
  have d3 := d2.next (Nat.succ 3) rfl
  have r4 := r3.jumpiT d3.head hcond (Benchmarks.CompoundIII.Comet.CreationBytecode.jumpdest_code tail (t := 2211) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r4 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem cometWithExtendedAssetListCreation_block_1300_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : x2 ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1300) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 2211) (cometWithExtendedAssetListCreation_block_1300_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (cometWithExtendedAssetListCreation_block_1300_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `cometWithExtendedAssetListCreation_block_1300_fallthrough`. -/
def cometWithExtendedAssetListCreation_block_1300_fallthrough_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: x1 :: (UInt256.ofNat 0) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1300. -/
theorem cometWithExtendedAssetListCreation_block_1300_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : x2 = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1300) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1308) (cometWithExtendedAssetListCreation_block_1300_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 4) (C + ((19))) := by
  let r0 := h
  have d0 := (Benchmarks.CompoundIII.Comet.CreationBytecode.decodes_code tail (t := 888) rfl).drop 303 1300 rfl
  have r1 := r0.push1 (UInt256.ofNat 0) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.swap3 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pushConst (UInt256.ofNat 2211) (width := 3) (op := .PUSH3) (by decide) d2.head (by evm_ov)
  have d3 := d2.next (Nat.succ 3) rfl
  have r4 := r3.jumpiNT d3.head hcond (by evm_ov)
  exact RD.normalizeCounters r4 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem cometWithExtendedAssetListCreation_block_1300_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : x2 = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1300) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1308) (cometWithExtendedAssetListCreation_block_1300_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (cometWithExtendedAssetListCreation_block_1300_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `cometWithExtendedAssetListCreation_block_1308`. -/
def cometWithExtendedAssetListCreation_block_1308_stack {mem : ByteArray} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 0) :: (memLoad (memLoad ((UInt256.ofNat 640) + x1) mem) ((UInt256.ofNat 32).toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 3121986001) (UInt256.ofNat 224)).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)).toNat 32)) :: ((memLoad ((UInt256.ofNat 640) + x1) mem) + (UInt256.ofNat 32)) :: ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 68)) :: (memLoad (UInt256.ofNat 64) mem) :: x2 :: (memLoad (UInt256.ofNat 64) mem) :: R)

/-- Final memory for bytecode block summary `cometWithExtendedAssetListCreation_block_1308`. -/
def cometWithExtendedAssetListCreation_block_1308_memory {mem : ByteArray} {x1 : UInt256} : ByteArray :=
  ((memLoad (memLoad ((UInt256.ofNat 640) + x1) mem) ((UInt256.ofNat 32).toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 3121986001) (UInt256.ofNat 224)).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 3121986001) (UInt256.ofNat 224)).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 36)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 1308. -/
theorem cometWithExtendedAssetListCreation_block_1308 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1308) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1358) (cometWithExtendedAssetListCreation_block_1308_stack (mem := mem) (x1 := x1) (x2 := x2) (R := R)) (cometWithExtendedAssetListCreation_block_1308_memory (mem := mem) (x1 := x1)) (M (M (M (M (M (M aw ((UInt256.ofNat 640) + x1) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)) (⟨32⟩ : UInt256)) (memLoad ((UInt256.ofNat 640) + x1) mem) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 36)) (⟨32⟩ : UInt256)) rdata σ (k + 36) (C + ((105) + (memExpansionCost aw ((UInt256.ofNat 640) + x1) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw ((UInt256.ofNat 640) + x1) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw ((UInt256.ofNat 640) + x1) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw ((UInt256.ofNat 640) + x1) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M aw ((UInt256.ofNat 640) + x1) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)) (⟨32⟩ : UInt256)) (memLoad ((UInt256.ofNat 640) + x1) mem) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw ((UInt256.ofNat 640) + x1) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)) (⟨32⟩ : UInt256)) (memLoad ((UInt256.ofNat 640) + x1) mem) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 36)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.CompoundIII.Comet.CreationBytecode.decodes_code tail (t := 1308) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 640) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := RD.genMload r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 64) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := RD.genMload r7 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup1 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap3 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push4 (UInt256.ofNat 3121986001) d10.head (by evm_ov)
  have d11 := d10.next 5 rfl
  have r12 := r11.push1 (UInt256.ofNat 224) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.shl d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup3 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := RD.genMstore r14 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push1 (UInt256.ofNat 36) d15.head (by evm_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.dup3 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.add d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.push1 (UInt256.ofNat 32) d18.head (by evm_ov)
  have d19 := d18.next 2 rfl
  have r20 := r19.push1 (UInt256.ofNat 4) d19.head (by evm_ov)
  have d20 := d19.next 2 rfl
  have r21 := r20.dup5 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.add d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := RD.genMstore r22 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.dup2 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := RD.genMload r24 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.dup1 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.swap2 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := RD.genMstore r27 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.push1 (UInt256.ofNat 32) d28.head (by evm_ov)
  have d29 := d28.next 2 rfl
  have r30 := r29.push1 (UInt256.ofNat 68) d29.head (by evm_ov)
  have d30 := d29.next 2 rfl
  have r31 := r30.dup5 d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.add d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.swap3 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.add d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.swap1 d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.push1 (UInt256.ofNat 0) d35.head (by evm_ov)
  exact RD.normalizeCounters r36 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem cometWithExtendedAssetListCreation_block_1308_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1308) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1358) (cometWithExtendedAssetListCreation_block_1308_stack (mem := mem) (x1 := x1) (x2 := x2) (R := R)) (cometWithExtendedAssetListCreation_block_1308_memory (mem := mem) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (cometWithExtendedAssetListCreation_block_1308 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 1358. -/
theorem cometWithExtendedAssetListCreation_block_1358_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.lt x0 x1) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1358) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 2075) (x0 :: x1 :: R) mem aw rdata σ (k + 6) (C + ((23))) := by
  let r0 := h
  have d0 := Benchmarks.CompoundIII.Comet.CreationBytecode.decodes_code tail (t := 1358) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.lt d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.pushConst (UInt256.ofNat 2075) (width := 3) (op := .PUSH3) (by decide) d4.head (by evm_ov)
  have d5 := d4.next (Nat.succ 3) rfl
  have r6 := r5.jumpiT d5.head hcond (Benchmarks.CompoundIII.Comet.CreationBytecode.jumpdest_code tail (t := 2075) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem cometWithExtendedAssetListCreation_block_1358_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.lt x0 x1) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1358) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 2075) (x0 :: x1 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (cometWithExtendedAssetListCreation_block_1358_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 1358. -/
theorem cometWithExtendedAssetListCreation_block_1358_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.lt x0 x1) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1358) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1367) (x0 :: x1 :: R) mem aw rdata σ (k + 6) (C + ((23))) := by
  let r0 := h
  have d0 := Benchmarks.CompoundIII.Comet.CreationBytecode.decodes_code tail (t := 1358) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.lt d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.pushConst (UInt256.ofNat 2075) (width := 3) (op := .PUSH3) (by decide) d4.head (by evm_ov)
  have d5 := d4.next (Nat.succ 3) rfl
  have r6 := r5.jumpiNT d5.head hcond (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem cometWithExtendedAssetListCreation_block_1358_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.lt x0 x1) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1358) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1367) (x0 :: x1 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (cometWithExtendedAssetListCreation_block_1358_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `cometWithExtendedAssetListCreation_block_1367`. -/
def cometWithExtendedAssetListCreation_block_1367_stack {g : Sat256} {C : ℕ} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {R : List UInt256} : List UInt256 :=
  (((g.subNat (C + ((57)) + 2)).toUInt256) :: (UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) x5) :: (UInt256.ofNat 0) :: x4 :: (UInt256.sub x3 x4) :: x4 :: (UInt256.ofNat 32) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1367. -/
theorem cometWithExtendedAssetListCreation_block_1367 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1367) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1393) (cometWithExtendedAssetListCreation_block_1367_stack (g := g) (C := C) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) mem aw rdata σ (k + 21) (C + ((59))) := by
  let r0 := h
  have d0 := (Benchmarks.CompoundIII.Comet.CreationBytecode.decodes_code tail (t := 1358) rfl).drop 6 1367 rfl
  have r1 := r0.pop d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 32) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.swap5 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup5 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.sub d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap3 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup5 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap3 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.pop d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 0) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.swap2 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.pop d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push1 (UInt256.ofNat 1) d14.head (by evm_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.push1 (UInt256.ofNat 1) d15.head (by evm_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.push1 (UInt256.ofNat 160) d16.head (by evm_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.shl d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.sub d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.and d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := RD.genGas (RD.normalizeCounters (k' := k + 20) (C' := C + ((57))) r20 (by omega) (by omega)) d20.head (by evm_ov)
  exact RD.normalizeCounters r21 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem cometWithExtendedAssetListCreation_block_1367_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1367) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1393) (cometWithExtendedAssetListCreation_block_1367_stack (g := g) (C := C) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (cometWithExtendedAssetListCreation_block_1367 hstack h)
  exact ⟨_, k', C', h'⟩

/- Unsupported instruction boundary at pc 1393: call (0xf1). No RD transition is asserted. Summaries resume at pc 1394 from a fresh symbolic RD state. -/

/-- Final stack for bytecode block summary `cometWithExtendedAssetListCreation_block_1394_taken`. -/
def cometWithExtendedAssetListCreation_block_1394_taken_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  (x1 :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1394. -/
theorem cometWithExtendedAssetListCreation_block_1394_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero x0) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1394) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 2063) (cometWithExtendedAssetListCreation_block_1394_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (Benchmarks.CompoundIII.Comet.CreationBytecode.decodes_code tail (t := 1358) rfl).drop 28 1394 rfl
  have r1 := r0.swap1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.iszero d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 2063) (width := 3) (op := .PUSH3) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 3) rfl
  have r5 := r4.jumpiT d4.head hcond (Benchmarks.CompoundIII.Comet.CreationBytecode.jumpdest_code tail (t := 2063) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem cometWithExtendedAssetListCreation_block_1394_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero x0) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1394) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 2063) (cometWithExtendedAssetListCreation_block_1394_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (cometWithExtendedAssetListCreation_block_1394_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `cometWithExtendedAssetListCreation_block_1394_fallthrough`. -/
def cometWithExtendedAssetListCreation_block_1394_fallthrough_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  (x1 :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1394. -/
theorem cometWithExtendedAssetListCreation_block_1394_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero x0) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1394) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1402) (cometWithExtendedAssetListCreation_block_1394_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (Benchmarks.CompoundIII.Comet.CreationBytecode.decodes_code tail (t := 1358) rfl).drop 28 1394 rfl
  have r1 := r0.swap1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.iszero d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pushConst (UInt256.ofNat 2063) (width := 3) (op := .PUSH3) (by decide) d3.head (by evm_ov)
  have d4 := d3.next (Nat.succ 3) rfl
  have r5 := r4.jumpiNT d4.head hcond (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem cometWithExtendedAssetListCreation_block_1394_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero x0) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1394) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1402) (cometWithExtendedAssetListCreation_block_1394_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (cometWithExtendedAssetListCreation_block_1394_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `cometWithExtendedAssetListCreation_block_1402_taken`. -/
def cometWithExtendedAssetListCreation_block_1402_taken_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: (UInt256.ofNat 0) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1402. -/
theorem cometWithExtendedAssetListCreation_block_1402_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : x1 ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1402) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1994) (cometWithExtendedAssetListCreation_block_1402_taken_stack (x0 := x0) (R := R)) mem aw rdata σ (k + 4) (C + ((19))) := by
  let r0 := h
  have d0 := (Benchmarks.CompoundIII.Comet.CreationBytecode.decodes_code tail (t := 1358) rfl).drop 33 1402 rfl
  have r1 := r0.push1 (UInt256.ofNat 0) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.swap2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pushConst (UInt256.ofNat 1994) (width := 3) (op := .PUSH3) (by decide) d2.head (by evm_ov)
  have d3 := d2.next (Nat.succ 3) rfl
  have r4 := r3.jumpiT d3.head hcond (Benchmarks.CompoundIII.Comet.CreationBytecode.jumpdest_code tail (t := 1994) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r4 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem cometWithExtendedAssetListCreation_block_1402_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : x1 ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1402) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.CompoundIII.Comet.cometWithExtendedAssetListCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1994) (cometWithExtendedAssetListCreation_block_1402_taken_stack (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (cometWithExtendedAssetListCreation_block_1402_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

end cometWithExtendedAssetListCreationBlocks
