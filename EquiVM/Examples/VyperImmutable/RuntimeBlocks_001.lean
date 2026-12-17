import Reasoning.Reach
import Reasoning.Initcode
import EquiVM.Examples.VyperImmutable.Immutables
import EquiVM.Examples.VyperImmutable.ImmutableCode
import EquiVM.Examples.VyperImmutable.Bytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace immutableBlocks

set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `immutable_block_0`. -/
def immutable_block_0_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) (UInt256.ofNat 224)) :: R)

/-- Final memory for bytecode block summary `immutable_block_0`. -/
def immutable_block_0_memory {suffix : ByteArray} {ee : ExecutionEnv} {mem : ByteArray} : ByteArray :=
  ((EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix).write ((UInt256.ofNat 135) + (UInt256.shiftLeft (UInt256.land (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) (UInt256.ofNat 224)) (UInt256.ofNat 3)) (UInt256.ofNat 1))).toNat mem (UInt256.ofNat 30).toNat (UInt256.ofNat 2).toNat)

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem immutable_block_0 {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) 0).contains (memLoad (⟨0⟩ : UInt256) ((EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix).write ((UInt256.ofNat 135) + (UInt256.shiftLeft (UInt256.land (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) (UInt256.ofNat 224)) (UInt256.ofNat 3)) (UInt256.ofNat 1))).toNat mem (UInt256.ofNat 30).toNat (UInt256.ofNat 2).toNat)) = true)
    (h : RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (memLoad (⟨0⟩ : UInt256) ((EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix).write ((UInt256.ofNat 135) + (UInt256.shiftLeft (UInt256.land (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) (UInt256.ofNat 224)) (UInt256.ofNat 3)) (UInt256.ofNat 1))).toNat mem (UInt256.ofNat 30).toNat (UInt256.ofNat 2).toNat)) (immutable_block_0_stack (ee := ee) (R := R)) (immutable_block_0_memory (suffix := suffix) (ee := ee) (mem := mem)) (M (M aw (UInt256.ofNat 30) (UInt256.ofNat 2)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) rdata σ (k + 17) (C + ((51) + (memExpansionCost aw (UInt256.ofNat 30) (UInt256.ofNat 2)) + (3 + 3 * (((UInt256.ofNat 2).toNat + 31) / 32)) + (memExpansionCost (M aw (UInt256.ofNat 30) (UInt256.ofNat 2)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := EquiVM.Examples.VyperImmutable.Bytecode.decodes_code suffix (t := 0) rfl
  have r1 := r0.push0 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.calldataload d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 224) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.shr d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 2) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push1 (UInt256.ofNat 3) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.dup3 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.and d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 1) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.shl d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push2 (UInt256.ofNat 135) d10.head (by evm_ov)
  have d11 := d10.next 3 rfl
  have r12 := r11.add d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 30) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := RD.genCodecopy r13 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push0 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := RD.genMload r15 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.jump d16.head hvalid (by evm_ov)
  exact RD.normalizeCounters r17 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem immutable_block_0_packed {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) 0).contains (memLoad (⟨0⟩ : UInt256) ((EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix).write ((UInt256.ofNat 135) + (UInt256.shiftLeft (UInt256.land (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) (UInt256.ofNat 224)) (UInt256.ofNat 3)) (UInt256.ofNat 1))).toNat mem (UInt256.ofNat 30).toNat (UInt256.ofNat 2).toNat)) = true)
    (h : RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (memLoad (⟨0⟩ : UInt256) ((EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix).write ((UInt256.ofNat 135) + (UInt256.shiftLeft (UInt256.land (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) (UInt256.ofNat 224)) (UInt256.ofNat 3)) (UInt256.ofNat 1))).toNat mem (UInt256.ofNat 30).toNat (UInt256.ofNat 2).toNat)) (immutable_block_0_stack (ee := ee) (R := R)) (immutable_block_0_memory (suffix := suffix) (ee := ee) (mem := mem)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (immutable_block_0 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 24. -/
theorem immutable_block_24_taken {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 1474176676)) ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 24) (x0 :: R) mem aw rdata σ k C)
    : RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 127) (x0 :: R) mem aw rdata σ (k + 6) (C + ((23))) := by
  let r0 := h
  have d0 := EquiVM.Examples.VyperImmutable.Bytecode.decodes_code suffix (t := 24) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 1474176676) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.xor d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 127) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (EquiVM.Examples.VyperImmutable.Bytecode.jumpdest_code suffix (t := 127) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem immutable_block_24_taken_packed {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 1474176676)) ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 24) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 127) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (immutable_block_24_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 24. -/
theorem immutable_block_24_fallthrough {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 1474176676)) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 24) (x0 :: R) mem aw rdata σ k C)
    : RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 36) (x0 :: R) mem aw rdata σ (k + 6) (C + ((23))) := by
  let r0 := h
  have d0 := EquiVM.Examples.VyperImmutable.Bytecode.decodes_code suffix (t := 24) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 1474176676) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.xor d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 127) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem immutable_block_24_fallthrough_packed {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 1474176676)) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 24) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 36) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (immutable_block_24_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 36. -/
theorem immutable_block_36_taken {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 36) R mem aw rdata σ k C)
    : RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 131) R mem aw rdata σ (k + 3) (C + ((15))) := by
  let r0 := h
  have d0 := (EquiVM.Examples.VyperImmutable.Bytecode.decodes_code suffix (t := 24) rfl).drop 6 36 rfl
  have r1 := r0.callvalue d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 131) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiT d2.head hcond (EquiVM.Examples.VyperImmutable.Bytecode.jumpdest_code suffix (t := 131) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem immutable_block_36_taken_packed {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 36) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 131) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (immutable_block_36_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 36. -/
theorem immutable_block_36_fallthrough {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 36) R mem aw rdata σ k C)
    : RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 41) R mem aw rdata σ (k + 3) (C + ((15))) := by
  let r0 := h
  have d0 := (EquiVM.Examples.VyperImmutable.Bytecode.decodes_code suffix (t := 24) rfl).drop 6 36 rfl
  have r1 := r0.callvalue d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 131) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiNT d2.head hcond (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem immutable_block_36_fallthrough_packed {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 36) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 41) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (immutable_block_36_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Return the complete Vyper immutable suffix. -/
theorem immutable_block_41 {immWords : String → UInt256}
    {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray}
    {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ EquiVM.Examples.VyperImmutable.immutableLayout.suffixWords immWords) ee g s0 (UInt256.ofNat 41) R mem aw rdata σ k C) :
    RDret fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ EquiVM.Examples.VyperImmutable.immutableLayout.suffixWords immWords) g s0 σ (EquiVM.Examples.VyperImmutable.immutableLayout.suffixWords immWords) := by
  have hcode : EquiVM.Examples.VyperImmutable.immutableBytecode.size = 143 := by decide +kernel
  have hsize : (EquiVM.Examples.VyperImmutable.immutableLayout.suffixWords immWords).size = EquiVM.Examples.VyperImmutable.immutableLayout.size :=
    Reasoning.VyperImmutables.Layout.suffixWords_size EquiVM.Examples.VyperImmutable.immutableLayout immWords
  have hread : (((EquiVM.Examples.VyperImmutable.immutableBytecode ++ EquiVM.Examples.VyperImmutable.immutableLayout.suffixWords immWords).write (UInt256.ofNat 143).toNat mem (UInt256.ofNat 64).toNat (UInt256.ofNat 96).toNat).readWithPadding (UInt256.ofNat 64).toNat (UInt256.ofNat 96).toNat) = (EquiVM.Examples.VyperImmutable.immutableLayout.suffixWords immWords) := by
    simpa [EquiVM.Examples.VyperImmutable.immutableLayout, hcode] using!
      Reasoning.VyperImmutables.Layout.codecopy_read_suffix (layout := EquiVM.Examples.VyperImmutable.immutableLayout) (template := EquiVM.Examples.VyperImmutable.immutableBytecode)
      (mem := mem) (suffix := EquiVM.Examples.VyperImmutable.immutableLayout.suffixWords immWords) hsize (by decide) (UInt256.ofNat 64).toNat
  let r0 := h
  have d0 := (EquiVM.Examples.VyperImmutable.Bytecode.decodes_code (EquiVM.Examples.VyperImmutable.immutableLayout.suffixWords immWords) (t := 24) rfl).drop 9 41 rfl
  have r1 := r0.push1 (UInt256.ofNat 96) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.push2 (UInt256.ofNat 143) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push1 (UInt256.ofNat 64) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := RD.genCodecopy r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 96) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push1 (UInt256.ofNat 64) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := RD.genRet r6 d6.head (by evm_ov)
  have hraw := r7
  rw [hread] at hraw
  exact hraw

/-- Automatically generated RD summary for bytecode block at pc 54. -/
theorem immutable_block_54_taken {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 2376452955)) ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 54) (x0 :: R) mem aw rdata σ k C)
    : RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 127) (x0 :: R) mem aw rdata σ (k + 6) (C + ((23))) := by
  let r0 := h
  have d0 := EquiVM.Examples.VyperImmutable.Bytecode.decodes_code suffix (t := 54) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 2376452955) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.xor d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 127) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (EquiVM.Examples.VyperImmutable.Bytecode.jumpdest_code suffix (t := 127) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem immutable_block_54_taken_packed {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 2376452955)) ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 54) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 127) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (immutable_block_54_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 54. -/
theorem immutable_block_54_fallthrough {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 2376452955)) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 54) (x0 :: R) mem aw rdata σ k C)
    : RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 66) (x0 :: R) mem aw rdata σ (k + 6) (C + ((23))) := by
  let r0 := h
  have d0 := EquiVM.Examples.VyperImmutable.Bytecode.decodes_code suffix (t := 54) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 2376452955) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.xor d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 127) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem immutable_block_54_fallthrough_packed {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 2376452955)) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 54) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 66) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (immutable_block_54_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 66. -/
theorem immutable_block_66_taken {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 66) R mem aw rdata σ k C)
    : RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 131) R mem aw rdata σ (k + 3) (C + ((15))) := by
  let r0 := h
  have d0 := (EquiVM.Examples.VyperImmutable.Bytecode.decodes_code suffix (t := 54) rfl).drop 6 66 rfl
  have r1 := r0.callvalue d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 131) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiT d2.head hcond (EquiVM.Examples.VyperImmutable.Bytecode.jumpdest_code suffix (t := 131) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem immutable_block_66_taken_packed {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 66) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 131) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (immutable_block_66_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 66. -/
theorem immutable_block_66_fallthrough {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 66) R mem aw rdata σ k C)
    : RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 71) R mem aw rdata σ (k + 3) (C + ((15))) := by
  let r0 := h
  have d0 := (EquiVM.Examples.VyperImmutable.Bytecode.decodes_code suffix (t := 54) rfl).drop 6 66 rfl
  have r1 := r0.callvalue d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 131) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiNT d2.head hcond (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem immutable_block_66_fallthrough_packed {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 66) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 71) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (immutable_block_66_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Return the Vyper scalar immutable `OWNER`. -/
theorem immutable_block_71 {immWords : String → UInt256}
    {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray}
    {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ EquiVM.Examples.VyperImmutable.immutableLayout.suffixWords immWords) ee g s0 (UInt256.ofNat 71) R mem aw rdata σ k C) :
    RDret fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ EquiVM.Examples.VyperImmutable.immutableLayout.suffixWords immWords) g s0 σ (immWords "OWNER").toByteArray := by
  have hcode : EquiVM.Examples.VyperImmutable.immutableBytecode.size = 143 := by decide +kernel
  have hcopy : ((EquiVM.Examples.VyperImmutable.immutableBytecode ++ EquiVM.Examples.VyperImmutable.immutableLayout.suffixWords immWords).write (UInt256.ofNat 143).toNat mem (UInt256.ofNat 64).toNat (UInt256.ofNat 32).toNat) = ((immWords "OWNER").toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32) := by
    simpa [hcode] using! EquiVM.Examples.VyperImmutable.immutableCopyWord_OWNER immWords mem (UInt256.ofNat 64).toNat
  have hread : (((immWords "OWNER").toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32).readWithPadding (UInt256.ofNat 64).toNat (UInt256.ofNat 32).toNat) =
      (immWords "OWNER").toByteArray := by
    simpa using! Reasoning.VyperImmutables.copy_word_read (immWords "OWNER") mem (UInt256.ofNat 64).toNat
  let r0 := h
  have d0 := (EquiVM.Examples.VyperImmutable.Bytecode.decodes_code (EquiVM.Examples.VyperImmutable.immutableLayout.suffixWords immWords) (t := 54) rfl).drop 9 71 rfl
  have r1 := r0.push1 (UInt256.ofNat 32) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.push2 (UInt256.ofNat 143) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push1 (UInt256.ofNat 64) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := RD.genCodecopy r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 32) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push1 (UInt256.ofNat 64) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := RD.genRet r6 d6.head (by evm_ov)
  have hraw := r7
  rw [hcopy] at hraw
  rw [hread] at hraw
  exact hraw

/-- Automatically generated RD summary for bytecode block at pc 84. -/
theorem immutable_block_84_taken {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 1597203657)) ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 84) (x0 :: R) mem aw rdata σ k C)
    : RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 127) (x0 :: R) mem aw rdata σ (k + 6) (C + ((23))) := by
  let r0 := h
  have d0 := EquiVM.Examples.VyperImmutable.Bytecode.decodes_code suffix (t := 84) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 1597203657) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.xor d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 127) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (EquiVM.Examples.VyperImmutable.Bytecode.jumpdest_code suffix (t := 127) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem immutable_block_84_taken_packed {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 1597203657)) ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 84) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 127) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (immutable_block_84_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 84. -/
theorem immutable_block_84_fallthrough {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 1597203657)) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 84) (x0 :: R) mem aw rdata σ k C)
    : RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 96) (x0 :: R) mem aw rdata σ (k + 6) (C + ((23))) := by
  let r0 := h
  have d0 := EquiVM.Examples.VyperImmutable.Bytecode.decodes_code suffix (t := 84) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 1597203657) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.xor d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 127) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem immutable_block_84_fallthrough_packed {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 1597203657)) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 84) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 96) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (immutable_block_84_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 96. -/
theorem immutable_block_96_taken {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.lor ee.weiValue (UInt256.lt (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 36))) ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 96) R mem aw rdata σ k C)
    : RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 131) R mem aw rdata σ (k + 7) (C + ((26))) := by
  let r0 := h
  have d0 := (EquiVM.Examples.VyperImmutable.Bytecode.decodes_code suffix (t := 84) rfl).drop 6 96 rfl
  have r1 := r0.push1 (UInt256.ofNat 36) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.calldatasize d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.lt d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.callvalue d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.or d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 131) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (EquiVM.Examples.VyperImmutable.Bytecode.jumpdest_code suffix (t := 131) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem immutable_block_96_taken_packed {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.lor ee.weiValue (UInt256.lt (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 36))) ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 96) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 131) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (immutable_block_96_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 96. -/
theorem immutable_block_96_fallthrough {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.lor ee.weiValue (UInt256.lt (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 36))) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 96) R mem aw rdata σ k C)
    : RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 106) R mem aw rdata σ (k + 7) (C + ((26))) := by
  let r0 := h
  have d0 := (EquiVM.Examples.VyperImmutable.Bytecode.decodes_code suffix (t := 84) rfl).drop 6 96 rfl
  have r1 := r0.push1 (UInt256.ofNat 36) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.calldatasize d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.lt d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.callvalue d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.or d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 131) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem immutable_block_96_fallthrough_packed {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.lor ee.weiValue (UInt256.lt (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 36))) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 96) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 106) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (immutable_block_96_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Vyper scalar immutable summary for block at pc 106. -/
theorem immutable_block_106 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ EquiVM.Examples.VyperImmutable.immutableLayout.suffixWords immWords) ee g s0 (UInt256.ofNat 106) R mem aw rdata σ k C)
    : RDret fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ EquiVM.Examples.VyperImmutable.immutableLayout.suffixWords immWords) g s0 σ ((UInt256.eq (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)) (immWords "LIMIT"))).toByteArray := by
  have hcode : EquiVM.Examples.VyperImmutable.immutableBytecode.size = 143 := by decide +kernel
  have hcopy0 : ((EquiVM.Examples.VyperImmutable.immutableBytecode ++ EquiVM.Examples.VyperImmutable.immutableLayout.suffixWords immWords).write (UInt256.ofNat 175).toNat mem (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat) = ((immWords "LIMIT").toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) := by
    simpa [hcode] using! EquiVM.Examples.VyperImmutable.immutableCopyWord_LIMIT immWords (mem) (⟨0⟩ : UInt256).toNat
  have hload0 : (memLoad (⟨0⟩ : UInt256) ((EquiVM.Examples.VyperImmutable.immutableBytecode ++ EquiVM.Examples.VyperImmutable.immutableLayout.suffixWords immWords).write (UInt256.ofNat 175).toNat mem (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat)) = immWords "LIMIT" := by
    simpa [hcode] using! EquiVM.Examples.VyperImmutable.immutableLoad_LIMIT immWords (mem) (⟨0⟩ : UInt256)
  try simp only [hcopy0] at hload0
  let r0 := h
  have d0 := (EquiVM.Examples.VyperImmutable.Bytecode.decodes_code (EquiVM.Examples.VyperImmutable.immutableLayout.suffixWords immWords) (t := 84) rfl).drop 13 106 rfl
  have r1 := r0.push1 (UInt256.ofNat 32) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.push2 (UInt256.ofNat 175) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push0 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := RD.genCodecopy r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push0 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genMload r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 4) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.calldataload d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.eq d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (UInt256.ofNat 64) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := RD.genMstore r10 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 32) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.push1 (UInt256.ofNat 64) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := RD.genRet r13 d13.head (by evm_ov)
  have hraw := r14
  try simp only [hcopy0] at hraw
  try simp only [hload0] at hraw
  have hread : (((UInt256.eq (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)) (immWords "LIMIT")).toByteArray.write 0 ((immWords "LIMIT").toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 64).toNat 32).readWithPadding (UInt256.ofNat 64).toNat (UInt256.ofNat 32).toNat) = ((UInt256.eq (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)) (immWords "LIMIT"))).toByteArray := by
    simpa using! Reasoning.VyperImmutables.copy_word_read ((UInt256.eq (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)) (immWords "LIMIT"))) (((immWords "LIMIT").toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32)) (UInt256.ofNat 64).toNat
  rw [hread] at hraw
  exact hraw

/-- Automatically generated RD summary for bytecode block at pc 127. -/
theorem immutable_block_127 {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 127) R mem aw rdata σ k C)
    : RDrev fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) g s0 := by
  let r0 := h
  have d0 := EquiVM.Examples.VyperImmutable.Bytecode.decodes_code suffix (t := 127) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  exact RD.genRev r3 d3.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 131. -/
theorem immutable_block_131 {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 131) R mem aw rdata σ k C)
    : RDrev fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) g s0 := by
  let r0 := h
  have d0 := (EquiVM.Examples.VyperImmutable.Bytecode.decodes_last suffix).drop 0 131 rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  exact RD.genRev r3 d3.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 135. -/
theorem immutable_block_135 {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 0 ≤ 1024)
    (h : RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 135) R mem aw rdata σ k C)
    : RDret fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) g s0 σ ByteArray.empty := by
  let r0 := h
  have d0 := (EquiVM.Examples.VyperImmutable.Bytecode.decodes_last suffix).drop 4 135 rfl
  exact r0.stop d0.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 136. -/
theorem immutable_block_136 {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 136) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RDret fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) g s0 σ ByteArray.empty := by
  let r0 := h
  have d0 := (EquiVM.Examples.VyperImmutable.Bytecode.decodes_last suffix).drop 5 136 rfl
  have r1 := r0.xor d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  exact r1.stop d1.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 138. -/
theorem immutable_block_138 {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) ee g s0 (UInt256.ofNat 138) (x0 :: R) mem aw rdata σ k C)
    : RDret fork (EquiVM.Examples.VyperImmutable.immutableBytecode ++ suffix) g s0 σ ByteArray.empty := by
  let r0 := h
  have d0 := (EquiVM.Examples.VyperImmutable.Bytecode.decodes_last suffix).drop 7 138 rfl
  obtain ⟨_, _, r1⟩ := RD.sload r0 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  exact r1.stop d1.head (by evm_ov)

/- Unsupported instruction boundary at pc 140: push32 (0x7f). No RD transition is asserted. -/

end immutableBlocks
