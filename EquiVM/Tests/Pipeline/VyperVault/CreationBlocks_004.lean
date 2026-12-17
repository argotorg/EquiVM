import Reasoning.Reach
import Reasoning.Initcode
import EquiVM.Tests.Pipeline.VyperVault.CreationBytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace vyperVaultCreationBlocks

set_option maxRecDepth 10000

private abbrev j := Reasoning.Theory.D_J_contains_append_left EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode

/-- Automatically generated RD summary for bytecode block at pc 1020. -/
theorem vyperVaultCreation_block_1020_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.lor ee.weiValue (UInt256.lt (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 36))) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode 0).contains (UInt256.ofNat 1403) = true)
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1020) R mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1403) R mem aw rdata σ (k + 7) (C + ((26))) := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.VyperVault.CreationBytecode.decodes_code tail (t := 1008) rfl).drop 6 1020 rfl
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
  have r6 := r5.push2 (UInt256.ofNat 1403) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (j tail (UInt256.ofNat 1403) hvalid) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperVaultCreation_block_1020_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.lor ee.weiValue (UInt256.lt (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 36))) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode 0).contains (UInt256.ofNat 1403) = true)
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1020) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1403) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperVaultCreation_block_1020_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 1020. -/
theorem vyperVaultCreation_block_1020_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.lor ee.weiValue (UInt256.lt (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 36))) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1020) R mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1030) R mem aw rdata σ (k + 7) (C + ((26))) := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.VyperVault.CreationBytecode.decodes_code tail (t := 1008) rfl).drop 6 1020 rfl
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
  have r6 := r5.push2 (UInt256.ofNat 1403) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperVaultCreation_block_1020_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.lor ee.weiValue (UInt256.lt (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 36))) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1020) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1030) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperVaultCreation_block_1020_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vyperVaultCreation_block_1030_taken`. -/
def vyperVaultCreation_block_1030_taken_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1030. -/
theorem vyperVaultCreation_block_1030_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)) (UInt256.ofNat 1)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode 0).contains (UInt256.ofNat 1403) = true)
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1030) R mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1403) (vyperVaultCreation_block_1030_taken_stack (ee := ee) (R := R)) mem aw rdata σ (k + 7) (C + ((28))) := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.VyperVault.CreationBytecode.decodes_code tail (t := 1008) rfl).drop 13 1030 rfl
  have r1 := r0.push1 (UInt256.ofNat 4) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.calldataload d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 1) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shr d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 1403) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (j tail (UInt256.ofNat 1403) hvalid) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperVaultCreation_block_1030_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)) (UInt256.ofNat 1)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode 0).contains (UInt256.ofNat 1403) = true)
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1030) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1403) (vyperVaultCreation_block_1030_taken_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperVaultCreation_block_1030_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vyperVaultCreation_block_1030_fallthrough`. -/
def vyperVaultCreation_block_1030_fallthrough_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1030. -/
theorem vyperVaultCreation_block_1030_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)) (UInt256.ofNat 1)) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1030) R mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1041) (vyperVaultCreation_block_1030_fallthrough_stack (ee := ee) (R := R)) mem aw rdata σ (k + 7) (C + ((28))) := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.VyperVault.CreationBytecode.decodes_code tail (t := 1008) rfl).drop 13 1030 rfl
  have r1 := r0.push1 (UInt256.ofNat 4) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.calldataload d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 1) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shr d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 1403) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperVaultCreation_block_1030_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)) (UInt256.ofNat 1)) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1030) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1041) (vyperVaultCreation_block_1030_fallthrough_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperVaultCreation_block_1030_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vyperVaultCreation_block_1041_taken`. -/
def vyperVaultCreation_block_1041_taken_stack {R : List UInt256} : List UInt256 :=
  R

/-- Final memory for bytecode block summary `vyperVaultCreation_block_1041_taken`. -/
def vyperVaultCreation_block_1041_taken_memory {tail : ByteArray} {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail).write (UInt256.ofNat 1429).toNat (x0.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32) (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat)

/-- Automatically generated RD summary for bytecode block at pc 1041. -/
theorem vyperVaultCreation_block_1041_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.xor (UInt256.ofNat ee.source.val) (memLoad (⟨0⟩ : UInt256) ((EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail).write (UInt256.ofNat 1429).toNat (x0.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32) (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat)))) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode 0).contains (UInt256.ofNat 1145) = true)
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1041) (x0 :: R) mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1145) (vyperVaultCreation_block_1041_taken_stack (R := R)) (vyperVaultCreation_block_1041_taken_memory (tail := tail) (mem := mem) (x0 := x0)) (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 32)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) rdata σ (k + 13) (C + ((40) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 32)) + (3 + 3 * (((UInt256.ofNat 32).toNat + 31) / 32)) + (memExpansionCost (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 32)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.VyperVault.CreationBytecode.decodes_code tail (t := 1008) rfl).drop 20 1041 rfl
  have r1 := r0.push1 (UInt256.ofNat 64) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := RD.genMstore r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 32) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.push2 (UInt256.ofNat 1429) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.push0 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genCodecopy r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push0 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := RD.genMload r7 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.caller d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.xor d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.iszero d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push2 (UInt256.ofNat 1145) d11.head (by evm_ov)
  have d12 := d11.next 3 rfl
  have r13 := r12.jumpiT d12.head hcond (j tail (UInt256.ofNat 1145) hvalid) (by evm_ov)
  exact RD.normalizeCounters r13 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperVaultCreation_block_1041_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.xor (UInt256.ofNat ee.source.val) (memLoad (⟨0⟩ : UInt256) ((EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail).write (UInt256.ofNat 1429).toNat (x0.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32) (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat)))) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode 0).contains (UInt256.ofNat 1145) = true)
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1041) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1145) (vyperVaultCreation_block_1041_taken_stack (R := R)) (vyperVaultCreation_block_1041_taken_memory (tail := tail) (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperVaultCreation_block_1041_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vyperVaultCreation_block_1041_fallthrough`. -/
def vyperVaultCreation_block_1041_fallthrough_stack {R : List UInt256} : List UInt256 :=
  R

/-- Final memory for bytecode block summary `vyperVaultCreation_block_1041_fallthrough`. -/
def vyperVaultCreation_block_1041_fallthrough_memory {tail : ByteArray} {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail).write (UInt256.ofNat 1429).toNat (x0.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32) (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat)

/-- Automatically generated RD summary for bytecode block at pc 1041. -/
theorem vyperVaultCreation_block_1041_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.xor (UInt256.ofNat ee.source.val) (memLoad (⟨0⟩ : UInt256) ((EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail).write (UInt256.ofNat 1429).toNat (x0.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32) (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat)))) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1041) (x0 :: R) mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1060) (vyperVaultCreation_block_1041_fallthrough_stack (R := R)) (vyperVaultCreation_block_1041_fallthrough_memory (tail := tail) (mem := mem) (x0 := x0)) (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 32)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) rdata σ (k + 13) (C + ((40) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 32)) + (3 + 3 * (((UInt256.ofNat 32).toNat + 31) / 32)) + (memExpansionCost (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 32)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.VyperVault.CreationBytecode.decodes_code tail (t := 1008) rfl).drop 20 1041 rfl
  have r1 := r0.push1 (UInt256.ofNat 64) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := RD.genMstore r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 32) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.push2 (UInt256.ofNat 1429) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.push0 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genCodecopy r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push0 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := RD.genMload r7 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.caller d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.xor d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.iszero d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push2 (UInt256.ofNat 1145) d11.head (by evm_ov)
  have d12 := d11.next 3 rfl
  have r13 := r12.jumpiNT d12.head hcond (by evm_ov)
  exact RD.normalizeCounters r13 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperVaultCreation_block_1041_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.xor (UInt256.ofNat ee.source.val) (memLoad (⟨0⟩ : UInt256) ((EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail).write (UInt256.ofNat 1429).toNat (x0.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32) (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat)))) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1041) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1060) (vyperVaultCreation_block_1041_fallthrough_stack (R := R)) (vyperVaultCreation_block_1041_fallthrough_memory (tail := tail) (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperVaultCreation_block_1041_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vyperVaultCreation_block_1060`. -/
def vyperVaultCreation_block_1060_stack {ee : ExecutionEnv} {mem : ByteArray} {R : List UInt256} : List UInt256 :=
  (((UInt256.ofNat 32) + (UInt256.land (((UInt256.ofNat 32) + (memLoad ((UInt256.ofNat 192) + (UInt256.ofNat 32)) (ee.calldata.write (UInt256.ofNat ee.calldata.size).toNat ((memLoad ((UInt256.ofNat 96) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 96) ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32) ((UInt256.ofNat 192) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 96) ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32) ((UInt256.ofNat 192) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 192) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32) ((((UInt256.ofNat 192) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)) + (memLoad ((UInt256.ofNat 192) + (UInt256.ofNat 32)) ((memLoad ((UInt256.ofNat 96) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 96) ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32) ((UInt256.ofNat 192) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 96) ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32) ((UInt256.ofNat 192) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 192) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32))).toNat (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) (memLoad ((UInt256.ofNat 192) + (UInt256.ofNat 32)) ((memLoad ((UInt256.ofNat 96) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 96) ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32) ((UInt256.ofNat 192) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 96) ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32) ((UInt256.ofNat 192) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 192) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32))) (UInt256.ofNat 31)).toNat))) + (UInt256.ofNat 31)) (UInt256.lnot (UInt256.ofNat 31)))) :: ((UInt256.ofNat 32) + (UInt256.land (((UInt256.ofNat 32) + (memLoad ((UInt256.ofNat 192) + (UInt256.ofNat 32)) (ee.calldata.write (UInt256.ofNat ee.calldata.size).toNat ((memLoad ((UInt256.ofNat 96) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 96) ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32) ((UInt256.ofNat 192) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 96) ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32) ((UInt256.ofNat 192) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 192) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32) ((((UInt256.ofNat 192) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)) + (memLoad ((UInt256.ofNat 192) + (UInt256.ofNat 32)) ((memLoad ((UInt256.ofNat 96) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 96) ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32) ((UInt256.ofNat 192) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 96) ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32) ((UInt256.ofNat 192) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 192) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32))).toNat (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) (memLoad ((UInt256.ofNat 192) + (UInt256.ofNat 32)) ((memLoad ((UInt256.ofNat 96) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 96) ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32) ((UInt256.ofNat 192) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 96) ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32) ((UInt256.ofNat 192) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 192) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32))) (UInt256.ofNat 31)).toNat))) + (UInt256.ofNat 31)) (UInt256.lnot (UInt256.ofNat 31)))) :: R)

/-- Final memory for bytecode block summary `vyperVaultCreation_block_1060`. -/
def vyperVaultCreation_block_1060_memory {ee : ExecutionEnv} {mem : ByteArray} : ByteArray :=
  ((UInt256.ofNat 147028384).toByteArray.write 0 (ee.calldata.write (UInt256.ofNat ee.calldata.size).toNat ((memLoad ((UInt256.ofNat 96) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 96) ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32) ((UInt256.ofNat 192) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 96) ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32) ((UInt256.ofNat 192) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 192) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32) ((((UInt256.ofNat 192) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)) + (memLoad ((UInt256.ofNat 192) + (UInt256.ofNat 32)) ((memLoad ((UInt256.ofNat 96) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 96) ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32) ((UInt256.ofNat 192) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 96) ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32) ((UInt256.ofNat 192) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 192) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32))).toNat (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) (memLoad ((UInt256.ofNat 192) + (UInt256.ofNat 32)) ((memLoad ((UInt256.ofNat 96) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 96) ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32) ((UInt256.ofNat 192) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 96) ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32) ((UInt256.ofNat 192) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 192) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32))) (UInt256.ofNat 31)).toNat) (UInt256.ofNat 160).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 1060. -/
theorem vyperVaultCreation_block_1060 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1060) R mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1175) (vyperVaultCreation_block_1060_stack (ee := ee) (mem := mem) (R := R)) (vyperVaultCreation_block_1060_memory (ee := ee) (mem := mem)) (M (M (M (M (M (M (M (M (M (M (M aw (UInt256.ofNat 192) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) (UInt256.ofNat 128) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) ((UInt256.ofNat 192) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 96) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (((UInt256.ofNat 192) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 192) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((((UInt256.ofNat 192) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)) + (memLoad ((UInt256.ofNat 192) + (UInt256.ofNat 32)) ((memLoad ((UInt256.ofNat 96) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 96) ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32) ((UInt256.ofNat 192) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 96) ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32) ((UInt256.ofNat 192) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 192) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32))) (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) (memLoad ((UInt256.ofNat 192) + (UInt256.ofNat 32)) ((memLoad ((UInt256.ofNat 96) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 96) ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32) ((UInt256.ofNat 192) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 96) ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32) ((UInt256.ofNat 192) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 192) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32))) (UInt256.ofNat 31))) ((UInt256.ofNat 192) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (UInt256.ofNat 160) (⟨32⟩ : UInt256)) rdata σ (k + 64) (C + ((182) + (memExpansionCost aw (UInt256.ofNat 192) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 192) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 192) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) (UInt256.ofNat 128) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw (UInt256.ofNat 192) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) (UInt256.ofNat 128) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M aw (UInt256.ofNat 192) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) (UInt256.ofNat 128) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) ((UInt256.ofNat 192) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw (UInt256.ofNat 192) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) (UInt256.ofNat 128) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) ((UInt256.ofNat 192) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 96) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M aw (UInt256.ofNat 192) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) (UInt256.ofNat 128) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) ((UInt256.ofNat 192) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 96) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (((UInt256.ofNat 192) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M aw (UInt256.ofNat 192) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) (UInt256.ofNat 128) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) ((UInt256.ofNat 192) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 96) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (((UInt256.ofNat 192) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 192) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M aw (UInt256.ofNat 192) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) (UInt256.ofNat 128) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) ((UInt256.ofNat 192) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 96) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (((UInt256.ofNat 192) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 192) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((((UInt256.ofNat 192) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)) + (memLoad ((UInt256.ofNat 192) + (UInt256.ofNat 32)) ((memLoad ((UInt256.ofNat 96) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 96) ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32) ((UInt256.ofNat 192) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 96) ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32) ((UInt256.ofNat 192) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 192) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32))) (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) (memLoad ((UInt256.ofNat 192) + (UInt256.ofNat 32)) ((memLoad ((UInt256.ofNat 96) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 96) ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32) ((UInt256.ofNat 192) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 96) ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32) ((UInt256.ofNat 192) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 192) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32))) (UInt256.ofNat 31))) + (3 + 3 * (((UInt256.land (UInt256.sub (⟨0⟩ : UInt256) (memLoad ((UInt256.ofNat 192) + (UInt256.ofNat 32)) ((memLoad ((UInt256.ofNat 96) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 96) ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32) ((UInt256.ofNat 192) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 96) ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32) ((UInt256.ofNat 192) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 192) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32))) (UInt256.ofNat 31)).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M (M (M (M (M aw (UInt256.ofNat 192) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) (UInt256.ofNat 128) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) ((UInt256.ofNat 192) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 96) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (((UInt256.ofNat 192) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 192) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((((UInt256.ofNat 192) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)) + (memLoad ((UInt256.ofNat 192) + (UInt256.ofNat 32)) ((memLoad ((UInt256.ofNat 96) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 96) ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32) ((UInt256.ofNat 192) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 96) ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32) ((UInt256.ofNat 192) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 192) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32))) (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) (memLoad ((UInt256.ofNat 192) + (UInt256.ofNat 32)) ((memLoad ((UInt256.ofNat 96) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 96) ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32) ((UInt256.ofNat 192) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 96) ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32) ((UInt256.ofNat 192) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 192) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32))) (UInt256.ofNat 31))) ((UInt256.ofNat 192) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M (M (M aw (UInt256.ofNat 192) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) (UInt256.ofNat 128) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) ((UInt256.ofNat 192) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 96) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (((UInt256.ofNat 192) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 192) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((((UInt256.ofNat 192) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)) + (memLoad ((UInt256.ofNat 192) + (UInt256.ofNat 32)) ((memLoad ((UInt256.ofNat 96) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 96) ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32) ((UInt256.ofNat 192) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 96) ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32) ((UInt256.ofNat 192) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 192) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32))) (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) (memLoad ((UInt256.ofNat 192) + (UInt256.ofNat 32)) ((memLoad ((UInt256.ofNat 96) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 96) ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32) ((UInt256.ofNat 192) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 96) ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 192).toNat 32) (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 128).toNat 32) ((UInt256.ofNat 192) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 192) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32))) (UInt256.ofNat 31))) ((UInt256.ofNat 192) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (UInt256.ofNat 160) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.VyperVault.CreationBytecode.decodes_code tail (t := 1008) rfl).drop 33 1060 rfl
  have r1 := r0.push1 (UInt256.ofNat 32) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.dup1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 192) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := RD.genMstore r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 9) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push1 (UInt256.ofNat 96) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := RD.genMstore r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.pushConst (UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384) (width := 32) (op := .PUSH32) (by decide) d7.head (by evm_ov)
  have d8 := d7.next (Nat.succ 32) rfl
  have r9 := r8.push1 (UInt256.ofNat 128) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := RD.genMstore r9 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (UInt256.ofNat 96) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.dup2 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 192) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.add d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup2 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := RD.genMload r15 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.dup2 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := RD.genMstore r17 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.push1 (UInt256.ofNat 32) d18.head (by evm_ov)
  have d19 := d18.next 2 rfl
  have r20 := r19.dup3 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.add d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := RD.genMload r21 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.push1 (UInt256.ofNat 32) d22.head (by evm_ov)
  have d23 := d22.next 2 rfl
  have r24 := r23.dup3 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.add d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := RD.genMstore r25 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.dup1 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := RD.genMload r27 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.dup1 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.push1 (UInt256.ofNat 32) d29.head (by evm_ov)
  have d30 := d29.next 2 rfl
  have r31 := r30.dup4 d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.add d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.add d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.push1 (UInt256.ofNat 31) d33.head (by evm_ov)
  have d34 := d33.next 2 rfl
  have r35 := r34.dup3 d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.push0 d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.sub d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.and d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.calldatasize d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.dup3 d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := RD.genCalldatacopy r40 d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.pop d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.pop d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.push1 (UInt256.ofNat 31) d43.head (by evm_ov)
  have d44 := d43.next 2 rfl
  have r45 := r44.not d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := r45.push1 (UInt256.ofNat 31) d45.head (by evm_ov)
  have d46 := d45.next 2 rfl
  have r47 := r46.dup3 d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := RD.genMload r47 d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  have r49 := r48.push1 (UInt256.ofNat 32) d48.head (by evm_ov)
  have d49 := d48.next 2 rfl
  have r50 := r49.add d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := r50.add d50.head (by evm_ov)
  have d51 := d50.next 1 rfl
  have r52 := r51.and d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := r52.swap1 d52.head (by evm_ov)
  have d53 := d52.next 1 rfl
  have r54 := r53.pop d53.head (by evm_ov)
  have d54 := d53.next 1 rfl
  have r55 := r54.swap1 d54.head (by evm_ov)
  have d55 := d54.next 1 rfl
  have r56 := r55.pop d55.head (by evm_ov)
  have d56 := d55.next 1 rfl
  have r57 := r56.dup2 d56.head (by evm_ov)
  have d57 := d56.next 1 rfl
  have r58 := r57.add d57.head (by evm_ov)
  have d58 := d57.next 1 rfl
  have r59 := r58.swap1 d58.head (by evm_ov)
  have d59 := d58.next 1 rfl
  have r60 := r59.pop d59.head (by evm_ov)
  have d60 := d59.next 1 rfl
  have r61 := r60.push4 (UInt256.ofNat 147028384) d60.head (by evm_ov)
  have d61 := d60.next 5 rfl
  have r62 := r61.push1 (UInt256.ofNat 160) d61.head (by evm_ov)
  have d62 := d61.next 2 rfl
  have r63 := RD.genMstore r62 d62.head (by evm_ov)
  have d63 := d62.next 1 rfl
  have r64 := r63.dup1 d63.head (by evm_ov)
  exact RD.normalizeCounters r64 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperVaultCreation_block_1060_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1060) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1175) (vyperVaultCreation_block_1060_stack (ee := ee) (mem := mem) (R := R)) (vyperVaultCreation_block_1060_memory (ee := ee) (mem := mem)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperVaultCreation_block_1060 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 1175. -/
theorem vyperVaultCreation_block_1175 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1175) (x0 :: R) mem aw rdata σ k C)
    : RDrev fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) g s0 := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.VyperVault.CreationBytecode.decodes_code tail (t := 1008) rfl).drop 97 1175 rfl
  have r1 := r0.push1 (UInt256.ofNat 4) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.add d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 188) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  exact RD.genRev r3 d3.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 1181. -/
theorem vyperVaultCreation_block_1181 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1181) R mem aw rdata σ k C)
    : RDret fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) g s0 (sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 4) (memLoad (UInt256.ofNat 64) mem)) ByteArray.empty := by
  let r0 := h
  have d0 := EquiVM.Tests.Pipeline.VyperVault.CreationBytecode.decodes_code tail (t := 1181) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 4) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  obtain ⟨_, _, r5⟩ := RD.sstore r4 hperm d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  exact r5.stop d5.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 1189. -/
theorem vyperVaultCreation_block_1189_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 1553423035)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode 0).contains (UInt256.ofNat 1399) = true)
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1189) (x0 :: R) mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1399) (x0 :: R) mem aw rdata σ (k + 6) (C + ((23))) := by
  let r0 := h
  have d0 := EquiVM.Tests.Pipeline.VyperVault.CreationBytecode.decodes_code tail (t := 1189) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 1553423035) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.xor d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 1399) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (j tail (UInt256.ofNat 1399) hvalid) (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperVaultCreation_block_1189_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 1553423035)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode 0).contains (UInt256.ofNat 1399) = true)
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1189) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1399) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperVaultCreation_block_1189_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 1189. -/
theorem vyperVaultCreation_block_1189_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 1553423035)) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1189) (x0 :: R) mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1201) (x0 :: R) mem aw rdata σ (k + 6) (C + ((23))) := by
  let r0 := h
  have d0 := EquiVM.Tests.Pipeline.VyperVault.CreationBytecode.decodes_code tail (t := 1189) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 1553423035) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.xor d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 1399) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperVaultCreation_block_1189_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 1553423035)) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1189) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1201) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperVaultCreation_block_1189_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 1201. -/
theorem vyperVaultCreation_block_1201_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue ≠ (UInt256.ofNat 0))
    (hvalid : (D_J EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode 0).contains (UInt256.ofNat 1403) = true)
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1201) R mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1403) R mem aw rdata σ (k + 3) (C + ((15))) := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.VyperVault.CreationBytecode.decodes_code tail (t := 1189) rfl).drop 6 1201 rfl
  have r1 := r0.callvalue d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 1403) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiT d2.head hcond (j tail (UInt256.ofNat 1403) hvalid) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperVaultCreation_block_1201_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue ≠ (UInt256.ofNat 0))
    (hvalid : (D_J EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode 0).contains (UInt256.ofNat 1403) = true)
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1201) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1403) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperVaultCreation_block_1201_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 1201. -/
theorem vyperVaultCreation_block_1201_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1201) R mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1206) R mem aw rdata σ (k + 3) (C + ((15))) := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.VyperVault.CreationBytecode.decodes_code tail (t := 1189) rfl).drop 6 1201 rfl
  have r1 := r0.callvalue d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 1403) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiNT d2.head hcond (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperVaultCreation_block_1201_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1201) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1206) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperVaultCreation_block_1201_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 1206. -/
theorem vyperVaultCreation_block_1206 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1206) R mem aw rdata σ k C)
    : RDret fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) g s0 σ (((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 4) (⟨0⟩ : UInt256))).toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32).readWithPadding (UInt256.ofNat 64).toNat (UInt256.ofNat 32).toNat) := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.VyperVault.CreationBytecode.decodes_code tail (t := 1189) rfl).drop 9 1206 rfl
  have r1 := r0.push1 (UInt256.ofNat 4) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  obtain ⟨_, _, r2⟩ := RD.sload r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 64) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := RD.genMstore r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 32) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push1 (UInt256.ofNat 64) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  exact RD.genRet r6 d6.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 1217. -/
theorem vyperVaultCreation_block_1217_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 2376452955)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode 0).contains (UInt256.ofNat 1211) = true)
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1217) (x0 :: R) mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1211) (x0 :: R) mem aw rdata σ (k + 6) (C + ((23))) := by
  let r0 := h
  have d0 := EquiVM.Tests.Pipeline.VyperVault.CreationBytecode.decodes_code tail (t := 1217) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 2376452955) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.xor d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 1211) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (j tail (UInt256.ofNat 1211) hvalid) (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperVaultCreation_block_1217_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 2376452955)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode 0).contains (UInt256.ofNat 1211) = true)
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1217) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1211) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperVaultCreation_block_1217_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 1217. -/
theorem vyperVaultCreation_block_1217_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 2376452955)) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1217) (x0 :: R) mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1229) (x0 :: R) mem aw rdata σ (k + 6) (C + ((23))) := by
  let r0 := h
  have d0 := EquiVM.Tests.Pipeline.VyperVault.CreationBytecode.decodes_code tail (t := 1217) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 2376452955) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.xor d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 1211) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperVaultCreation_block_1217_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 2376452955)) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1217) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1229) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperVaultCreation_block_1217_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 1229. -/
theorem vyperVaultCreation_block_1229_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue ≠ (UInt256.ofNat 0))
    (hvalid : (D_J EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode 0).contains (UInt256.ofNat 1403) = true)
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1229) R mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1403) R mem aw rdata σ (k + 3) (C + ((15))) := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.VyperVault.CreationBytecode.decodes_code tail (t := 1217) rfl).drop 6 1229 rfl
  have r1 := r0.callvalue d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 1403) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiT d2.head hcond (j tail (UInt256.ofNat 1403) hvalid) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperVaultCreation_block_1229_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue ≠ (UInt256.ofNat 0))
    (hvalid : (D_J EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode 0).contains (UInt256.ofNat 1403) = true)
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1229) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1403) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperVaultCreation_block_1229_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 1229. -/
theorem vyperVaultCreation_block_1229_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1229) R mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1234) R mem aw rdata σ (k + 3) (C + ((15))) := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.VyperVault.CreationBytecode.decodes_code tail (t := 1217) rfl).drop 6 1229 rfl
  have r1 := r0.callvalue d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 1403) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiNT d2.head hcond (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperVaultCreation_block_1229_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1229) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1234) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperVaultCreation_block_1229_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 1234. -/
theorem vyperVaultCreation_block_1234 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1234) R mem aw rdata σ k C)
    : RDret fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) g s0 σ (((EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail).write (UInt256.ofNat 1429).toNat mem (UInt256.ofNat 64).toNat (UInt256.ofNat 32).toNat).readWithPadding (UInt256.ofNat 64).toNat (UInt256.ofNat 32).toNat) := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.VyperVault.CreationBytecode.decodes_code tail (t := 1217) rfl).drop 9 1234 rfl
  have r1 := r0.push1 (UInt256.ofNat 32) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.push2 (UInt256.ofNat 1429) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push1 (UInt256.ofNat 64) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := RD.genCodecopy r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 32) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push1 (UInt256.ofNat 64) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  exact RD.genRet r6 d6.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 1247. -/
theorem vyperVaultCreation_block_1247_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 669136355)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode 0).contains (UInt256.ofNat 1399) = true)
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1247) (x0 :: R) mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1399) (x0 :: R) mem aw rdata σ (k + 6) (C + ((23))) := by
  let r0 := h
  have d0 := EquiVM.Tests.Pipeline.VyperVault.CreationBytecode.decodes_code tail (t := 1247) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 669136355) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.xor d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 1399) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (j tail (UInt256.ofNat 1399) hvalid) (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperVaultCreation_block_1247_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 669136355)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode 0).contains (UInt256.ofNat 1399) = true)
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1247) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1399) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperVaultCreation_block_1247_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

end vyperVaultCreationBlocks
