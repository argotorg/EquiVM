import Reasoning.Reach
import Reasoning.Initcode
import EquiVM.Tests.Pipeline.VyperVault.Immutables
import EquiVM.Tests.Pipeline.VyperVault.ImmutableCode
import EquiVM.Tests.Pipeline.VyperVault.Bytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace vyperVaultBlocks

set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `vyperVault_block_0`. -/
def vyperVault_block_0_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) (UInt256.ofNat 224)) :: R)

/-- Final memory for bytecode block summary `vyperVault_block_0`. -/
def vyperVault_block_0_memory {suffix : ByteArray} {ee : ExecutionEnv} {mem : ByteArray} : ByteArray :=
  ((EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix).write ((UInt256.ofNat 1407) + (UInt256.shiftLeft (UInt256.mod (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) (UInt256.ofNat 224)) (UInt256.ofNat 11)) (UInt256.ofNat 1))).toNat mem (UInt256.ofNat 30).toNat (UInt256.ofNat 2).toNat)

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem vyperVault_block_0 {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) 0).contains (memLoad (⟨0⟩ : UInt256) ((EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix).write ((UInt256.ofNat 1407) + (UInt256.shiftLeft (UInt256.mod (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) (UInt256.ofNat 224)) (UInt256.ofNat 11)) (UInt256.ofNat 1))).toNat mem (UInt256.ofNat 30).toNat (UInt256.ofNat 2).toNat)) = true)
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (memLoad (⟨0⟩ : UInt256) ((EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix).write ((UInt256.ofNat 1407) + (UInt256.shiftLeft (UInt256.mod (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) (UInt256.ofNat 224)) (UInt256.ofNat 11)) (UInt256.ofNat 1))).toNat mem (UInt256.ofNat 30).toNat (UInt256.ofNat 2).toNat)) (vyperVault_block_0_stack (ee := ee) (R := R)) (vyperVault_block_0_memory (suffix := suffix) (ee := ee) (mem := mem)) (M (M aw (UInt256.ofNat 30) (UInt256.ofNat 2)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) rdata σ (k + 17) (C + ((53) + (memExpansionCost aw (UInt256.ofNat 30) (UInt256.ofNat 2)) + (3 + 3 * (((UInt256.ofNat 2).toNat + 31) / 32)) + (memExpansionCost (M aw (UInt256.ofNat 30) (UInt256.ofNat 2)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := EquiVM.Tests.Pipeline.VyperVault.Bytecode.decodes_code suffix (t := 0) rfl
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
  have r6 := r5.push1 (UInt256.ofNat 11) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.dup3 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.mod d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 1) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.shl d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push2 (UInt256.ofNat 1407) d10.head (by evm_ov)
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
theorem vyperVault_block_0_packed {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) 0).contains (memLoad (⟨0⟩ : UInt256) ((EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix).write ((UInt256.ofNat 1407) + (UInt256.shiftLeft (UInt256.mod (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) (UInt256.ofNat 224)) (UInt256.ofNat 11)) (UInt256.ofNat 1))).toNat mem (UInt256.ofNat 30).toNat (UInt256.ofNat 2).toNat)) = true)
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (memLoad (⟨0⟩ : UInt256) ((EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix).write ((UInt256.ofNat 1407) + (UInt256.shiftLeft (UInt256.mod (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) (UInt256.ofNat 224)) (UInt256.ofNat 11)) (UInt256.ofNat 1))).toNat mem (UInt256.ofNat 30).toNat (UInt256.ofNat 2).toNat)) (vyperVault_block_0_stack (ee := ee) (R := R)) (vyperVault_block_0_memory (suffix := suffix) (ee := ee) (mem := mem)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperVault_block_0 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 24. -/
theorem vyperVault_block_24_taken {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 3504541104)) ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 24) (x0 :: R) mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 461) (x0 :: R) mem aw rdata σ (k + 6) (C + ((23))) := by
  let r0 := h
  have d0 := EquiVM.Tests.Pipeline.VyperVault.Bytecode.decodes_code suffix (t := 24) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 3504541104) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.xor d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 461) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (EquiVM.Tests.Pipeline.VyperVault.Bytecode.jumpdest_code suffix (t := 461) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperVault_block_24_taken_packed {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 3504541104)) ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 24) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 461) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperVault_block_24_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 24. -/
theorem vyperVault_block_24_fallthrough {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 3504541104)) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 24) (x0 :: R) mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 36) (x0 :: R) mem aw rdata σ (k + 6) (C + ((23))) := by
  let r0 := h
  have d0 := EquiVM.Tests.Pipeline.VyperVault.Bytecode.decodes_code suffix (t := 24) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 3504541104) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.xor d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 461) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperVault_block_24_fallthrough_packed {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 3504541104)) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 24) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 36) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperVault_block_24_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 36. -/
theorem vyperVault_block_36_taken {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.isZero (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 4) (⟨0⟩ : UInt256)))) ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 36) R mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 165) R mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.VyperVault.Bytecode.decodes_code suffix (t := 24) rfl).drop 6 36 rfl
  have r1 := r0.push1 (UInt256.ofNat 4) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  obtain ⟨_, _, r2⟩ := RD.sload r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.iszero d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 165) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (EquiVM.Tests.Pipeline.VyperVault.Bytecode.jumpdest_code suffix (t := 165) rfl rfl) (by evm_ov)
  exact ⟨_, _, r5⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperVault_block_36_taken_packed {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.isZero (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 4) (⟨0⟩ : UInt256)))) ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 36) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 165) R mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := vyperVault_block_36_taken hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 36. -/
theorem vyperVault_block_36_fallthrough {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.isZero (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 4) (⟨0⟩ : UInt256)))) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 36) R mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 44) R mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.VyperVault.Bytecode.decodes_code suffix (t := 24) rfl).drop 6 36 rfl
  have r1 := r0.push1 (UInt256.ofNat 4) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  obtain ⟨_, _, r2⟩ := RD.sload r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.iszero d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 165) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond (by evm_ov)
  exact ⟨_, _, r5⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperVault_block_36_fallthrough_packed {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.isZero (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 4) (⟨0⟩ : UInt256)))) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 36) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 44) R mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := vyperVault_block_36_fallthrough hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vyperVault_block_44`. -/
def vyperVault_block_44_stack {ee : ExecutionEnv} {mem : ByteArray} {R : List UInt256} : List UInt256 :=
  (((UInt256.ofNat 32) + (UInt256.land (((UInt256.ofNat 32) + (memLoad ((UInt256.ofNat 160) + (UInt256.ofNat 32)) (ee.calldata.write (UInt256.ofNat ee.calldata.size).toNat ((memLoad ((UInt256.ofNat 64) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32) ((((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)) + (memLoad ((UInt256.ofNat 160) + (UInt256.ofNat 32)) ((memLoad ((UInt256.ofNat 64) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32))).toNat (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) (memLoad ((UInt256.ofNat 160) + (UInt256.ofNat 32)) ((memLoad ((UInt256.ofNat 64) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32))) (UInt256.ofNat 31)).toNat))) + (UInt256.ofNat 31)) (UInt256.lnot (UInt256.ofNat 31)))) :: ((UInt256.ofNat 32) + (UInt256.land (((UInt256.ofNat 32) + (memLoad ((UInt256.ofNat 160) + (UInt256.ofNat 32)) (ee.calldata.write (UInt256.ofNat ee.calldata.size).toNat ((memLoad ((UInt256.ofNat 64) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32) ((((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)) + (memLoad ((UInt256.ofNat 160) + (UInt256.ofNat 32)) ((memLoad ((UInt256.ofNat 64) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32))).toNat (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) (memLoad ((UInt256.ofNat 160) + (UInt256.ofNat 32)) ((memLoad ((UInt256.ofNat 64) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32))) (UInt256.ofNat 31)).toNat))) + (UInt256.ofNat 31)) (UInt256.lnot (UInt256.ofNat 31)))) :: R)

/-- Final memory for bytecode block summary `vyperVault_block_44`. -/
def vyperVault_block_44_memory {ee : ExecutionEnv} {mem : ByteArray} : ByteArray :=
  ((UInt256.ofNat 147028384).toByteArray.write 0 (ee.calldata.write (UInt256.ofNat ee.calldata.size).toNat ((memLoad ((UInt256.ofNat 64) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32) ((((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)) + (memLoad ((UInt256.ofNat 160) + (UInt256.ofNat 32)) ((memLoad ((UInt256.ofNat 64) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32))).toNat (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) (memLoad ((UInt256.ofNat 160) + (UInt256.ofNat 32)) ((memLoad ((UInt256.ofNat 64) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32))) (UInt256.ofNat 31)).toNat) (UInt256.ofNat 128).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 44. -/
theorem vyperVault_block_44 {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 44) R mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 159) (vyperVault_block_44_stack (ee := ee) (mem := mem) (R := R)) (vyperVault_block_44_memory (ee := ee) (mem := mem)) (M (M (M (M (M (M (M (M (M (M (M aw (UInt256.ofNat 160) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((UInt256.ofNat 160) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 64) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 160) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)) + (memLoad ((UInt256.ofNat 160) + (UInt256.ofNat 32)) ((memLoad ((UInt256.ofNat 64) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32))) (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) (memLoad ((UInt256.ofNat 160) + (UInt256.ofNat 32)) ((memLoad ((UInt256.ofNat 64) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32))) (UInt256.ofNat 31))) ((UInt256.ofNat 160) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (UInt256.ofNat 128) (⟨32⟩ : UInt256)) rdata σ (k + 64) (C + ((182) + (memExpansionCost aw (UInt256.ofNat 160) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 160) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 160) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw (UInt256.ofNat 160) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M aw (UInt256.ofNat 160) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((UInt256.ofNat 160) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw (UInt256.ofNat 160) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((UInt256.ofNat 160) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 64) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M aw (UInt256.ofNat 160) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((UInt256.ofNat 160) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 64) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M aw (UInt256.ofNat 160) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((UInt256.ofNat 160) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 64) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 160) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M aw (UInt256.ofNat 160) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((UInt256.ofNat 160) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 64) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 160) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)) + (memLoad ((UInt256.ofNat 160) + (UInt256.ofNat 32)) ((memLoad ((UInt256.ofNat 64) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32))) (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) (memLoad ((UInt256.ofNat 160) + (UInt256.ofNat 32)) ((memLoad ((UInt256.ofNat 64) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32))) (UInt256.ofNat 31))) + (3 + 3 * (((UInt256.land (UInt256.sub (⟨0⟩ : UInt256) (memLoad ((UInt256.ofNat 160) + (UInt256.ofNat 32)) ((memLoad ((UInt256.ofNat 64) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32))) (UInt256.ofNat 31)).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M (M (M (M (M aw (UInt256.ofNat 160) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((UInt256.ofNat 160) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 64) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 160) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)) + (memLoad ((UInt256.ofNat 160) + (UInt256.ofNat 32)) ((memLoad ((UInt256.ofNat 64) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32))) (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) (memLoad ((UInt256.ofNat 160) + (UInt256.ofNat 32)) ((memLoad ((UInt256.ofNat 64) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32))) (UInt256.ofNat 31))) ((UInt256.ofNat 160) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M (M (M aw (UInt256.ofNat 160) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((UInt256.ofNat 160) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 64) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 160) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)) + (memLoad ((UInt256.ofNat 160) + (UInt256.ofNat 32)) ((memLoad ((UInt256.ofNat 64) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32))) (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) (memLoad ((UInt256.ofNat 160) + (UInt256.ofNat 32)) ((memLoad ((UInt256.ofNat 64) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32))) (UInt256.ofNat 31))) ((UInt256.ofNat 160) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (UInt256.ofNat 128) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.VyperVault.Bytecode.decodes_code suffix (t := 24) rfl).drop 11 44 rfl
  have r1 := r0.push1 (UInt256.ofNat 32) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.dup1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 160) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := RD.genMstore r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 6) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push1 (UInt256.ofNat 64) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := RD.genMstore r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.pushConst (UInt256.ofNat 50831233822003459068525898059559239226690995904069007365689577880505865469952) (width := 32) (op := .PUSH32) (by decide) d7.head (by evm_ov)
  have d8 := d7.next (Nat.succ 32) rfl
  have r9 := r8.push1 (UInt256.ofNat 96) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := RD.genMstore r9 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (UInt256.ofNat 64) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.dup2 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 160) d12.head (by evm_ov)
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
  have r62 := r61.push1 (UInt256.ofNat 128) d61.head (by evm_ov)
  have d62 := d61.next 2 rfl
  have r63 := RD.genMstore r62 d62.head (by evm_ov)
  have d63 := d62.next 1 rfl
  have r64 := r63.dup1 d63.head (by evm_ov)
  exact RD.normalizeCounters r64 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperVault_block_44_packed {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 44) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 159) (vyperVault_block_44_stack (ee := ee) (mem := mem) (R := R)) (vyperVault_block_44_memory (ee := ee) (mem := mem)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperVault_block_44 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 159. -/
theorem vyperVault_block_159 {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 159) (x0 :: R) mem aw rdata σ k C)
    : RDrev fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) g s0 := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.VyperVault.Bytecode.decodes_code suffix (t := 24) rfl).drop 75 159 rfl
  have r1 := r0.push1 (UInt256.ofNat 4) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.add d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 156) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  exact RD.genRev r3 d3.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 165. -/
theorem vyperVault_block_165_taken {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 165) R mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 292) R mem aw rdata σ (k + 4) (C + ((16))) := by
  let r0 := h
  have d0 := EquiVM.Tests.Pipeline.VyperVault.Bytecode.decodes_code suffix (t := 165) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.callvalue d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 292) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.jumpiT d3.head hcond (EquiVM.Tests.Pipeline.VyperVault.Bytecode.jumpdest_code suffix (t := 292) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r4 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperVault_block_165_taken_packed {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 165) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 292) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperVault_block_165_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 165. -/
theorem vyperVault_block_165_fallthrough {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 165) R mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 171) R mem aw rdata σ (k + 4) (C + ((16))) := by
  let r0 := h
  have d0 := EquiVM.Tests.Pipeline.VyperVault.Bytecode.decodes_code suffix (t := 165) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.callvalue d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 292) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.jumpiNT d3.head hcond (by evm_ov)
  exact RD.normalizeCounters r4 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperVault_block_165_fallthrough_packed {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 165) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 171) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperVault_block_165_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vyperVault_block_171`. -/
def vyperVault_block_171_stack {ee : ExecutionEnv} {mem : ByteArray} {R : List UInt256} : List UInt256 :=
  (((UInt256.ofNat 32) + (UInt256.land (((UInt256.ofNat 32) + (memLoad ((UInt256.ofNat 160) + (UInt256.ofNat 32)) (ee.calldata.write (UInt256.ofNat ee.calldata.size).toNat ((memLoad ((UInt256.ofNat 64) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32) ((((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)) + (memLoad ((UInt256.ofNat 160) + (UInt256.ofNat 32)) ((memLoad ((UInt256.ofNat 64) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32))).toNat (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) (memLoad ((UInt256.ofNat 160) + (UInt256.ofNat 32)) ((memLoad ((UInt256.ofNat 64) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32))) (UInt256.ofNat 31)).toNat))) + (UInt256.ofNat 31)) (UInt256.lnot (UInt256.ofNat 31)))) :: ((UInt256.ofNat 32) + (UInt256.land (((UInt256.ofNat 32) + (memLoad ((UInt256.ofNat 160) + (UInt256.ofNat 32)) (ee.calldata.write (UInt256.ofNat ee.calldata.size).toNat ((memLoad ((UInt256.ofNat 64) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32) ((((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)) + (memLoad ((UInt256.ofNat 160) + (UInt256.ofNat 32)) ((memLoad ((UInt256.ofNat 64) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32))).toNat (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) (memLoad ((UInt256.ofNat 160) + (UInt256.ofNat 32)) ((memLoad ((UInt256.ofNat 64) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32))) (UInt256.ofNat 31)).toNat))) + (UInt256.ofNat 31)) (UInt256.lnot (UInt256.ofNat 31)))) :: R)

/-- Final memory for bytecode block summary `vyperVault_block_171`. -/
def vyperVault_block_171_memory {ee : ExecutionEnv} {mem : ByteArray} : ByteArray :=
  ((UInt256.ofNat 147028384).toByteArray.write 0 (ee.calldata.write (UInt256.ofNat ee.calldata.size).toNat ((memLoad ((UInt256.ofNat 64) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32) ((((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)) + (memLoad ((UInt256.ofNat 160) + (UInt256.ofNat 32)) ((memLoad ((UInt256.ofNat 64) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32))).toNat (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) (memLoad ((UInt256.ofNat 160) + (UInt256.ofNat 32)) ((memLoad ((UInt256.ofNat 64) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32))) (UInt256.ofNat 31)).toNat) (UInt256.ofNat 128).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 171. -/
theorem vyperVault_block_171 {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 171) R mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 286) (vyperVault_block_171_stack (ee := ee) (mem := mem) (R := R)) (vyperVault_block_171_memory (ee := ee) (mem := mem)) (M (M (M (M (M (M (M (M (M (M (M aw (UInt256.ofNat 160) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((UInt256.ofNat 160) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 64) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 160) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)) + (memLoad ((UInt256.ofNat 160) + (UInt256.ofNat 32)) ((memLoad ((UInt256.ofNat 64) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32))) (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) (memLoad ((UInt256.ofNat 160) + (UInt256.ofNat 32)) ((memLoad ((UInt256.ofNat 64) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32))) (UInt256.ofNat 31))) ((UInt256.ofNat 160) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (UInt256.ofNat 128) (⟨32⟩ : UInt256)) rdata σ (k + 64) (C + ((182) + (memExpansionCost aw (UInt256.ofNat 160) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 160) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 160) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw (UInt256.ofNat 160) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M aw (UInt256.ofNat 160) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((UInt256.ofNat 160) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw (UInt256.ofNat 160) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((UInt256.ofNat 160) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 64) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M aw (UInt256.ofNat 160) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((UInt256.ofNat 160) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 64) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M aw (UInt256.ofNat 160) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((UInt256.ofNat 160) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 64) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 160) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M aw (UInt256.ofNat 160) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((UInt256.ofNat 160) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 64) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 160) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)) + (memLoad ((UInt256.ofNat 160) + (UInt256.ofNat 32)) ((memLoad ((UInt256.ofNat 64) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32))) (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) (memLoad ((UInt256.ofNat 160) + (UInt256.ofNat 32)) ((memLoad ((UInt256.ofNat 64) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32))) (UInt256.ofNat 31))) + (3 + 3 * (((UInt256.land (UInt256.sub (⟨0⟩ : UInt256) (memLoad ((UInt256.ofNat 160) + (UInt256.ofNat 32)) ((memLoad ((UInt256.ofNat 64) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32))) (UInt256.ofNat 31)).toNat + 31) / 32)) + (memExpansionCost (M (M (M (M (M (M (M (M (M aw (UInt256.ofNat 160) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((UInt256.ofNat 160) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 64) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 160) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)) + (memLoad ((UInt256.ofNat 160) + (UInt256.ofNat 32)) ((memLoad ((UInt256.ofNat 64) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32))) (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) (memLoad ((UInt256.ofNat 160) + (UInt256.ofNat 32)) ((memLoad ((UInt256.ofNat 64) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32))) (UInt256.ofNat 31))) ((UInt256.ofNat 160) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M (M (M aw (UInt256.ofNat 160) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((UInt256.ofNat 160) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 64) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((UInt256.ofNat 160) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)) + (memLoad ((UInt256.ofNat 160) + (UInt256.ofNat 32)) ((memLoad ((UInt256.ofNat 64) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32))) (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) (memLoad ((UInt256.ofNat 160) + (UInt256.ofNat 32)) ((memLoad ((UInt256.ofNat 64) + (UInt256.ofNat 32)) ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 mem (UInt256.ofNat 160).toNat 32) (UInt256.ofNat 64).toNat 32) (UInt256.ofNat 96).toNat 32) ((UInt256.ofNat 160) + (UInt256.ofNat 32)).toNat 32) (((UInt256.ofNat 160) + (UInt256.ofNat 32)) + (UInt256.ofNat 32)).toNat 32))) (UInt256.ofNat 31))) ((UInt256.ofNat 160) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (UInt256.ofNat 128) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.VyperVault.Bytecode.decodes_code suffix (t := 165) rfl).drop 4 171 rfl
  have r1 := r0.push1 (UInt256.ofNat 32) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.dup1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 160) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := RD.genMstore r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 12) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push1 (UInt256.ofNat 64) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := RD.genMstore r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.pushConst (UInt256.ofNat 55361408875750024330663736354674160073393321360612667902460252934127505899520) (width := 32) (op := .PUSH32) (by decide) d7.head (by evm_ov)
  have d8 := d7.next (Nat.succ 32) rfl
  have r9 := r8.push1 (UInt256.ofNat 96) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := RD.genMstore r9 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (UInt256.ofNat 64) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.dup2 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 160) d12.head (by evm_ov)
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
  have r62 := r61.push1 (UInt256.ofNat 128) d61.head (by evm_ov)
  have d62 := d61.next 2 rfl
  have r63 := RD.genMstore r62 d62.head (by evm_ov)
  have d63 := d62.next 1 rfl
  have r64 := r63.dup1 d63.head (by evm_ov)
  exact RD.normalizeCounters r64 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperVault_block_171_packed {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 171) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 286) (vyperVault_block_171_stack (ee := ee) (mem := mem) (R := R)) (vyperVault_block_171_memory (ee := ee) (mem := mem)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperVault_block_171 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 286. -/
theorem vyperVault_block_286 {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 286) (x0 :: R) mem aw rdata σ k C)
    : RDrev fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) g s0 := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.VyperVault.Bytecode.decodes_code suffix (t := 165) rfl).drop 68 286 rfl
  have r1 := r0.push1 (UInt256.ofNat 4) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.add d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 156) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  exact RD.genRev r3 d3.head (by evm_ov)

/-- Final stack for bytecode block summary `vyperVault_block_292_taken`. -/
def vyperVault_block_292_taken_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  ((UInt256.mul ee.weiValue (UInt256.ofNat 25)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 292. -/
theorem vyperVault_block_292_taken {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.xor (UInt256.div (UInt256.mul ee.weiValue (UInt256.ofNat 25)) (UInt256.ofNat 25)) ee.weiValue) ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 292) R mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 1403) (vyperVault_block_292_taken_stack (ee := ee) (R := R)) mem aw rdata σ (k + 11) (C + ((40))) := by
  let r0 := h
  have d0 := EquiVM.Tests.Pipeline.VyperVault.Bytecode.decodes_code suffix (t := 292) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 25) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.callvalue d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.mul d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.callvalue d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 25) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.dup3 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.div d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.xor d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (UInt256.ofNat 1403) d9.head (by evm_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jumpiT d10.head hcond (EquiVM.Tests.Pipeline.VyperVault.Bytecode.jumpdest_code suffix (t := 1403) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r11 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperVault_block_292_taken_packed {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.xor (UInt256.div (UInt256.mul ee.weiValue (UInt256.ofNat 25)) (UInt256.ofNat 25)) ee.weiValue) ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 292) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 1403) (vyperVault_block_292_taken_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperVault_block_292_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vyperVault_block_292_fallthrough`. -/
def vyperVault_block_292_fallthrough_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  ((UInt256.mul ee.weiValue (UInt256.ofNat 25)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 292. -/
theorem vyperVault_block_292_fallthrough {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.xor (UInt256.div (UInt256.mul ee.weiValue (UInt256.ofNat 25)) (UInt256.ofNat 25)) ee.weiValue) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 292) R mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 307) (vyperVault_block_292_fallthrough_stack (ee := ee) (R := R)) mem aw rdata σ (k + 11) (C + ((40))) := by
  let r0 := h
  have d0 := EquiVM.Tests.Pipeline.VyperVault.Bytecode.decodes_code suffix (t := 292) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 25) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.callvalue d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.mul d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.callvalue d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 25) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.dup3 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.div d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.xor d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (UInt256.ofNat 1403) d9.head (by evm_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jumpiNT d10.head hcond (by evm_ov)
  exact RD.normalizeCounters r11 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperVault_block_292_fallthrough_packed {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.xor (UInt256.div (UInt256.mul ee.weiValue (UInt256.ofNat 25)) (UInt256.ofNat 25)) ee.weiValue) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 292) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 307) (vyperVault_block_292_fallthrough_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperVault_block_292_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vyperVault_block_307_taken`. -/
def vyperVault_block_307_taken_stack {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.sub ee.weiValue (memLoad (UInt256.ofNat 64) ((UInt256.div x0 (UInt256.ofNat 10000)).toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32))) :: (memLoad (UInt256.ofNat 64) ((UInt256.div x0 (UInt256.ofNat 10000)).toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32)) :: R)

/-- Final memory for bytecode block summary `vyperVault_block_307_taken`. -/
def vyperVault_block_307_taken_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.div x0 (UInt256.ofNat 10000)).toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 307. -/
theorem vyperVault_block_307_taken {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.sub ee.weiValue (memLoad (UInt256.ofNat 64) ((UInt256.div x0 (UInt256.ofNat 10000)).toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32))) ee.weiValue) ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 307) (x0 :: R) mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 1403) (vyperVault_block_307_taken_stack (ee := ee) (mem := mem) (x0 := x0) (R := R)) (vyperVault_block_307_taken_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata σ (k + 17) (C + ((57) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.VyperVault.Bytecode.decodes_code suffix (t := 292) rfl).drop 11 307 rfl
  have r1 := r0.push2 (UInt256.ofNat 10000) d0.head (by evm_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.dup2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.div d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 64) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := RD.genMstore r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (UInt256.ofNat 64) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := RD.genMload r8 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup1 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.callvalue d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.sub d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.callvalue d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup2 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.gt d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push2 (UInt256.ofNat 1403) d15.head (by evm_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.jumpiT d16.head hcond (EquiVM.Tests.Pipeline.VyperVault.Bytecode.jumpdest_code suffix (t := 1403) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r17 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperVault_block_307_taken_packed {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.sub ee.weiValue (memLoad (UInt256.ofNat 64) ((UInt256.div x0 (UInt256.ofNat 10000)).toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32))) ee.weiValue) ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 307) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 1403) (vyperVault_block_307_taken_stack (ee := ee) (mem := mem) (x0 := x0) (R := R)) (vyperVault_block_307_taken_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperVault_block_307_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vyperVault_block_307_fallthrough`. -/
def vyperVault_block_307_fallthrough_stack {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.sub ee.weiValue (memLoad (UInt256.ofNat 64) ((UInt256.div x0 (UInt256.ofNat 10000)).toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32))) :: (memLoad (UInt256.ofNat 64) ((UInt256.div x0 (UInt256.ofNat 10000)).toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32)) :: R)

/-- Final memory for bytecode block summary `vyperVault_block_307_fallthrough`. -/
def vyperVault_block_307_fallthrough_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.div x0 (UInt256.ofNat 10000)).toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 307. -/
theorem vyperVault_block_307_fallthrough {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.sub ee.weiValue (memLoad (UInt256.ofNat 64) ((UInt256.div x0 (UInt256.ofNat 10000)).toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32))) ee.weiValue) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 307) (x0 :: R) mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 330) (vyperVault_block_307_fallthrough_stack (ee := ee) (mem := mem) (x0 := x0) (R := R)) (vyperVault_block_307_fallthrough_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata σ (k + 17) (C + ((57) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.VyperVault.Bytecode.decodes_code suffix (t := 292) rfl).drop 11 307 rfl
  have r1 := r0.push2 (UInt256.ofNat 10000) d0.head (by evm_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.dup2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.div d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 64) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := RD.genMstore r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (UInt256.ofNat 64) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := RD.genMload r8 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup1 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.callvalue d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.sub d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.callvalue d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup2 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.gt d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push2 (UInt256.ofNat 1403) d15.head (by evm_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.jumpiNT d16.head hcond (by evm_ov)
  exact RD.normalizeCounters r17 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperVault_block_307_fallthrough_packed {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.sub ee.weiValue (memLoad (UInt256.ofNat 64) ((UInt256.div x0 (UInt256.ofNat 10000)).toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32))) ee.weiValue) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 307) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 330) (vyperVault_block_307_fallthrough_stack (ee := ee) (mem := mem) (x0 := x0) (R := R)) (vyperVault_block_307_fallthrough_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vyperVault_block_307_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vyperVault_block_330_taken`. -/
def vyperVault_block_330_taken_stack {ee : ExecutionEnv} {mem : ByteArray} {σ : AccountMap} {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  (((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.ofNat ee.source.val).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32)) (⟨0⟩ : UInt256))) + (memLoad (UInt256.ofNat 96) ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.ofNat ee.source.val).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32))) :: (memLoad (UInt256.ofNat 96) ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.ofNat ee.source.val).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32)) :: (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.ofNat ee.source.val).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32)) (⟨0⟩ : UInt256))) :: (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.ofNat ee.source.val).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32)) :: R)

/-- Final memory for bytecode block summary `vyperVault_block_330_taken`. -/
def vyperVault_block_330_taken_memory {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.ofNat ee.source.val).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 330. -/
theorem vyperVault_block_330_taken {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.lt ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.ofNat ee.source.val).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32)) (⟨0⟩ : UInt256))) + (memLoad (UInt256.ofNat 96) ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.ofNat ee.source.val).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32))) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.ofNat ee.source.val).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32)) (⟨0⟩ : UInt256)))) ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 330) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 1403) (vyperVault_block_330_taken_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (R := R)) (vyperVault_block_330_taken_memory (ee := ee) (mem := mem) (x0 := x0)) (M (M (M (M (M aw (UInt256.ofNat 96) (⟨32⟩ : UInt256)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 64)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) rdata σ k' C' := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.VyperVault.Bytecode.decodes_code suffix (t := 292) rfl).drop 28 330 rfl
  have r1 := r0.swap1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 96) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := RD.genMstore r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 1) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.caller d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 32) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := RD.genMstore r7 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push0 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := RD.genMstore r9 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (UInt256.ofNat 64) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.push0 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := RD.genKeccak256 r12 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup1 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  obtain ⟨_, _, r15⟩ := RD.sload r14 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push1 (UInt256.ofNat 96) d15.head (by evm_ov)
  have d16 := d15.next 2 rfl
  have r17 := RD.genMload r16 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.dup1 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.dup3 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.add d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.dup3 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.dup2 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.lt d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.push2 (UInt256.ofNat 1403) d23.head (by evm_ov)
  have d24 := d23.next 3 rfl
  have r25 := r24.jumpiT d24.head hcond (EquiVM.Tests.Pipeline.VyperVault.Bytecode.jumpdest_code suffix (t := 1403) rfl rfl) (by evm_ov)
  exact ⟨_, _, r25⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperVault_block_330_taken_packed {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.lt ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.ofNat ee.source.val).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32)) (⟨0⟩ : UInt256))) + (memLoad (UInt256.ofNat 96) ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.ofNat ee.source.val).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32))) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.ofNat ee.source.val).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32)) (⟨0⟩ : UInt256)))) ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 330) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 1403) (vyperVault_block_330_taken_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (R := R)) (vyperVault_block_330_taken_memory (ee := ee) (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := vyperVault_block_330_taken hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vyperVault_block_330_fallthrough`. -/
def vyperVault_block_330_fallthrough_stack {ee : ExecutionEnv} {mem : ByteArray} {σ : AccountMap} {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  (((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.ofNat ee.source.val).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32)) (⟨0⟩ : UInt256))) + (memLoad (UInt256.ofNat 96) ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.ofNat ee.source.val).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32))) :: (memLoad (UInt256.ofNat 96) ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.ofNat ee.source.val).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32)) :: (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.ofNat ee.source.val).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32)) (⟨0⟩ : UInt256))) :: (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.ofNat ee.source.val).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32)) :: R)

/-- Final memory for bytecode block summary `vyperVault_block_330_fallthrough`. -/
def vyperVault_block_330_fallthrough_memory {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.ofNat ee.source.val).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 330. -/
theorem vyperVault_block_330_fallthrough {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.lt ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.ofNat ee.source.val).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32)) (⟨0⟩ : UInt256))) + (memLoad (UInt256.ofNat 96) ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.ofNat ee.source.val).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32))) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.ofNat ee.source.val).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32)) (⟨0⟩ : UInt256)))) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 330) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 362) (vyperVault_block_330_fallthrough_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (R := R)) (vyperVault_block_330_fallthrough_memory (ee := ee) (mem := mem) (x0 := x0)) (M (M (M (M (M aw (UInt256.ofNat 96) (⟨32⟩ : UInt256)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 64)) (UInt256.ofNat 96) (⟨32⟩ : UInt256)) rdata σ k' C' := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.VyperVault.Bytecode.decodes_code suffix (t := 292) rfl).drop 28 330 rfl
  have r1 := r0.swap1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 96) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := RD.genMstore r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 1) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.caller d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 32) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := RD.genMstore r7 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push0 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := RD.genMstore r9 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (UInt256.ofNat 64) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.push0 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := RD.genKeccak256 r12 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup1 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  obtain ⟨_, _, r15⟩ := RD.sload r14 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push1 (UInt256.ofNat 96) d15.head (by evm_ov)
  have d16 := d15.next 2 rfl
  have r17 := RD.genMload r16 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.dup1 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.dup3 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.add d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.dup3 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.dup2 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.lt d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.push2 (UInt256.ofNat 1403) d23.head (by evm_ov)
  have d24 := d23.next 3 rfl
  have r25 := r24.jumpiNT d24.head hcond (by evm_ov)
  exact ⟨_, _, r25⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperVault_block_330_fallthrough_packed {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.lt ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.ofNat ee.source.val).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32)) (⟨0⟩ : UInt256))) + (memLoad (UInt256.ofNat 96) ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.ofNat ee.source.val).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32))) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.ofNat ee.source.val).toByteArray.write 0 (x0.toByteArray.write 0 mem (UInt256.ofNat 96).toNat 32) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32)) (⟨0⟩ : UInt256)))) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 330) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 362) (vyperVault_block_330_fallthrough_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (R := R)) (vyperVault_block_330_fallthrough_memory (ee := ee) (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := vyperVault_block_330_fallthrough hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vyperVault_block_362_taken`. -/
def vyperVault_block_362_taken_stack {ee : ExecutionEnv} {mem : ByteArray} {σ : AccountMap} {x0 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((((sstoreAccountMap ee.codeOwner σ x3 x0).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256))) + (memLoad (UInt256.ofNat 96) mem)) :: (memLoad (UInt256.ofNat 96) mem) :: ((sstoreAccountMap ee.codeOwner σ x3 x0).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 362. -/
theorem vyperVault_block_362_taken {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hperm : ee.perm = true)
    (hcond : (UInt256.lt (((sstoreAccountMap ee.codeOwner σ x3 x0).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256))) + (memLoad (UInt256.ofNat 96) mem)) ((sstoreAccountMap ee.codeOwner σ x3 x0).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256)))) ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 362) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 1403) (vyperVault_block_362_taken_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x3 := x3) (R := R)) mem (M aw (UInt256.ofNat 96) (⟨32⟩ : UInt256)) rdata (sstoreAccountMap ee.codeOwner σ x3 x0) k' C' := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.VyperVault.Bytecode.decodes_code suffix (t := 292) rfl).drop 53 362 rfl
  have r1 := r0.swap1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  obtain ⟨_, _, r6⟩ := RD.sstore r5 hperm d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.pop d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (UInt256.ofNat 2) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  obtain ⟨_, _, r9⟩ := RD.sload r8 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (UInt256.ofNat 96) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := RD.genMload r10 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup1 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.dup3 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.add d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup3 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.dup2 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.lt d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.push2 (UInt256.ofNat 1403) d17.head (by evm_ov)
  have d18 := d17.next 3 rfl
  have r19 := r18.jumpiT d18.head hcond (EquiVM.Tests.Pipeline.VyperVault.Bytecode.jumpdest_code suffix (t := 1403) rfl rfl) (by evm_ov)
  exact ⟨_, _, r19⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperVault_block_362_taken_packed {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hperm : ee.perm = true)
    (hcond : (UInt256.lt (((sstoreAccountMap ee.codeOwner σ x3 x0).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256))) + (memLoad (UInt256.ofNat 96) mem)) ((sstoreAccountMap ee.codeOwner σ x3 x0).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256)))) ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 362) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 1403) (vyperVault_block_362_taken_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x3 := x3) (R := R)) mem aw' rdata (sstoreAccountMap ee.codeOwner σ x3 x0) k' C' := by
  obtain ⟨k0, C0, h0⟩ := vyperVault_block_362_taken hstack hperm hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vyperVault_block_362_fallthrough`. -/
def vyperVault_block_362_fallthrough_stack {ee : ExecutionEnv} {mem : ByteArray} {σ : AccountMap} {x0 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((((sstoreAccountMap ee.codeOwner σ x3 x0).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256))) + (memLoad (UInt256.ofNat 96) mem)) :: (memLoad (UInt256.ofNat 96) mem) :: ((sstoreAccountMap ee.codeOwner σ x3 x0).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 362. -/
theorem vyperVault_block_362_fallthrough {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hperm : ee.perm = true)
    (hcond : (UInt256.lt (((sstoreAccountMap ee.codeOwner σ x3 x0).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256))) + (memLoad (UInt256.ofNat 96) mem)) ((sstoreAccountMap ee.codeOwner σ x3 x0).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256)))) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 362) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 385) (vyperVault_block_362_fallthrough_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x3 := x3) (R := R)) mem (M aw (UInt256.ofNat 96) (⟨32⟩ : UInt256)) rdata (sstoreAccountMap ee.codeOwner σ x3 x0) k' C' := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.VyperVault.Bytecode.decodes_code suffix (t := 292) rfl).drop 53 362 rfl
  have r1 := r0.swap1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  obtain ⟨_, _, r6⟩ := RD.sstore r5 hperm d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.pop d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (UInt256.ofNat 2) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  obtain ⟨_, _, r9⟩ := RD.sload r8 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (UInt256.ofNat 96) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := RD.genMload r10 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup1 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.dup3 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.add d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup3 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.dup2 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.lt d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.push2 (UInt256.ofNat 1403) d17.head (by evm_ov)
  have d18 := d17.next 3 rfl
  have r19 := r18.jumpiNT d18.head hcond (by evm_ov)
  exact ⟨_, _, r19⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperVault_block_362_fallthrough_packed {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hperm : ee.perm = true)
    (hcond : (UInt256.lt (((sstoreAccountMap ee.codeOwner σ x3 x0).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256))) + (memLoad (UInt256.ofNat 96) mem)) ((sstoreAccountMap ee.codeOwner σ x3 x0).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256)))) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 362) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 385) (vyperVault_block_362_fallthrough_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x3 := x3) (R := R)) mem aw' rdata (sstoreAccountMap ee.codeOwner σ x3 x0) k' C' := by
  obtain ⟨k0, C0, h0⟩ := vyperVault_block_362_fallthrough hstack hperm hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vyperVault_block_385_taken`. -/
def vyperVault_block_385_taken_stack {ee : ExecutionEnv} {mem : ByteArray} {σ : AccountMap} {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((((sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 2) x0).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256))) + (memLoad (UInt256.ofNat 64) mem)) :: (memLoad (UInt256.ofNat 64) mem) :: ((sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 2) x0).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 385. -/
theorem vyperVault_block_385_taken {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hperm : ee.perm = true)
    (hcond : (UInt256.lt (((sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 2) x0).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256))) + (memLoad (UInt256.ofNat 64) mem)) ((sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 2) x0).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256)))) ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 385) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 1403) (vyperVault_block_385_taken_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (R := R)) mem (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata (sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 2) x0) k' C' := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.VyperVault.Bytecode.decodes_code suffix (t := 292) rfl).drop 72 385 rfl
  have r1 := r0.swap1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 2) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  obtain ⟨_, _, r6⟩ := RD.sstore r5 hperm d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 3) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  obtain ⟨_, _, r8⟩ := RD.sload r7 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 64) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := RD.genMload r9 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.dup1 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup3 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.add d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup3 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup2 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.lt d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push2 (UInt256.ofNat 1403) d16.head (by evm_ov)
  have d17 := d16.next 3 rfl
  have r18 := r17.jumpiT d17.head hcond (EquiVM.Tests.Pipeline.VyperVault.Bytecode.jumpdest_code suffix (t := 1403) rfl rfl) (by evm_ov)
  exact ⟨_, _, r18⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vyperVault_block_385_taken_packed {suffix : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hperm : ee.perm = true)
    (hcond : (UInt256.lt (((sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 2) x0).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256))) + (memLoad (UInt256.ofNat 64) mem)) ((sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 2) x0).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256)))) ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 385) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.VyperVault.vyperVaultBytecode ++ suffix) ee g s0 (UInt256.ofNat 1403) (vyperVault_block_385_taken_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (R := R)) mem aw' rdata (sstoreAccountMap ee.codeOwner σ (UInt256.ofNat 2) x0) k' C' := by
  obtain ⟨k0, C0, h0⟩ := vyperVault_block_385_taken hstack hperm hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

end vyperVaultBlocks
