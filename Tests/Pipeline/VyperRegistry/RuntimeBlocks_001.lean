import Reasoning.Reach
import Tests.Pipeline.VyperRegistry.Bytecode

variable {fork : Ethereum.Fork} {logs : Ethereum.LogSeries}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace registryBlocks

set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `registry_block_0`. -/
def registry_block_0_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) (UInt256.ofNat 224)) :: R)

/-- Final memory for bytecode block summary `registry_block_0`. -/
def registry_block_0_memory {ee : ExecutionEnv} {mem : ByteArray} : ByteArray :=
  (Tests.Pipeline.VyperRegistry.registryBytecode.write ((UInt256.ofNat 1665) + (UInt256.shiftLeft (UInt256.mod (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) (UInt256.ofNat 224)) (UInt256.ofNat 10)) (UInt256.ofNat 1))).toNat mem (UInt256.ofNat 30).toNat (UInt256.ofNat 2).toNat)

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem registry_block_0 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J Tests.Pipeline.VyperRegistry.registryBytecode 0).contains (memLoad (⟨0⟩ : UInt256) (Tests.Pipeline.VyperRegistry.registryBytecode.write ((UInt256.ofNat 1665) + (UInt256.shiftLeft (UInt256.mod (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) (UInt256.ofNat 224)) (UInt256.ofNat 10)) (UInt256.ofNat 1))).toNat mem (UInt256.ofNat 30).toNat (UInt256.ofNat 2).toNat)) = true)
    (h : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C logs)
    : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (memLoad (⟨0⟩ : UInt256) (Tests.Pipeline.VyperRegistry.registryBytecode.write ((UInt256.ofNat 1665) + (UInt256.shiftLeft (UInt256.mod (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) (UInt256.ofNat 224)) (UInt256.ofNat 10)) (UInt256.ofNat 1))).toNat mem (UInt256.ofNat 30).toNat (UInt256.ofNat 2).toNat)) (registry_block_0_stack (ee := ee) (R := R)) (registry_block_0_memory (ee := ee) (mem := mem)) (M (M aw (UInt256.ofNat 30) (UInt256.ofNat 2)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) rdata σ (k + 17) (C + ((53) + (memExpansionCost aw (UInt256.ofNat 30) (UInt256.ofNat 2)) + (3 + 3 * (((UInt256.ofNat 2).toNat + 31) / 32)) + (memExpansionCost (M aw (UInt256.ofNat 30) (UInt256.ofNat 2)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)))) logs := by
  let r0 := h
  have d0 := Tests.Pipeline.VyperRegistry.Bytecode.decodes_code (t := 0) rfl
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
  have r6 := r5.push1 (UInt256.ofNat 10) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.dup3 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.mod d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 1) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.shl d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push2 (UInt256.ofNat 1665) d10.head (by evm_ov)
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
theorem registry_block_0_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J Tests.Pipeline.VyperRegistry.registryBytecode 0).contains (memLoad (⟨0⟩ : UInt256) (Tests.Pipeline.VyperRegistry.registryBytecode.write ((UInt256.ofNat 1665) + (UInt256.shiftLeft (UInt256.mod (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) (UInt256.ofNat 224)) (UInt256.ofNat 10)) (UInt256.ofNat 1))).toNat mem (UInt256.ofNat 30).toNat (UInt256.ofNat 2).toNat)) = true)
    (h : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (memLoad (⟨0⟩ : UInt256) (Tests.Pipeline.VyperRegistry.registryBytecode.write ((UInt256.ofNat 1665) + (UInt256.shiftLeft (UInt256.mod (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) (UInt256.ofNat 224)) (UInt256.ofNat 10)) (UInt256.ofNat 1))).toNat mem (UInt256.ofNat 30).toNat (UInt256.ofNat 2).toNat)) (registry_block_0_stack (ee := ee) (R := R)) (registry_block_0_memory (ee := ee) (mem := mem)) aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (registry_block_0 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 24. -/
theorem registry_block_24_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 4030008324)) ≠ (UInt256.ofNat 0))
    (h : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 24) (x0 :: R) mem aw rdata σ k C logs)
    : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 256) (x0 :: R) mem aw rdata σ (k + 6) (C + ((23))) logs := by
  let r0 := h
  have d0 := Tests.Pipeline.VyperRegistry.Bytecode.decodes_code (t := 24) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 4030008324) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.xor d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 256) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (Tests.Pipeline.VyperRegistry.Bytecode.jumpdest_code (t := 256) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem registry_block_24_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 4030008324)) ≠ (UInt256.ofNat 0))
    (h : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 24) (x0 :: R) mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 256) (x0 :: R) mem aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (registry_block_24_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 24. -/
theorem registry_block_24_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 4030008324)) = (UInt256.ofNat 0))
    (h : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 24) (x0 :: R) mem aw rdata σ k C logs)
    : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 36) (x0 :: R) mem aw rdata σ (k + 6) (C + ((23))) logs := by
  let r0 := h
  have d0 := Tests.Pipeline.VyperRegistry.Bytecode.decodes_code (t := 24) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 4030008324) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.xor d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 256) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem registry_block_24_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 4030008324)) = (UInt256.ofNat 0))
    (h : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 24) (x0 :: R) mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 36) (x0 :: R) mem aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (registry_block_24_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 36. -/
theorem registry_block_36_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.lor ee.weiValue (UInt256.lt (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 36))) ≠ (UInt256.ofNat 0))
    (h : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 36) R mem aw rdata σ k C logs)
    : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 1661) R mem aw rdata σ (k + 7) (C + ((26))) logs := by
  let r0 := h
  have d0 := (Tests.Pipeline.VyperRegistry.Bytecode.decodes_code (t := 24) rfl).drop 6 36 rfl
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
  have r6 := r5.push2 (UInt256.ofNat 1661) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (Tests.Pipeline.VyperRegistry.Bytecode.jumpdest_code (t := 1661) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem registry_block_36_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.lor ee.weiValue (UInt256.lt (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 36))) ≠ (UInt256.ofNat 0))
    (h : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 36) R mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 1661) R mem aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (registry_block_36_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 36. -/
theorem registry_block_36_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.lor ee.weiValue (UInt256.lt (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 36))) = (UInt256.ofNat 0))
    (h : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 36) R mem aw rdata σ k C logs)
    : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 46) R mem aw rdata σ (k + 7) (C + ((26))) logs := by
  let r0 := h
  have d0 := (Tests.Pipeline.VyperRegistry.Bytecode.decodes_code (t := 24) rfl).drop 6 36 rfl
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
  have r6 := r5.push2 (UInt256.ofNat 1661) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem registry_block_36_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.lor ee.weiValue (UInt256.lt (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 36))) = (UInt256.ofNat 0))
    (h : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 36) R mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 46) R mem aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (registry_block_36_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `registry_block_46_taken`. -/
def registry_block_46_taken_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 46. -/
theorem registry_block_46_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)) (UInt256.ofNat 160)) ≠ (UInt256.ofNat 0))
    (h : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 46) R mem aw rdata σ k C logs)
    : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 1661) (registry_block_46_taken_stack (ee := ee) (R := R)) mem aw rdata σ (k + 7) (C + ((28))) logs := by
  let r0 := h
  have d0 := (Tests.Pipeline.VyperRegistry.Bytecode.decodes_code (t := 24) rfl).drop 13 46 rfl
  have r1 := r0.push1 (UInt256.ofNat 4) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.calldataload d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 160) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shr d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 1661) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (Tests.Pipeline.VyperRegistry.Bytecode.jumpdest_code (t := 1661) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem registry_block_46_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)) (UInt256.ofNat 160)) ≠ (UInt256.ofNat 0))
    (h : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 46) R mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 1661) (registry_block_46_taken_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (registry_block_46_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `registry_block_46_fallthrough`. -/
def registry_block_46_fallthrough_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 46. -/
theorem registry_block_46_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)) (UInt256.ofNat 160)) = (UInt256.ofNat 0))
    (h : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 46) R mem aw rdata σ k C logs)
    : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 57) (registry_block_46_fallthrough_stack (ee := ee) (R := R)) mem aw rdata σ (k + 7) (C + ((28))) logs := by
  let r0 := h
  have d0 := (Tests.Pipeline.VyperRegistry.Bytecode.decodes_code (t := 24) rfl).drop 13 46 rfl
  have r1 := r0.push1 (UInt256.ofNat 4) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.calldataload d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 160) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shr d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 1661) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem registry_block_46_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)) (UInt256.ofNat 160)) = (UInt256.ofNat 0))
    (h : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 46) R mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 57) (registry_block_46_fallthrough_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (registry_block_46_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `registry_block_57`. -/
def registry_block_57_stack {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 68) :: R)

/-- Final memory for bytecode block summary `registry_block_57`. -/
def registry_block_57_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (UInt256.ofNat 256).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 57. -/
theorem registry_block_57 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 57) (x0 :: R) mem aw rdata σ k C logs)
    : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 1537) (registry_block_57_stack (R := R)) (registry_block_57_memory (mem := mem) (x0 := x0)) (M aw (UInt256.ofNat 256) (⟨32⟩ : UInt256)) rdata σ (k + 5) (C + ((20) + (memExpansionCost aw (UInt256.ofNat 256) (⟨32⟩ : UInt256)))) logs := by
  let r0 := h
  have d0 := (Tests.Pipeline.VyperRegistry.Bytecode.decodes_code (t := 24) rfl).drop 20 57 rfl
  have r1 := r0.push2 (UInt256.ofNat 256) d0.head (by evm_ov)
  have d1 := d0.next 3 rfl
  have r2 := RD.genMstore r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 68) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.push2 (UInt256.ofNat 1537) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jump d4.head (Tests.Pipeline.VyperRegistry.Bytecode.jumpdest_code (t := 1537) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem registry_block_57_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 57) (x0 :: R) mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 1537) (registry_block_57_stack (R := R)) (registry_block_57_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (registry_block_57 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 68. -/
theorem registry_block_68_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (memLoad (UInt256.ofNat 256) mem) ≠ (UInt256.ofNat 0))
    (h : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 68) R mem aw rdata σ k C logs)
    : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 196) R mem (M aw (UInt256.ofNat 256) (⟨32⟩ : UInt256)) rdata σ (k + 5) (C + ((20) + (memExpansionCost aw (UInt256.ofNat 256) (⟨32⟩ : UInt256)))) logs := by
  let r0 := h
  have d0 := Tests.Pipeline.VyperRegistry.Bytecode.decodes_code (t := 68) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 256) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 196) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Tests.Pipeline.VyperRegistry.Bytecode.jumpdest_code (t := 196) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem registry_block_68_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (memLoad (UInt256.ofNat 256) mem) ≠ (UInt256.ofNat 0))
    (h : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 68) R mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 196) R mem aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (registry_block_68_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 68. -/
theorem registry_block_68_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (memLoad (UInt256.ofNat 256) mem) = (UInt256.ofNat 0))
    (h : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 68) R mem aw rdata σ k C logs)
    : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 77) R mem (M aw (UInt256.ofNat 256) (⟨32⟩ : UInt256)) rdata σ (k + 5) (C + ((20) + (memExpansionCost aw (UInt256.ofNat 256) (⟨32⟩ : UInt256)))) logs := by
  let r0 := h
  have d0 := Tests.Pipeline.VyperRegistry.Bytecode.decodes_code (t := 68) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 256) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 196) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem registry_block_68_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (memLoad (UInt256.ofNat 256) mem) = (UInt256.ofNat 0))
    (h : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 68) R mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 77) R mem aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (registry_block_68_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 77. -/
theorem registry_block_77 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 77) R mem aw rdata σ k C logs)
    : RDrev fork Tests.Pipeline.VyperRegistry.registryBytecode g s0 := by
  let r0 := h
  have d0 := (Tests.Pipeline.VyperRegistry.Bytecode.decodes_code (t := 68) rfl).drop 5 77 rfl
  have r1 := r0.push1 (UInt256.ofNat 32) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.dup1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 384) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := RD.genMstore r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 10) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push2 (UInt256.ofNat 288) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := RD.genMstore r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.pushConst (UInt256.ofNat 55361408875754578380281628340133636745845274621303892621060549417795237969920) (width := 32) (op := .PUSH32) (by decide) d7.head (by evm_ov)
  have d8 := d7.next (Nat.succ 32) rfl
  have r9 := r8.push2 (UInt256.ofNat 320) d8.head (by evm_ov)
  have d9 := d8.next 3 rfl
  have r10 := RD.genMstore r9 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push2 (UInt256.ofNat 288) d10.head (by evm_ov)
  have d11 := d10.next 3 rfl
  have r12 := r11.dup2 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push2 (UInt256.ofNat 384) d12.head (by evm_ov)
  have d13 := d12.next 3 rfl
  have r14 := r13.add d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push1 (UInt256.ofNat 42) d14.head (by evm_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.dup3 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.dup3 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := RD.genMcopy r17 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.dup1 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := RD.genMload r19 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.dup1 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.push1 (UInt256.ofNat 32) d21.head (by evm_ov)
  have d22 := d21.next 2 rfl
  have r23 := r22.dup4 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.add d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.add d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.push1 (UInt256.ofNat 31) d25.head (by evm_ov)
  have d26 := d25.next 2 rfl
  have r27 := r26.dup3 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.push0 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.sub d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.and d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.calldatasize d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.dup3 d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := RD.genCalldatacopy r32 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.pop d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.pop d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.push1 (UInt256.ofNat 31) d35.head (by evm_ov)
  have d36 := d35.next 2 rfl
  have r37 := r36.not d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.push1 (UInt256.ofNat 31) d37.head (by evm_ov)
  have d38 := d37.next 2 rfl
  have r39 := r38.dup3 d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := RD.genMload r39 d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.push1 (UInt256.ofNat 32) d40.head (by evm_ov)
  have d41 := d40.next 2 rfl
  have r42 := r41.add d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.add d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.and d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.swap1 d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := r45.pop d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.swap1 d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := r47.pop d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  have r49 := r48.dup2 d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := r49.add d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := r50.swap1 d50.head (by evm_ov)
  have d51 := d50.next 1 rfl
  have r52 := r51.pop d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := r52.push4 (UInt256.ofNat 147028384) d52.head (by evm_ov)
  have d53 := d52.next 5 rfl
  have r54 := r53.push2 (UInt256.ofNat 352) d53.head (by evm_ov)
  have d54 := d53.next 3 rfl
  have r55 := RD.genMstore r54 d54.head (by evm_ov)
  have d55 := d54.next 1 rfl
  have r56 := r55.dup1 d55.head (by evm_ov)
  have d56 := d55.next 1 rfl
  have r57 := r56.push1 (UInt256.ofNat 4) d56.head (by evm_ov)
  have d57 := d56.next 2 rfl
  have r58 := r57.add d57.head (by evm_ov)
  have d58 := d57.next 1 rfl
  have r59 := r58.push2 (UInt256.ofNat 380) d58.head (by evm_ov)
  have d59 := d58.next 3 rfl
  exact RD.genRev r59 d59.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 196. -/
theorem registry_block_196 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 196) R mem aw rdata σ k C logs)
    : RDret fork Tests.Pipeline.VyperRegistry.registryBytecode g s0 (sstoreAccountMap ee.codeOwner σ (⟨0⟩ : UInt256) (memLoad (UInt256.ofNat 256) ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256))).toByteArray.write 0 mem (UInt256.ofNat 288).toNat 32))) ByteArray.empty (logs.push (logEntry ee #[(UInt256.ofNat 63267312222310607310220992301550539520881909915348243260808268974908359596000), (memLoad (UInt256.ofNat 288) ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256))).toByteArray.write 0 mem (UInt256.ofNat 288).toNat 32)), (memLoad (UInt256.ofNat 256) ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256))).toByteArray.write 0 mem (UInt256.ofNat 288).toNat 32))] ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256))).toByteArray.write 0 mem (UInt256.ofNat 288).toNat 32) (UInt256.ofNat 320) (⟨0⟩ : UInt256))) := by
  let r0 := h
  have d0 := Tests.Pipeline.VyperRegistry.Bytecode.decodes_code (t := 196) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  obtain ⟨_, _, r3⟩ := RD.sload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 288) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := RD.genMstore r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 256) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := RD.genMload r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push0 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  obtain ⟨_, _, r9⟩ := RD.sstore r8 hperm d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (UInt256.ofNat 256) d9.head (by evm_ov)
  have d10 := d9.next 3 rfl
  have r11 := RD.genMload r10 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push2 (UInt256.ofNat 288) d11.head (by evm_ov)
  have d12 := d11.next 3 rfl
  have r13 := RD.genMload r12 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.pushConst (UInt256.ofNat 63267312222310607310220992301550539520881909915348243260808268974908359596000) (width := 32) (op := .PUSH32) (by decide) d13.head (by evm_ov)
  have d14 := d13.next (Nat.succ 32) rfl
  have r15 := r14.push0 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push2 (UInt256.ofNat 320) d15.head (by evm_ov)
  have d16 := d15.next 3 rfl
  have r17 := RD.genLog3 r16 d16.head hperm (by evm_ov)
  have d17 := d16.next 1 rfl
  exact r17.stop d17.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 256. -/
theorem registry_block_256_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 665025254)) ≠ (UInt256.ofNat 0))
    (h : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 256) (x0 :: R) mem aw rdata σ k C logs)
    : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 1533) (x0 :: R) mem aw rdata σ (k + 6) (C + ((23))) logs := by
  let r0 := h
  have d0 := Tests.Pipeline.VyperRegistry.Bytecode.decodes_code (t := 256) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 665025254) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.xor d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 1533) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (Tests.Pipeline.VyperRegistry.Bytecode.jumpdest_code (t := 1533) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem registry_block_256_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 665025254)) ≠ (UInt256.ofNat 0))
    (h : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 256) (x0 :: R) mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 1533) (x0 :: R) mem aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (registry_block_256_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 256. -/
theorem registry_block_256_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 665025254)) = (UInt256.ofNat 0))
    (h : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 256) (x0 :: R) mem aw rdata σ k C logs)
    : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 268) (x0 :: R) mem aw rdata σ (k + 6) (C + ((23))) logs := by
  let r0 := h
  have d0 := Tests.Pipeline.VyperRegistry.Bytecode.decodes_code (t := 256) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 665025254) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.xor d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 1533) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem registry_block_256_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 665025254)) = (UInt256.ofNat 0))
    (h : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 256) (x0 :: R) mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 268) (x0 :: R) mem aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (registry_block_256_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 268. -/
theorem registry_block_268_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue ≠ (UInt256.ofNat 0))
    (h : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 268) R mem aw rdata σ k C logs)
    : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 1661) R mem aw rdata σ (k + 3) (C + ((15))) logs := by
  let r0 := h
  have d0 := (Tests.Pipeline.VyperRegistry.Bytecode.decodes_code (t := 256) rfl).drop 6 268 rfl
  have r1 := r0.callvalue d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 1661) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiT d2.head hcond (Tests.Pipeline.VyperRegistry.Bytecode.jumpdest_code (t := 1661) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem registry_block_268_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue ≠ (UInt256.ofNat 0))
    (h : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 268) R mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 1661) R mem aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (registry_block_268_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 268. -/
theorem registry_block_268_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue = (UInt256.ofNat 0))
    (h : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 268) R mem aw rdata σ k C logs)
    : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 273) R mem aw rdata σ (k + 3) (C + ((15))) logs := by
  let r0 := h
  have d0 := (Tests.Pipeline.VyperRegistry.Bytecode.decodes_code (t := 256) rfl).drop 6 268 rfl
  have r1 := r0.callvalue d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 1661) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiNT d2.head hcond (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem registry_block_268_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue = (UInt256.ofNat 0))
    (h : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 268) R mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 273) R mem aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (registry_block_268_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `registry_block_273_taken`. -/
def registry_block_273_taken_stack {ee : ExecutionEnv} {σ : AccountMap} {R : List UInt256} : List UInt256 :=
  ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256))) :: (⟨0⟩ : UInt256) :: R)

/-- Final memory for bytecode block summary `registry_block_273_taken`. -/
def registry_block_273_taken_memory {mem : ByteArray} : ByteArray :=
  ((⟨0⟩ : UInt256).toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 273. -/
theorem registry_block_273_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.gt (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256))) (UInt256.ofNat 16)) ≠ (UInt256.ofNat 0))
    (h : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 273) R mem aw rdata σ k C logs)
    : ∃ (k' C' : ℕ), RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 1661) (registry_block_273_taken_stack (ee := ee) (σ := σ) (R := R)) (registry_block_273_taken_memory (mem := mem)) (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata σ k' C' logs := by
  let r0 := h
  have d0 := (Tests.Pipeline.VyperRegistry.Bytecode.decodes_code (t := 256) rfl).drop 9 273 rfl
  have r1 := r0.push0 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push0 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 2) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  obtain ⟨_, _, r6⟩ := RD.sload r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 16) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.dup2 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.gt d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (UInt256.ofNat 1661) d9.head (by evm_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jumpiT d10.head hcond (Tests.Pipeline.VyperRegistry.Bytecode.jumpdest_code (t := 1661) rfl rfl) (by evm_ov)
  exact ⟨_, _, r11⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem registry_block_273_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.gt (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256))) (UInt256.ofNat 16)) ≠ (UInt256.ofNat 0))
    (h : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 273) R mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 1661) (registry_block_273_taken_stack (ee := ee) (σ := σ) (R := R)) (registry_block_273_taken_memory (mem := mem)) aw' rdata σ k' C' logs := by
  obtain ⟨k0, C0, h0⟩ := registry_block_273_taken hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `registry_block_273_fallthrough`. -/
def registry_block_273_fallthrough_stack {ee : ExecutionEnv} {σ : AccountMap} {R : List UInt256} : List UInt256 :=
  ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256))) :: (⟨0⟩ : UInt256) :: R)

/-- Final memory for bytecode block summary `registry_block_273_fallthrough`. -/
def registry_block_273_fallthrough_memory {mem : ByteArray} : ByteArray :=
  ((⟨0⟩ : UInt256).toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 273. -/
theorem registry_block_273_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.gt (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256))) (UInt256.ofNat 16)) = (UInt256.ofNat 0))
    (h : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 273) R mem aw rdata σ k C logs)
    : ∃ (k' C' : ℕ), RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 289) (registry_block_273_fallthrough_stack (ee := ee) (σ := σ) (R := R)) (registry_block_273_fallthrough_memory (mem := mem)) (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata σ k' C' logs := by
  let r0 := h
  have d0 := (Tests.Pipeline.VyperRegistry.Bytecode.decodes_code (t := 256) rfl).drop 9 273 rfl
  have r1 := r0.push0 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push0 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 2) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  obtain ⟨_, _, r6⟩ := RD.sload r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 16) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.dup2 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.gt d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (UInt256.ofNat 1661) d9.head (by evm_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jumpiNT d10.head hcond (by evm_ov)
  exact ⟨_, _, r11⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem registry_block_273_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.gt (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256))) (UInt256.ofNat 16)) = (UInt256.ofNat 0))
    (h : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 273) R mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 289) (registry_block_273_fallthrough_stack (ee := ee) (σ := σ) (R := R)) (registry_block_273_fallthrough_memory (mem := mem)) aw' rdata σ k' C' logs := by
  obtain ⟨k0, C0, h0⟩ := registry_block_273_fallthrough hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 289. -/
theorem registry_block_289_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero x0) ≠ (UInt256.ofNat 0))
    (h : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 289) (x0 :: R) mem aw rdata σ k C logs)
    : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 383) (x0 :: R) mem aw rdata σ (k + 4) (C + ((19))) logs := by
  let r0 := h
  have d0 := (Tests.Pipeline.VyperRegistry.Bytecode.decodes_code (t := 256) rfl).drop 20 289 rfl
  have r1 := r0.dup1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.iszero d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 383) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.jumpiT d3.head hcond (Tests.Pipeline.VyperRegistry.Bytecode.jumpdest_code (t := 383) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r4 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem registry_block_289_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero x0) ≠ (UInt256.ofNat 0))
    (h : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 289) (x0 :: R) mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 383) (x0 :: R) mem aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (registry_block_289_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 289. -/
theorem registry_block_289_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero x0) = (UInt256.ofNat 0))
    (h : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 289) (x0 :: R) mem aw rdata σ k C logs)
    : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 295) (x0 :: R) mem aw rdata σ (k + 4) (C + ((19))) logs := by
  let r0 := h
  have d0 := (Tests.Pipeline.VyperRegistry.Bytecode.decodes_code (t := 256) rfl).drop 20 289 rfl
  have r1 := r0.dup1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.iszero d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 383) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.jumpiNT d3.head hcond (by evm_ov)
  exact RD.normalizeCounters r4 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem registry_block_289_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero x0) = (UInt256.ofNat 0))
    (h : RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 289) (x0 :: R) mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Tests.Pipeline.VyperRegistry.registryBytecode ee g s0 (UInt256.ofNat 295) (x0 :: R) mem aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (registry_block_289_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

end registryBlocks
