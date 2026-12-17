import Reasoning.Reach
import Reasoning.Initcode
import EquiVM.Examples.VyperImmutable.CreationBytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace immutableCreationBlocks

set_option maxRecDepth 10000

private abbrev j := Reasoning.Theory.D_J_contains_append_left EquiVM.Examples.VyperImmutable.immutableCreationBytecode

/-- Automatically generated RD summary for bytecode block at pc 176. -/
theorem immutableCreation_block_176_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 1597203657)) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Examples.VyperImmutable.immutableCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 176) (x0 :: R) mem aw rdata σ k C)
    : RD fork (EquiVM.Examples.VyperImmutable.immutableCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 188) (x0 :: R) mem aw rdata σ (k + 6) (C + ((23))) := by
  let r0 := h
  have d0 := EquiVM.Examples.VyperImmutable.CreationBytecode.decodes_code tail (t := 176) rfl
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
theorem immutableCreation_block_176_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.xor x0 (UInt256.ofNat 1597203657)) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Examples.VyperImmutable.immutableCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 176) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Examples.VyperImmutable.immutableCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 188) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (immutableCreation_block_176_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 188. -/
theorem immutableCreation_block_188_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.lor ee.weiValue (UInt256.lt (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 36))) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J EquiVM.Examples.VyperImmutable.immutableCreationBytecode 0).contains (UInt256.ofNat 131) = true)
    (h : RD fork (EquiVM.Examples.VyperImmutable.immutableCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 188) R mem aw rdata σ k C)
    : RD fork (EquiVM.Examples.VyperImmutable.immutableCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 131) R mem aw rdata σ (k + 7) (C + ((26))) := by
  let r0 := h
  have d0 := (EquiVM.Examples.VyperImmutable.CreationBytecode.decodes_code tail (t := 176) rfl).drop 6 188 rfl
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
  have r7 := r6.jumpiT d6.head hcond (j tail (UInt256.ofNat 131) hvalid) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem immutableCreation_block_188_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.lor ee.weiValue (UInt256.lt (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 36))) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J EquiVM.Examples.VyperImmutable.immutableCreationBytecode 0).contains (UInt256.ofNat 131) = true)
    (h : RD fork (EquiVM.Examples.VyperImmutable.immutableCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 188) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Examples.VyperImmutable.immutableCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 131) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (immutableCreation_block_188_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 188. -/
theorem immutableCreation_block_188_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.lor ee.weiValue (UInt256.lt (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 36))) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Examples.VyperImmutable.immutableCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 188) R mem aw rdata σ k C)
    : RD fork (EquiVM.Examples.VyperImmutable.immutableCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 198) R mem aw rdata σ (k + 7) (C + ((26))) := by
  let r0 := h
  have d0 := (EquiVM.Examples.VyperImmutable.CreationBytecode.decodes_code tail (t := 176) rfl).drop 6 188 rfl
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
theorem immutableCreation_block_188_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.lor ee.weiValue (UInt256.lt (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 36))) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Examples.VyperImmutable.immutableCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 188) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Examples.VyperImmutable.immutableCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 198) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (immutableCreation_block_188_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 198. -/
theorem immutableCreation_block_198 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (EquiVM.Examples.VyperImmutable.immutableCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 198) R mem aw rdata σ k C)
    : RDret fork (EquiVM.Examples.VyperImmutable.immutableCreationBytecode ++ tail) g s0 σ (((UInt256.eq (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)) (memLoad (⟨0⟩ : UInt256) ((EquiVM.Examples.VyperImmutable.immutableCreationBytecode ++ tail).write (UInt256.ofNat 175).toNat mem (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat))).toByteArray.write 0 ((EquiVM.Examples.VyperImmutable.immutableCreationBytecode ++ tail).write (UInt256.ofNat 175).toNat mem (⟨0⟩ : UInt256).toNat (UInt256.ofNat 32).toNat) (UInt256.ofNat 64).toNat 32).readWithPadding (UInt256.ofNat 64).toNat (UInt256.ofNat 32).toNat) := by
  let r0 := h
  have d0 := (EquiVM.Examples.VyperImmutable.CreationBytecode.decodes_code tail (t := 176) rfl).drop 13 198 rfl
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
  exact RD.genRet r13 d13.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 219. -/
theorem immutableCreation_block_219 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (EquiVM.Examples.VyperImmutable.immutableCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 219) R mem aw rdata σ k C)
    : RDrev fork (EquiVM.Examples.VyperImmutable.immutableCreationBytecode ++ tail) g s0 := by
  let r0 := h
  have d0 := EquiVM.Examples.VyperImmutable.CreationBytecode.decodes_code tail (t := 219) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  exact RD.genRev r3 d3.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 223. -/
theorem immutableCreation_block_223 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (EquiVM.Examples.VyperImmutable.immutableCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 223) R mem aw rdata σ k C)
    : RDrev fork (EquiVM.Examples.VyperImmutable.immutableCreationBytecode ++ tail) g s0 := by
  let r0 := h
  have d0 := (EquiVM.Examples.VyperImmutable.CreationBytecode.decodes_last tail).drop 0 223 rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  exact RD.genRev r3 d3.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 227. -/
theorem immutableCreation_block_227 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 0 ≤ 1024)
    (h : RD fork (EquiVM.Examples.VyperImmutable.immutableCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 227) R mem aw rdata σ k C)
    : RDret fork (EquiVM.Examples.VyperImmutable.immutableCreationBytecode ++ tail) g s0 σ ByteArray.empty := by
  let r0 := h
  have d0 := (EquiVM.Examples.VyperImmutable.CreationBytecode.decodes_last tail).drop 4 227 rfl
  exact r0.stop d0.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 228. -/
theorem immutableCreation_block_228 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (EquiVM.Examples.VyperImmutable.immutableCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 228) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RDret fork (EquiVM.Examples.VyperImmutable.immutableCreationBytecode ++ tail) g s0 σ ByteArray.empty := by
  let r0 := h
  have d0 := (EquiVM.Examples.VyperImmutable.CreationBytecode.decodes_last tail).drop 5 228 rfl
  have r1 := r0.xor d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  exact r1.stop d1.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 230. -/
theorem immutableCreation_block_230 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork (EquiVM.Examples.VyperImmutable.immutableCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 230) (x0 :: R) mem aw rdata σ k C)
    : RDret fork (EquiVM.Examples.VyperImmutable.immutableCreationBytecode ++ tail) g s0 σ ByteArray.empty := by
  let r0 := h
  have d0 := (EquiVM.Examples.VyperImmutable.CreationBytecode.decodes_last tail).drop 7 230 rfl
  obtain ⟨_, _, r1⟩ := RD.sload r0 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  exact r1.stop d1.head (by evm_ov)

/- Unsupported instruction boundary at pc 232: push32 (0x7f). No RD transition is asserted. -/

end immutableCreationBlocks
