import Reasoning.Reach
import Benchmarks.Midnight.Bytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace midnightBlocks

set_option maxRecDepth 10000

/-- Automatically generated RD summary for bytecode block at pc 664. -/
theorem midnight_block_664_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.slt ((UInt256.lnot (UInt256.ofNat 3)) + (UInt256.ofNat ee.calldata.size)) (UInt256.ofNat 32)) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 664) R mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 712) R mem aw rdata σ (k + 8) (C + ((30))) := by
  let r0 := h
  have d0 := (Benchmarks.Midnight.Bytecode.decodes_code (t := 658) rfl).drop 4 664 rfl
  have r1 := r0.push1 (UInt256.ofNat 32) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.calldatasize d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 3) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.not d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.add d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.slt d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 712) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiT d7.head hcond (Benchmarks.Midnight.Bytecode.jumpdest_code (t := 712) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_664_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.slt ((UInt256.lnot (UInt256.ofNat 3)) + (UInt256.ofNat ee.calldata.size)) (UInt256.ofNat 32)) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 664) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 712) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_664_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 664. -/
theorem midnight_block_664_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.slt ((UInt256.lnot (UInt256.ofNat 3)) + (UInt256.ofNat ee.calldata.size)) (UInt256.ofNat 32)) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 664) R mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 676) R mem aw rdata σ (k + 8) (C + ((30))) := by
  let r0 := h
  have d0 := (Benchmarks.Midnight.Bytecode.decodes_code (t := 658) rfl).drop 4 664 rfl
  have r1 := r0.push1 (UInt256.ofNat 32) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.calldatasize d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 3) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.not d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.add d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.slt d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 712) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiNT d7.head hcond (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_664_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.slt ((UInt256.lnot (UInt256.ofNat 3)) + (UInt256.ofNat ee.calldata.size)) (UInt256.ofNat 32)) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 664) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 676) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_664_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 676. -/
theorem midnight_block_676 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 676) R mem aw rdata σ k C)
    : RDret fork Benchmarks.Midnight.midnightBytecode g s0 σ (((UInt256.shiftRight (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((keccakWord (memLoad (UInt256.ofNat 800) ((UInt256.ofNat 1).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)).toByteArray.write 0 mem (memLoad (UInt256.ofNat 800) mem).toNat 32) (UInt256.ofNat 32).toNat 32)) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)).toByteArray.write 0 mem (memLoad (UInt256.ofNat 800) mem).toNat 32) (UInt256.ofNat 32).toNat 32)) + (UInt256.ofNat 1)) (⟨0⟩ : UInt256))) (UInt256.ofNat 128)).toByteArray.write 0 ((UInt256.ofNat 1).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)).toByteArray.write 0 mem (memLoad (UInt256.ofNat 800) mem).toNat 32) (UInt256.ofNat 32).toNat 32) (memLoad (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)).toByteArray.write 0 mem (memLoad (UInt256.ofNat 800) mem).toNat 32) (UInt256.ofNat 32).toNat 32)).toNat 32).readWithPadding (memLoad (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)).toByteArray.write 0 mem (memLoad (UInt256.ofNat 800) mem).toNat 32) (UInt256.ofNat 32).toNat 32)).toNat (UInt256.ofNat 32).toNat) := by
  let r0 := h
  have d0 := (Benchmarks.Midnight.Bytecode.decodes_code (t := 658) rfl).drop 12 676 rfl
  have r1 := r0.push1 (UInt256.ofNat 4) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.calldataload d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 800) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := RD.genMload r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := RD.genMstore r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 1) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.push1 (UInt256.ofNat 32) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := RD.genMstore r7 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 32) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.push1 (UInt256.ofNat 1) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.push1 (UInt256.ofNat 64) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.push2 (UInt256.ofNat 800) d11.head (by evm_ov)
  have d12 := d11.next 3 rfl
  have r13 := RD.genMload r12 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := RD.genKeccak256 r13 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.add d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  obtain ⟨_, _, r16⟩ := RD.sload r15 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (UInt256.ofNat 128) d16.head (by evm_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.shr d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.push1 (UInt256.ofNat 64) d18.head (by evm_ov)
  have d19 := d18.next 2 rfl
  have r20 := RD.genMload r19 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.swap1 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.dup2 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := RD.genMstore r22 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  exact RD.genRet r23 d23.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 712. -/
theorem midnight_block_712 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 712) R mem aw rdata σ k C)
    : RDrev fork Benchmarks.Midnight.midnightBytecode g s0 := by
  let r0 := h
  have d0 := Benchmarks.Midnight.Bytecode.decodes_code (t := 712) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 800) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  exact RD.genRev r4 d4.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 719. -/
theorem midnight_block_719_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 719) R mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 712) R mem aw rdata σ (k + 4) (C + ((16))) := by
  let r0 := h
  have d0 := Benchmarks.Midnight.Bytecode.decodes_code (t := 719) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.callvalue d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 712) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.jumpiT d3.head hcond (Benchmarks.Midnight.Bytecode.jumpdest_code (t := 712) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r4 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_719_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 719) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 712) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_719_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 719. -/
theorem midnight_block_719_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 719) R mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 725) R mem aw rdata σ (k + 4) (C + ((16))) := by
  let r0 := h
  have d0 := Benchmarks.Midnight.Bytecode.decodes_code (t := 719) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.callvalue d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 712) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.jumpiNT d3.head hcond (by evm_ov)
  exact RD.normalizeCounters r4 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_719_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 719) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 725) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_719_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 725. -/
theorem midnight_block_725_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.slt ((UInt256.lnot (UInt256.ofNat 3)) + (UInt256.ofNat ee.calldata.size)) (UInt256.ofNat 32)) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 725) R mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 712) R mem aw rdata σ (k + 8) (C + ((30))) := by
  let r0 := h
  have d0 := (Benchmarks.Midnight.Bytecode.decodes_code (t := 719) rfl).drop 4 725 rfl
  have r1 := r0.push1 (UInt256.ofNat 32) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.calldatasize d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 3) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.not d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.add d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.slt d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 712) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiT d7.head hcond (Benchmarks.Midnight.Bytecode.jumpdest_code (t := 712) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_725_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.slt ((UInt256.lnot (UInt256.ofNat 3)) + (UInt256.ofNat ee.calldata.size)) (UInt256.ofNat 32)) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 725) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 712) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_725_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 725. -/
theorem midnight_block_725_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.slt ((UInt256.lnot (UInt256.ofNat 3)) + (UInt256.ofNat ee.calldata.size)) (UInt256.ofNat 32)) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 725) R mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 737) R mem aw rdata σ (k + 8) (C + ((30))) := by
  let r0 := h
  have d0 := (Benchmarks.Midnight.Bytecode.decodes_code (t := 719) rfl).drop 4 725 rfl
  have r1 := r0.push1 (UInt256.ofNat 32) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.calldatasize d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 3) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.not d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.add d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.slt d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 712) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiNT d7.head hcond (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_725_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.slt ((UInt256.lnot (UInt256.ofNat 3)) + (UInt256.ofNat ee.calldata.size)) (UInt256.ofNat 32)) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 725) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 737) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_725_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_737`. -/
def midnight_block_737_stack {ee : ExecutionEnv} {mem : ByteArray} {R : List UInt256} : List UInt256 :=
  ((memLoad (UInt256.ofNat 64) mem) :: (UInt256.ofNat 751) :: (memLoad (UInt256.ofNat 64) mem) :: (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 737. -/
theorem midnight_block_737 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 737) R mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 18389) (midnight_block_737_stack (ee := ee) (mem := mem) (R := R)) mem (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata σ (k + 8) (C + ((29) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Benchmarks.Midnight.Bytecode.decodes_code (t := 719) rfl).drop 12 737 rfl
  have r1 := r0.push1 (UInt256.ofNat 4) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.calldataload d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 64) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := RD.genMload r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 751) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.dup2 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 18389) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jump d7.head (Benchmarks.Midnight.Bytecode.jumpdest_code (t := 18389) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_737_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 737) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 18389) (midnight_block_737_stack (ee := ee) (mem := mem) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_737 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_751`. -/
def midnight_block_751_stack {ee : ExecutionEnv} {mem : ByteArray} {σ : AccountMap} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.land (UInt256.shiftRight (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((keccakWord (memLoad (UInt256.ofNat 800) ((UInt256.ofNat 1).toByteArray.write 0 (x1.toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32) (x0 + (UInt256.ofNat 192)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32) (x0 + (UInt256.ofNat 192)).toNat 32) (x0 + (UInt256.ofNat 224)).toNat 32) (memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32) (x0 + (UInt256.ofNat 192)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32) (x0 + (UInt256.ofNat 192)).toNat 32) (x0 + (UInt256.ofNat 224)).toNat 32)).toNat 32) (UInt256.ofNat 32).toNat 32)) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 (x1.toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32) (x0 + (UInt256.ofNat 192)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32) (x0 + (UInt256.ofNat 192)).toNat 32) (x0 + (UInt256.ofNat 224)).toNat 32) (memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32) (x0 + (UInt256.ofNat 192)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32) (x0 + (UInt256.ofNat 192)).toNat 32) (x0 + (UInt256.ofNat 224)).toNat 32)).toNat 32) (UInt256.ofNat 32).toNat 32)) + (UInt256.ofNat 2)) (⟨0⟩ : UInt256))) (UInt256.ofNat 144)) (UInt256.ofNat 255)) :: x1 :: R)

/-- Final memory for bytecode block summary `midnight_block_751`. -/
def midnight_block_751_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} : ByteArray :=
  ((UInt256.ofNat 1).toByteArray.write 0 (x1.toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32) (x0 + (UInt256.ofNat 192)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32) (x0 + (UInt256.ofNat 192)).toNat 32) (x0 + (UInt256.ofNat 224)).toNat 32) (memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32) (x0 + (UInt256.ofNat 192)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32) (x0 + (UInt256.ofNat 192)).toNat 32) (x0 + (UInt256.ofNat 224)).toNat 32)).toNat 32) (UInt256.ofNat 32).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 751. -/
theorem midnight_block_751 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 751) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 846) (midnight_block_751_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x1 := x1) (R := R)) (midnight_block_751_memory (mem := mem) (x0 := x0) (x1 := x1)) (M (M (M (M (M (M (M (M (M (M (M (M (M (M (M (M (M (M (M (M aw (UInt256.ofNat 800) (⟨32⟩ : UInt256)) x0 (⟨32⟩ : UInt256)) (UInt256.ofNat 800) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (UInt256.ofNat 800) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) (UInt256.ofNat 800) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 128)) (⟨32⟩ : UInt256)) (UInt256.ofNat 800) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 160)) (⟨32⟩ : UInt256)) (UInt256.ofNat 800) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 192)) (⟨32⟩ : UInt256)) (UInt256.ofNat 800) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 224)) (⟨32⟩ : UInt256)) (UInt256.ofNat 800) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32) (x0 + (UInt256.ofNat 192)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32) (x0 + (UInt256.ofNat 192)).toNat 32) (x0 + (UInt256.ofNat 224)).toNat 32)) (⟨32⟩ : UInt256)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (UInt256.ofNat 800) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 800) ((UInt256.ofNat 1).toByteArray.write 0 (x1.toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32) (x0 + (UInt256.ofNat 192)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32) (x0 + (UInt256.ofNat 192)).toNat 32) (x0 + (UInt256.ofNat 224)).toNat 32) (memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32) (x0 + (UInt256.ofNat 192)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32)).toByteArray.write 0 ((UInt256.ofNat 96).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32)).toByteArray.write 0 ((memLoad (UInt256.ofNat 800) mem).toByteArray.write 0 mem x0.toNat 32) (x0 + (UInt256.ofNat 32)).toNat 32) (x0 + (UInt256.ofNat 64)).toNat 32) (x0 + (UInt256.ofNat 96)).toNat 32) (x0 + (UInt256.ofNat 128)).toNat 32) (x0 + (UInt256.ofNat 160)).toNat 32) (x0 + (UInt256.ofNat 192)).toNat 32) (x0 + (UInt256.ofNat 224)).toNat 32)).toNat 32) (UInt256.ofNat 32).toNat 32)) (UInt256.ofNat 64)) rdata σ k' C' := by
  let r0 := h
  have d0 := Benchmarks.Midnight.Bytecode.decodes_code (t := 751) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 800) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := RD.genMload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := RD.genMstore r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 800) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := RD.genMload r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (UInt256.ofNat 32) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := RD.genMstore r10 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push2 (UInt256.ofNat 800) d11.head (by evm_ov)
  have d12 := d11.next 3 rfl
  have r13 := RD.genMload r12 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (UInt256.ofNat 64) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.dup3 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.add d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := RD.genMstore r16 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.push1 (UInt256.ofNat 96) d17.head (by evm_ov)
  have d18 := d17.next 2 rfl
  have r19 := r18.dup1 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.dup3 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.add d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := RD.genMstore r21 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.push2 (UInt256.ofNat 800) d22.head (by evm_ov)
  have d23 := d22.next 3 rfl
  have r24 := RD.genMload r23 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.push1 (UInt256.ofNat 128) d24.head (by evm_ov)
  have d25 := d24.next 2 rfl
  have r26 := r25.dup3 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.add d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := RD.genMstore r27 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.push2 (UInt256.ofNat 800) d28.head (by evm_ov)
  have d29 := d28.next 3 rfl
  have r30 := RD.genMload r29 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.push1 (UInt256.ofNat 160) d30.head (by evm_ov)
  have d31 := d30.next 2 rfl
  have r32 := r31.dup3 d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.add d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := RD.genMstore r33 d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.push2 (UInt256.ofNat 800) d34.head (by evm_ov)
  have d35 := d34.next 3 rfl
  have r36 := RD.genMload r35 d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.push1 (UInt256.ofNat 192) d36.head (by evm_ov)
  have d37 := d36.next 2 rfl
  have r38 := r37.dup3 d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.add d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := RD.genMstore r39 d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.push1 (UInt256.ofNat 224) d40.head (by evm_ov)
  have d41 := d40.next 2 rfl
  have r42 := r41.push2 (UInt256.ofNat 800) d41.head (by evm_ov)
  have d42 := d41.next 3 rfl
  have r43 := RD.genMload r42 d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.swap2 d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.add d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := RD.genMstore r45 d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.dup1 d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := r47.push2 (UInt256.ofNat 800) d47.head (by evm_ov)
  have d48 := d47.next 3 rfl
  have r49 := RD.genMload r48 d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := RD.genMstore r49 d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := r50.push1 (UInt256.ofNat 1) d50.head (by evm_ov)
  have d51 := d50.next 2 rfl
  have r52 := r51.push1 (UInt256.ofNat 32) d51.head (by evm_ov)
  have d52 := d51.next 2 rfl
  have r53 := RD.genMstore r52 d52.head (by evm_ov)
  have d53 := d52.next 1 rfl
  have r54 := r53.push1 (UInt256.ofNat 255) d53.head (by evm_ov)
  have d54 := d53.next 2 rfl
  have r55 := r54.push1 (UInt256.ofNat 2) d54.head (by evm_ov)
  have d55 := d54.next 2 rfl
  have r56 := r55.push1 (UInt256.ofNat 64) d55.head (by evm_ov)
  have d56 := d55.next 2 rfl
  have r57 := r56.push2 (UInt256.ofNat 800) d56.head (by evm_ov)
  have d57 := d56.next 3 rfl
  have r58 := RD.genMload r57 d57.head (by evm_ov)
  have d58 := d57.next 1 rfl
  have r59 := RD.genKeccak256 r58 d58.head (by evm_ov)
  have d59 := d58.next 1 rfl
  have r60 := r59.add d59.head (by evm_ov)
  have d60 := d59.next 1 rfl
  obtain ⟨_, _, r61⟩ := RD.sload r60 d60.head (by evm_ov)
  have d61 := d60.next 1 rfl
  have r62 := r61.push1 (UInt256.ofNat 144) d61.head (by evm_ov)
  have d62 := d61.next 2 rfl
  have r63 := r62.shr d62.head (by evm_ov)
  have d63 := d62.next 1 rfl
  have r64 := r63.and d63.head (by evm_ov)
  exact ⟨_, _, r64⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_751_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 751) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 846) (midnight_block_751_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x1 := x1) (R := R)) (midnight_block_751_memory (mem := mem) (x0 := x0) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := midnight_block_751 hstack h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_846_taken`. -/
def midnight_block_846_taken_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 846. -/
theorem midnight_block_846_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.isZero x0) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 846) (x0 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 1275) (midnight_block_846_taken_stack (R := R)) mem aw rdata σ (k + 3) (C + ((16))) := by
  let r0 := h
  have d0 := (Benchmarks.Midnight.Bytecode.decodes_code (t := 751) rfl).drop 64 846 rfl
  have r1 := r0.iszero d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 1275) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiT d2.head hcond (Benchmarks.Midnight.Bytecode.jumpdest_code (t := 1275) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_846_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.isZero x0) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 846) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 1275) (midnight_block_846_taken_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_846_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_846_fallthrough`. -/
def midnight_block_846_fallthrough_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 846. -/
theorem midnight_block_846_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.isZero x0) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 846) (x0 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 851) (midnight_block_846_fallthrough_stack (R := R)) mem aw rdata σ (k + 3) (C + ((16))) := by
  let r0 := h
  have d0 := (Benchmarks.Midnight.Bytecode.decodes_code (t := 751) rfl).drop 64 846 rfl
  have r1 := r0.iszero d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 1275) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiNT d2.head hcond (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_846_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.isZero x0) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 846) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 851) (midnight_block_846_fallthrough_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_846_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_851`. -/
def midnight_block_851_stack {σ : AccountMap} {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((extCodeSizeWord σ (UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) x0)) :: (UInt256.ofNat 870) :: (extCodeSizeWord σ (UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) x0)) :: (UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) x0) :: R)

/-- Automatically generated RD summary for bytecode block at pc 851. -/
theorem midnight_block_851 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 851) (x0 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 19016) (midnight_block_851_stack (σ := σ) (x0 := x0) (R := R)) mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := (Benchmarks.Midnight.Bytecode.decodes_code (t := 751) rfl).drop 67 851 rfl
  have r1 := r0.push1 (UInt256.ofNat 1) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.push1 (UInt256.ofNat 1) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push1 (UInt256.ofNat 160) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.shl d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.sub d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.and d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup1 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  obtain ⟨_, _, r8⟩ := r7.extcodesize d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (UInt256.ofNat 870) d8.head (by evm_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.dup2 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push2 (UInt256.ofNat 19016) d10.head (by evm_ov)
  have d11 := d10.next 3 rfl
  have r12 := r11.jump d11.head (Benchmarks.Midnight.Bytecode.jumpdest_code (t := 19016) rfl rfl) (by evm_ov)
  exact ⟨_, _, r12⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_851_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 851) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 19016) (midnight_block_851_stack (σ := σ) (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := midnight_block_851 hstack h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_870`. -/
def midnight_block_870_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((memLoad (UInt256.ofNat 64) mem) :: x0 :: (UInt256.ofNat 884) :: x1 :: (memLoad (UInt256.ofNat 64) mem) :: R)

/-- Automatically generated RD summary for bytecode block at pc 870. -/
theorem midnight_block_870 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 870) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 18444) (midnight_block_870_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) mem (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata σ (k + 9) (C + ((30) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.Midnight.Bytecode.decodes_code (t := 870) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 884) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.push1 (UInt256.ofNat 64) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := RD.genMload r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap3 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup4 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (UInt256.ofNat 18444) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jump d8.head (Benchmarks.Midnight.Bytecode.jumpdest_code (t := 18444) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_870_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 870) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 18444) (midnight_block_870_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_870 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_884`. -/
def midnight_block_884_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  (x2 :: (x1 + (UInt256.ofNat 32)) :: (memLoad (UInt256.ofNat 800) (x0.toByteArray.write 0 mem x1.toNat 32)) :: x0 :: x1 :: (x1 + (UInt256.ofNat 32)) :: R)

/-- Final memory for bytecode block summary `midnight_block_884`. -/
def midnight_block_884_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem x1.toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 884. -/
theorem midnight_block_884 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 884) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 899) (midnight_block_884_stack (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (midnight_block_884_memory (mem := mem) (x0 := x0) (x1 := x1)) (M (M aw x1 (⟨32⟩ : UInt256)) (UInt256.ofNat 800) (⟨32⟩ : UInt256)) rdata σ (k + 12) (C + ((34) + (memExpansionCost aw x1 (⟨32⟩ : UInt256)) + (memExpansionCost (M aw x1 (⟨32⟩ : UInt256)) (UInt256.ofNat 800) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.Midnight.Bytecode.decodes_code (t := 884) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup3 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := RD.genMstore r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 32) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.dup3 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.add d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap3 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup4 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (UInt256.ofNat 800) d9.head (by evm_ov)
  have d10 := d9.next 3 rfl
  have r11 := RD.genMload r10 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.swap2 d11.head (by evm_ov)
  exact RD.normalizeCounters r12 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_884_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 884) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 899) (midnight_block_884_stack (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (midnight_block_884_memory (mem := mem) (x0 := x0) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_884 hstack h)
  exact ⟨_, k', C', h'⟩

/- Unsupported instruction boundary at pc 899: unsupported_3c (0x3c). No RD transition is asserted. Summaries resume at pc 900 from a fresh symbolic RD state. -/

/-- Final stack for bytecode block summary `midnight_block_900_taken`. -/
def midnight_block_900_taken_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  (x1 :: x0 :: (x0 + (memLoad x0 mem)) :: ((x0 + (memLoad x0 mem)) + (UInt256.ofNat 32)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 900. -/
theorem midnight_block_900_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.slt (UInt256.sub (x0 + (memLoad x0 mem)) x0) (UInt256.ofNat 32)) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 900) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 712) (midnight_block_900_taken_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) mem (M aw x0 (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((55) + (memExpansionCost aw x0 (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Benchmarks.Midnight.Bytecode.decodes_code (t := 884) rfl).drop 13 900 rfl
  have r1 := r0.dup1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := RD.genMload r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 32) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.dup3 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.add d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.swap3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (UInt256.ofNat 32) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.dup3 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.sub d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.slt d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 712) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jumpiT d15.head hcond (Benchmarks.Midnight.Bytecode.jumpdest_code (t := 712) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_900_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.slt (UInt256.sub (x0 + (memLoad x0 mem)) x0) (UInt256.ofNat 32)) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 900) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 712) (midnight_block_900_taken_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_900_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_900_fallthrough`. -/
def midnight_block_900_fallthrough_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  (x1 :: x0 :: (x0 + (memLoad x0 mem)) :: ((x0 + (memLoad x0 mem)) + (UInt256.ofNat 32)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 900. -/
theorem midnight_block_900_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.slt (UInt256.sub (x0 + (memLoad x0 mem)) x0) (UInt256.ofNat 32)) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 900) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 920) (midnight_block_900_fallthrough_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) mem (M aw x0 (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((55) + (memExpansionCost aw x0 (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Benchmarks.Midnight.Bytecode.decodes_code (t := 884) rfl).drop 13 900 rfl
  have r1 := r0.dup1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := RD.genMload r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 32) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.dup3 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.add d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.swap3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (UInt256.ofNat 32) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.dup3 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.sub d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.slt d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 712) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jumpiNT d15.head hcond (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_900_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.slt (UInt256.sub (x0 + (memLoad x0 mem)) x0) (UInt256.ofNat 32)) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 900) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 920) (midnight_block_900_fallthrough_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_900_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_920_taken`. -/
def midnight_block_920_taken_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  (x1 :: (memLoad x0 mem) :: R)

/-- Automatically generated RD summary for bytecode block at pc 920. -/
theorem midnight_block_920_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.gt (memLoad x0 mem) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1))) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 920) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 712) (midnight_block_920_taken_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) mem (M aw x0 (⟨32⟩ : UInt256)) rdata σ (k + 11) (C + ((40) + (memExpansionCost aw x0 (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Benchmarks.Midnight.Bytecode.decodes_code (t := 884) rfl).drop 29 920 rfl
  have r1 := RD.genMload r0 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 1) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.push1 (UInt256.ofNat 1) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.push1 (UInt256.ofNat 64) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.shl d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.sub d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup3 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.gt d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (UInt256.ofNat 712) d9.head (by evm_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jumpiT d10.head hcond (Benchmarks.Midnight.Bytecode.jumpdest_code (t := 712) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r11 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_920_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.gt (memLoad x0 mem) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1))) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 920) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 712) (midnight_block_920_taken_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_920_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_920_fallthrough`. -/
def midnight_block_920_fallthrough_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  (x1 :: (memLoad x0 mem) :: R)

/-- Automatically generated RD summary for bytecode block at pc 920. -/
theorem midnight_block_920_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.gt (memLoad x0 mem) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1))) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 920) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 936) (midnight_block_920_fallthrough_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) mem (M aw x0 (⟨32⟩ : UInt256)) rdata σ (k + 11) (C + ((40) + (memExpansionCost aw x0 (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Benchmarks.Midnight.Bytecode.decodes_code (t := 884) rfl).drop 29 920 rfl
  have r1 := RD.genMload r0 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 1) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.push1 (UInt256.ofNat 1) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.push1 (UInt256.ofNat 64) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.shl d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.sub d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup3 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.gt d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (UInt256.ofNat 712) d9.head (by evm_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jumpiNT d10.head hcond (by evm_ov)
  exact RD.normalizeCounters r11 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_920_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.gt (memLoad x0 mem) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 64)) (UInt256.ofNat 1))) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 920) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 936) (midnight_block_920_fallthrough_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_920_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_936_taken`. -/
def midnight_block_936_taken_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  (x3 :: x2 :: (x0 + x1) :: R)

/-- Automatically generated RD summary for bytecode block at pc 936. -/
theorem midnight_block_936_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.slt (UInt256.sub x2 (x0 + x1)) (UInt256.ofNat 256)) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 936) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 712) (midnight_block_936_taken_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) mem aw rdata σ (k + 9) (C + ((34))) := by
  let r0 := h
  have d0 := (Benchmarks.Midnight.Bytecode.decodes_code (t := 884) rfl).drop 40 936 rfl
  have r1 := r0.add d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 256) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.dup4 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.sub d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.slt d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (UInt256.ofNat 712) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiT d8.head hcond (Benchmarks.Midnight.Bytecode.jumpdest_code (t := 712) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_936_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.slt (UInt256.sub x2 (x0 + x1)) (UInt256.ofNat 256)) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 936) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 712) (midnight_block_936_taken_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_936_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

end midnightBlocks
