import Reasoning.Reach
import Reasoning.Immutables
import Examples.TinyImmutable.ImmutableCode
import Examples.TinyImmutable.Bytecode

variable {fork : Ethereum.Fork} {logs : Ethereum.LogSeries}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace tinyImmutableBlocks

open Reasoning.Immutables
set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `tinyImmutable_block_0_taken`. -/
def tinyImmutable_block_0_taken_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  (ee.weiValue :: R)

/-- Final memory for bytecode block summary `tinyImmutable_block_0_taken`. -/
def tinyImmutable_block_0_taken_memory {mem : ByteArray} : ByteArray :=
  ((UInt256.ofNat 128).toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem tinyImmutable_block_0_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero ee.weiValue) ≠ (UInt256.ofNat 0))
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C logs)
    : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 15) (tinyImmutable_block_0_taken_stack (ee := ee) (R := R)) (tinyImmutable_block_0_taken_memory (mem := mem)) (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata σ (k + 8) (C + ((30) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)))) logs := by
  let r0 := h
  have d0 := Examples.TinyImmutable.Bytecode.decodes_code immWords (t := 0) rfl
  have r1 := r0.push1 (UInt256.ofNat 128) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.callvalue d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.iszero d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 15) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiT d7.head hcond (Examples.TinyImmutable.Bytecode.jumpdest_code immWords (t := 15) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem tinyImmutable_block_0_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero ee.weiValue) ≠ (UInt256.ofNat 0))
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 15) (tinyImmutable_block_0_taken_stack (ee := ee) (R := R)) (tinyImmutable_block_0_taken_memory (mem := mem)) aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (tinyImmutable_block_0_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `tinyImmutable_block_0_fallthrough`. -/
def tinyImmutable_block_0_fallthrough_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  (ee.weiValue :: R)

/-- Final memory for bytecode block summary `tinyImmutable_block_0_fallthrough`. -/
def tinyImmutable_block_0_fallthrough_memory {mem : ByteArray} : ByteArray :=
  ((UInt256.ofNat 128).toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem tinyImmutable_block_0_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero ee.weiValue) = (UInt256.ofNat 0))
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C logs)
    : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 12) (tinyImmutable_block_0_fallthrough_stack (ee := ee) (R := R)) (tinyImmutable_block_0_fallthrough_memory (mem := mem)) (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata σ (k + 8) (C + ((30) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)))) logs := by
  let r0 := h
  have d0 := Examples.TinyImmutable.Bytecode.decodes_code immWords (t := 0) rfl
  have r1 := r0.push1 (UInt256.ofNat 128) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.callvalue d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.iszero d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 15) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiNT d7.head hcond (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem tinyImmutable_block_0_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero ee.weiValue) = (UInt256.ofNat 0))
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 12) (tinyImmutable_block_0_fallthrough_stack (ee := ee) (R := R)) (tinyImmutable_block_0_fallthrough_memory (mem := mem)) aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (tinyImmutable_block_0_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 12. -/
theorem tinyImmutable_block_12 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 12) R mem aw rdata σ k C logs)
    : RDrev fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) g s0 := by
  let r0 := h
  have d0 := (Examples.TinyImmutable.Bytecode.decodes_code immWords (t := 0) rfl).drop 8 12 rfl
  have r1 := r0.push0 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head (by evm_ov)

/-- Final stack for bytecode block summary `tinyImmutable_block_15_taken`. -/
def tinyImmutable_block_15_taken_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 15. -/
theorem tinyImmutable_block_15_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.lt (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 4)) ≠ (UInt256.ofNat 0))
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 15) (x0 :: R) mem aw rdata σ k C logs)
    : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 63) (tinyImmutable_block_15_taken_stack (R := R)) mem aw rdata σ (k + 7) (C + ((24))) logs := by
  let r0 := h
  have d0 := Examples.TinyImmutable.Bytecode.decodes_code immWords (t := 15) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 4) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.calldatasize d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.lt d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 63) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (Examples.TinyImmutable.Bytecode.jumpdest_code immWords (t := 63) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem tinyImmutable_block_15_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.lt (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 4)) ≠ (UInt256.ofNat 0))
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 15) (x0 :: R) mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 63) (tinyImmutable_block_15_taken_stack (R := R)) mem aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (tinyImmutable_block_15_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `tinyImmutable_block_15_fallthrough`. -/
def tinyImmutable_block_15_fallthrough_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 15. -/
theorem tinyImmutable_block_15_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.lt (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 4)) = (UInt256.ofNat 0))
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 15) (x0 :: R) mem aw rdata σ k C logs)
    : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 25) (tinyImmutable_block_15_fallthrough_stack (R := R)) mem aw rdata σ (k + 7) (C + ((24))) logs := by
  let r0 := h
  have d0 := Examples.TinyImmutable.Bytecode.decodes_code immWords (t := 15) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 4) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.calldatasize d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.lt d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 63) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem tinyImmutable_block_15_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.lt (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 4)) = (UInt256.ofNat 0))
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 15) (x0 :: R) mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 25) (tinyImmutable_block_15_fallthrough_stack (R := R)) mem aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (tinyImmutable_block_15_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `tinyImmutable_block_25_taken`. -/
def tinyImmutable_block_25_taken_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) (UInt256.ofNat 224)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 25. -/
theorem tinyImmutable_block_25_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 2376452955) (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) (UInt256.ofNat 224))) ≠ (UInt256.ofNat 0))
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 25) R mem aw rdata σ k C logs)
    : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 67) (tinyImmutable_block_25_taken_stack (ee := ee) (R := R)) mem aw rdata σ (k + 9) (C + ((33))) logs := by
  let r0 := h
  have d0 := (Examples.TinyImmutable.Bytecode.decodes_code immWords (t := 15) rfl).drop 7 25 rfl
  have r1 := r0.push0 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.calldataload d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 224) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.shr d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push4 (UInt256.ofNat 2376452955) d5.head (by evm_ov)
  have d6 := d5.next 5 rfl
  have r7 := r6.eq d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (UInt256.ofNat 67) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiT d8.head hcond (Examples.TinyImmutable.Bytecode.jumpdest_code immWords (t := 67) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem tinyImmutable_block_25_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 2376452955) (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) (UInt256.ofNat 224))) ≠ (UInt256.ofNat 0))
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 25) R mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 67) (tinyImmutable_block_25_taken_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (tinyImmutable_block_25_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `tinyImmutable_block_25_fallthrough`. -/
def tinyImmutable_block_25_fallthrough_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) (UInt256.ofNat 224)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 25. -/
theorem tinyImmutable_block_25_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 2376452955) (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) (UInt256.ofNat 224))) = (UInt256.ofNat 0))
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 25) R mem aw rdata σ k C logs)
    : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 41) (tinyImmutable_block_25_fallthrough_stack (ee := ee) (R := R)) mem aw rdata σ (k + 9) (C + ((33))) logs := by
  let r0 := h
  have d0 := (Examples.TinyImmutable.Bytecode.decodes_code immWords (t := 15) rfl).drop 7 25 rfl
  have r1 := r0.push0 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.calldataload d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 224) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.shr d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push4 (UInt256.ofNat 2376452955) d5.head (by evm_ov)
  have d6 := d5.next 5 rfl
  have r7 := r6.eq d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (UInt256.ofNat 67) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiNT d8.head hcond (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem tinyImmutable_block_25_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 2376452955) (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) (UInt256.ofNat 224))) = (UInt256.ofNat 0))
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 25) R mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 41) (tinyImmutable_block_25_fallthrough_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (tinyImmutable_block_25_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 41. -/
theorem tinyImmutable_block_41_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 3978024812) x0) ≠ (UInt256.ofNat 0))
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 41) (x0 :: R) mem aw rdata σ k C logs)
    : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 148) (x0 :: R) mem aw rdata σ (k + 5) (C + ((22))) logs := by
  let r0 := h
  have d0 := (Examples.TinyImmutable.Bytecode.decodes_code immWords (t := 15) rfl).drop 16 41 rfl
  have r1 := r0.dup1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 3978024812) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 148) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.TinyImmutable.Bytecode.jumpdest_code immWords (t := 148) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem tinyImmutable_block_41_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 3978024812) x0) ≠ (UInt256.ofNat 0))
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 41) (x0 :: R) mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 148) (x0 :: R) mem aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (tinyImmutable_block_41_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 41. -/
theorem tinyImmutable_block_41_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 3978024812) x0) = (UInt256.ofNat 0))
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 41) (x0 :: R) mem aw rdata σ k C logs)
    : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 52) (x0 :: R) mem aw rdata σ (k + 5) (C + ((22))) logs := by
  let r0 := h
  have d0 := (Examples.TinyImmutable.Bytecode.decodes_code immWords (t := 15) rfl).drop 16 41 rfl
  have r1 := r0.dup1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 3978024812) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 148) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem tinyImmutable_block_41_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 3978024812) x0) = (UInt256.ofNat 0))
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 41) (x0 :: R) mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 52) (x0 :: R) mem aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (tinyImmutable_block_41_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 52. -/
theorem tinyImmutable_block_52_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 4112390170) x0) ≠ (UInt256.ofNat 0))
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 52) (x0 :: R) mem aw rdata σ k C logs)
    : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 181) (x0 :: R) mem aw rdata σ (k + 5) (C + ((22))) logs := by
  let r0 := h
  have d0 := (Examples.TinyImmutable.Bytecode.decodes_code immWords (t := 15) rfl).drop 21 52 rfl
  have r1 := r0.dup1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 4112390170) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 181) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Examples.TinyImmutable.Bytecode.jumpdest_code immWords (t := 181) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem tinyImmutable_block_52_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 4112390170) x0) ≠ (UInt256.ofNat 0))
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 52) (x0 :: R) mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 181) (x0 :: R) mem aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (tinyImmutable_block_52_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 52. -/
theorem tinyImmutable_block_52_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 4112390170) x0) = (UInt256.ofNat 0))
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 52) (x0 :: R) mem aw rdata σ k C logs)
    : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 63) (x0 :: R) mem aw rdata σ (k + 5) (C + ((22))) logs := by
  let r0 := h
  have d0 := (Examples.TinyImmutable.Bytecode.decodes_code immWords (t := 15) rfl).drop 21 52 rfl
  have r1 := r0.dup1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 4112390170) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 181) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem tinyImmutable_block_52_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 4112390170) x0) = (UInt256.ofNat 0))
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 52) (x0 :: R) mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 63) (x0 :: R) mem aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (tinyImmutable_block_52_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 63. -/
theorem tinyImmutable_block_63 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 63) R mem aw rdata σ k C logs)
    : RDrev fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) g s0 := by
  let r0 := h
  have d0 := Examples.TinyImmutable.Bytecode.decodes_code immWords (t := 63) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  exact RD.genRev r3 d3.head (by evm_ov)

/-- Final stack for bytecode block summary `tinyImmutable_block_67`. -/
def tinyImmutable_block_67_stack {immWords : String → UInt256} {R : List UInt256} : List UInt256 :=
  ((immWords "owner") :: (UInt256.ofNat 106) :: R)

/-- Automatically generated RD summary for bytecode block at pc 67. -/
theorem tinyImmutable_block_67 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 67) R mem aw rdata σ k C logs)
    : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 106) (tinyImmutable_block_67_stack (immWords := immWords) (R := R)) mem aw rdata σ (k + 5) (C + ((18))) logs := by
  let r0 := h
  have d0 := Examples.TinyImmutable.Bytecode.decodes_code immWords (t := 67) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 106) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.pushConst (immWords "owner") (width := 32) (op := .PUSH32) (by decide) d2.head (by evm_ov)
  have d3 := d2.next (Nat.succ 32) rfl
  have r4 := r3.dup2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.jump d4.head (Examples.TinyImmutable.Bytecode.jumpdest_code immWords (t := 106) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem tinyImmutable_block_67_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 67) R mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 106) (tinyImmutable_block_67_stack (immWords := immWords) (R := R)) mem aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (tinyImmutable_block_67 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `tinyImmutable_block_106`. -/
def tinyImmutable_block_106_stack {mem : ByteArray} {R : List UInt256} : List UInt256 :=
  (((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) mem)) :: R)

/-- Final memory for bytecode block summary `tinyImmutable_block_106`. -/
def tinyImmutable_block_106_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.land x0 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 106. -/
theorem tinyImmutable_block_106 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 106) (x0 :: R) mem aw rdata σ k C logs)
    : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 139) (tinyImmutable_block_106_stack (mem := mem) (R := R)) (tinyImmutable_block_106_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) rdata σ (k + 11) (C + ((31) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)))) logs := by
  let r0 := h
  have d0 := Examples.TinyImmutable.Bytecode.decodes_code immWords (t := 106) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d3.head (by evm_ov)
  have d4 := d3.next 21 rfl
  have r5 := r4.swap1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap2 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.and d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup2 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := RD.genMstore r8 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (UInt256.ofNat 32) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.add d10.head (by evm_ov)
  exact RD.normalizeCounters r11 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem tinyImmutable_block_106_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 106) (x0 :: R) mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 139) (tinyImmutable_block_106_stack (mem := mem) (R := R)) (tinyImmutable_block_106_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (tinyImmutable_block_106 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 139. -/
theorem tinyImmutable_block_139 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 139) (x0 :: R) mem aw rdata σ k C logs)
    : RDret fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) g s0 σ (mem.readWithPadding (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.sub x0 (memLoad (UInt256.ofNat 64) mem)).toNat) logs := by
  let r0 := h
  have d0 := Examples.TinyImmutable.Bytecode.decodes_code immWords (t := 139) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.sub d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.swap1 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  exact RD.genRet r7 d7.head (by evm_ov)

/-- Final stack for bytecode block summary `tinyImmutable_block_148`. -/
def tinyImmutable_block_148_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 4) :: (UInt256.ofNat ee.calldata.size) :: (UInt256.ofNat 162) :: (UInt256.ofNat 167) :: R)

/-- Automatically generated RD summary for bytecode block at pc 148. -/
theorem tinyImmutable_block_148 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 148) R mem aw rdata σ k C logs)
    : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 396) (tinyImmutable_block_148_stack (ee := ee) (R := R)) mem aw rdata σ (k + 7) (C + ((23))) logs := by
  let r0 := h
  have d0 := Examples.TinyImmutable.Bytecode.decodes_code immWords (t := 148) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 167) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push2 (UInt256.ofNat 162) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.calldatasize d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 4) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push2 (UInt256.ofNat 396) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jump d6.head (Examples.TinyImmutable.Bytecode.jumpdest_code immWords (t := 396) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem tinyImmutable_block_148_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 148) R mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 396) (tinyImmutable_block_148_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (tinyImmutable_block_148 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 162. -/
theorem tinyImmutable_block_162 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 162) R mem aw rdata σ k C logs)
    : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 220) R mem aw rdata σ (k + 3) (C + ((12))) logs := by
  let r0 := h
  have d0 := Examples.TinyImmutable.Bytecode.decodes_code immWords (t := 162) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 220) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Examples.TinyImmutable.Bytecode.jumpdest_code immWords (t := 220) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem tinyImmutable_block_162_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 162) R mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 220) R mem aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (tinyImmutable_block_162 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `tinyImmutable_block_167`. -/
def tinyImmutable_block_167_stack {mem : ByteArray} {R : List UInt256} : List UInt256 :=
  (((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) mem)) :: R)

/-- Final memory for bytecode block summary `tinyImmutable_block_167`. -/
def tinyImmutable_block_167_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 167. -/
theorem tinyImmutable_block_167 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 167) (x0 :: R) mem aw rdata σ k C logs)
    : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 139) (tinyImmutable_block_167_stack (mem := mem) (R := R)) (tinyImmutable_block_167_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) rdata σ (k + 10) (C + ((33) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)))) logs := by
  let r0 := h
  have d0 := Examples.TinyImmutable.Bytecode.decodes_code immWords (t := 167) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 32) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.add d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (UInt256.ofNat 139) d8.head (by evm_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jump d9.head (Examples.TinyImmutable.Bytecode.jumpdest_code immWords (t := 139) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r10 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem tinyImmutable_block_167_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 167) (x0 :: R) mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 139) (tinyImmutable_block_167_stack (mem := mem) (R := R)) (tinyImmutable_block_167_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (tinyImmutable_block_167 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `tinyImmutable_block_181`. -/
def tinyImmutable_block_181_stack {immWords : String → UInt256} {R : List UInt256} : List UInt256 :=
  ((immWords "scale") :: (UInt256.ofNat 167) :: R)

/-- Automatically generated RD summary for bytecode block at pc 181. -/
theorem tinyImmutable_block_181 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 181) R mem aw rdata σ k C logs)
    : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 167) (tinyImmutable_block_181_stack (immWords := immWords) (R := R)) mem aw rdata σ (k + 5) (C + ((18))) logs := by
  let r0 := h
  have d0 := Examples.TinyImmutable.Bytecode.decodes_code immWords (t := 181) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 167) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.pushConst (immWords "scale") (width := 32) (op := .PUSH32) (by decide) d2.head (by evm_ov)
  have d3 := d2.next (Nat.succ 32) rfl
  have r4 := r3.dup2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.jump d4.head (Examples.TinyImmutable.Bytecode.jumpdest_code immWords (t := 167) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem tinyImmutable_block_181_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 181) R mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 167) (tinyImmutable_block_181_stack (immWords := immWords) (R := R)) mem aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (tinyImmutable_block_181 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `tinyImmutable_block_220_taken`. -/
def tinyImmutable_block_220_taken_stack {R : List UInt256} : List UInt256 :=
  ((⟨0⟩ : UInt256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 220. -/
theorem tinyImmutable_block_220_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.land (immWords "owner") (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) (UInt256.ofNat ee.source.val)) ≠ (UInt256.ofNat 0))
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 220) R mem aw rdata σ k C logs)
    : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 358) (tinyImmutable_block_220_taken_stack (R := R)) mem aw rdata σ (k + 9) (C + ((30))) logs := by
  let r0 := h
  have d0 := Examples.TinyImmutable.Bytecode.decodes_code immWords (t := 220) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.caller d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d3.head (by evm_ov)
  have d4 := d3.next 21 rfl
  have r5 := r4.pushConst (immWords "owner") (width := 32) (op := .PUSH32) (by decide) d4.head (by evm_ov)
  have d5 := d4.next (Nat.succ 32) rfl
  have r6 := r5.and d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.eq d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (UInt256.ofNat 358) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiT d8.head hcond (Examples.TinyImmutable.Bytecode.jumpdest_code immWords (t := 358) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem tinyImmutable_block_220_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.land (immWords "owner") (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) (UInt256.ofNat ee.source.val)) ≠ (UInt256.ofNat 0))
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 220) R mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 358) (tinyImmutable_block_220_taken_stack (R := R)) mem aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (tinyImmutable_block_220_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `tinyImmutable_block_220_fallthrough`. -/
def tinyImmutable_block_220_fallthrough_stack {R : List UInt256} : List UInt256 :=
  ((⟨0⟩ : UInt256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 220. -/
theorem tinyImmutable_block_220_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.land (immWords "owner") (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) (UInt256.ofNat ee.source.val)) = (UInt256.ofNat 0))
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 220) R mem aw rdata σ k C logs)
    : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 283) (tinyImmutable_block_220_fallthrough_stack (R := R)) mem aw rdata σ (k + 9) (C + ((30))) logs := by
  let r0 := h
  have d0 := Examples.TinyImmutable.Bytecode.decodes_code immWords (t := 220) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.caller d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d3.head (by evm_ov)
  have d4 := d3.next 21 rfl
  have r5 := r4.pushConst (immWords "owner") (width := 32) (op := .PUSH32) (by decide) d4.head (by evm_ov)
  have d5 := d4.next (Nat.succ 32) rfl
  have r6 := r5.and d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.eq d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (UInt256.ofNat 358) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiNT d8.head hcond (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem tinyImmutable_block_220_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.land (immWords "owner") (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) (UInt256.ofNat ee.source.val)) = (UInt256.ofNat 0))
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 220) R mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 283) (tinyImmutable_block_220_fallthrough_stack (R := R)) mem aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (tinyImmutable_block_220_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 283. -/
theorem tinyImmutable_block_283 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 283) R mem aw rdata σ k C logs)
    : RDrev fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) g s0 := by
  let r0 := h
  have d0 := (Examples.TinyImmutable.Bytecode.decodes_code immWords (t := 220) rfl).drop 9 283 rfl
  have r1 := r0.push1 (UInt256.ofNat 64) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := RD.genMload r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pushConst (UInt256.ofNat 4594637) (width := 3) (op := .PUSH3) (by decide) d2.head (by evm_ov)
  have d3 := d2.next (Nat.succ 3) rfl
  have r4 := r3.push1 (UInt256.ofNat 229) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.shl d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup2 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := RD.genMstore r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (UInt256.ofNat 32) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.push1 (UInt256.ofNat 4) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.dup3 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.add d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := RD.genMstore r11 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 5) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.push1 (UInt256.ofNat 36) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.dup3 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.add d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := RD.genMstore r16 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.pushConst (UInt256.ofNat 50417742920509558439106150551775209266858149941038353264781520106005609840640) (width := 32) (op := .PUSH32) (by decide) d17.head (by evm_ov)
  have d18 := d17.next (Nat.succ 32) rfl
  have r19 := r18.push1 (UInt256.ofNat 68) d18.head (by evm_ov)
  have d19 := d18.next 2 rfl
  have r20 := r19.dup3 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.add d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := RD.genMstore r21 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.push1 (UInt256.ofNat 100) d22.head (by evm_ov)
  have d23 := d22.next 2 rfl
  have r24 := r23.add d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.push1 (UInt256.ofNat 64) d24.head (by evm_ov)
  have d25 := d24.next 2 rfl
  have r26 := RD.genMload r25 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.dup1 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.swap2 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.sub d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.swap1 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  exact RD.genRev r30 d30.head (by evm_ov)

/-- Final stack for bytecode block summary `tinyImmutable_block_358`. -/
def tinyImmutable_block_358_stack {immWords : String → UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.mul (immWords "scale") x1) :: R)

/-- Automatically generated RD summary for bytecode block at pc 358. -/
theorem tinyImmutable_block_358 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hvalid : (D_J (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) 0).contains x2 = true)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 358) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C logs)
    : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 x2 (tinyImmutable_block_358_stack (immWords := immWords) (x1 := x1) (R := R)) mem aw rdata σ (k + 6) (C + ((22))) logs := by
  let r0 := h
  have d0 := Examples.TinyImmutable.Bytecode.decodes_code immWords (t := 358) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pushConst (immWords "scale") (width := 32) (op := .PUSH32) (by decide) d2.head (by evm_ov)
  have d3 := d2.next (Nat.succ 32) rfl
  have r4 := r3.mul d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.jump d5.head hvalid (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem tinyImmutable_block_358_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hvalid : (D_J (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) 0).contains x2 = true)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 358) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 x2 (tinyImmutable_block_358_stack (immWords := immWords) (x1 := x1) (R := R)) mem aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (tinyImmutable_block_358 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `tinyImmutable_block_396_taken`. -/
def tinyImmutable_block_396_taken_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((⟨0⟩ : UInt256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 396. -/
theorem tinyImmutable_block_396_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.slt (UInt256.sub x1 x0) (UInt256.ofNat 32))) ≠ (UInt256.ofNat 0))
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 396) (x0 :: x1 :: R) mem aw rdata σ k C logs)
    : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 412) (tinyImmutable_block_396_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 10) (C + ((34))) logs := by
  let r0 := h
  have d0 := Examples.TinyImmutable.Bytecode.decodes_code immWords (t := 396) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 32) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.dup3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup5 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.sub d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.slt d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.iszero d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (UInt256.ofNat 412) d8.head (by evm_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiT d9.head hcond (Examples.TinyImmutable.Bytecode.jumpdest_code immWords (t := 412) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r10 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem tinyImmutable_block_396_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.slt (UInt256.sub x1 x0) (UInt256.ofNat 32))) ≠ (UInt256.ofNat 0))
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 396) (x0 :: x1 :: R) mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 412) (tinyImmutable_block_396_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (tinyImmutable_block_396_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `tinyImmutable_block_396_fallthrough`. -/
def tinyImmutable_block_396_fallthrough_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((⟨0⟩ : UInt256) :: x0 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 396. -/
theorem tinyImmutable_block_396_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.slt (UInt256.sub x1 x0) (UInt256.ofNat 32))) = (UInt256.ofNat 0))
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 396) (x0 :: x1 :: R) mem aw rdata σ k C logs)
    : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 409) (tinyImmutable_block_396_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 10) (C + ((34))) logs := by
  let r0 := h
  have d0 := Examples.TinyImmutable.Bytecode.decodes_code immWords (t := 396) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 32) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.dup3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup5 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.sub d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.slt d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.iszero d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (UInt256.ofNat 412) d8.head (by evm_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiNT d9.head hcond (by evm_ov)
  exact RD.normalizeCounters r10 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem tinyImmutable_block_396_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.slt (UInt256.sub x1 x0) (UInt256.ofNat 32))) = (UInt256.ofNat 0))
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 396) (x0 :: x1 :: R) mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 409) (tinyImmutable_block_396_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (tinyImmutable_block_396_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 409. -/
theorem tinyImmutable_block_409 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 409) R mem aw rdata σ k C logs)
    : RDrev fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) g s0 := by
  let r0 := h
  have d0 := (Examples.TinyImmutable.Bytecode.decodes_code immWords (t := 396) rfl).drop 10 409 rfl
  have r1 := r0.push0 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head (by evm_ov)

/-- Final stack for bytecode block summary `tinyImmutable_block_412`. -/
def tinyImmutable_block_412_stack {ee : ExecutionEnv} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((uInt256OfByteArray (ee.calldata.readBytes x1.toNat 32)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 412. -/
theorem tinyImmutable_block_412 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) 0).contains x3 = true)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 412) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C logs)
    : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 x3 (tinyImmutable_block_412_stack (ee := ee) (x1 := x1) (R := R)) mem aw rdata σ (k + 7) (C + ((22))) logs := by
  let r0 := h
  have d0 := Examples.TinyImmutable.Bytecode.decodes_code immWords (t := 412) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.calldataload d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.pop d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.jump d6.head hvalid (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem tinyImmutable_block_412_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) 0).contains x3 = true)
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 412) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 x3 (tinyImmutable_block_412_stack (ee := ee) (x1 := x1) (R := R)) mem aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (tinyImmutable_block_412 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 419. -/
theorem tinyImmutable_block_419 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (h : RD fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) ee g s0 (UInt256.ofNat 419) R mem aw rdata σ k C logs)
    : RDinvalid fork (TinyImmutable.immutableLayout.runtime TinyImmutable.tinyImmutableBytecode immWords) g s0 := by
  let r0 := h
  have d0 := (Examples.TinyImmutable.Bytecode.decodes_code immWords (t := 412) rfl).drop 7 419 rfl
  exact RD.invalid r0 d0.head

end tinyImmutableBlocks
