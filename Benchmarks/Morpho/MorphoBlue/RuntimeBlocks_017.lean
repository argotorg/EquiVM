import Reasoning.Reach
import Reasoning.Immutables
import Benchmarks.Morpho.MorphoBlue.ImmutableCode
import Benchmarks.Morpho.MorphoBlue.Bytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace morphoBlocks

open Reasoning.Immutables
set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `morpho_block_5759_taken`. -/
def morpho_block_5759_taken_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 5759. -/
theorem morpho_block_5759_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 5759) (x0 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 440) (morpho_block_5759_taken_stack (R := R)) mem aw rdata σ (k + 5) (C + ((18))) := by
  let r0 := h
  have d0 := Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 5759) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.callvalue d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 440) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Benchmarks.Morpho.MorphoBlue.Bytecode.jumpdest_code immWords (t := 440) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem morpho_block_5759_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 5759) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 440) (morpho_block_5759_taken_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (morpho_block_5759_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `morpho_block_5759_fallthrough`. -/
def morpho_block_5759_fallthrough_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 5759. -/
theorem morpho_block_5759_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 5759) (x0 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 5766) (morpho_block_5759_fallthrough_stack (R := R)) mem aw rdata σ (k + 5) (C + ((18))) := by
  let r0 := h
  have d0 := Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 5759) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.callvalue d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 440) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem morpho_block_5759_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 5759) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 5766) (morpho_block_5759_fallthrough_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (morpho_block_5759_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `morpho_block_5766_taken`. -/
def morpho_block_5766_taken_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  (((UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639932) + (UInt256.ofNat ee.calldata.size)) :: (UInt256.ofNat 256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 5766. -/
theorem morpho_block_5766_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.slt ((UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639932) + (UInt256.ofNat ee.calldata.size)) (UInt256.ofNat 256)) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 5766) R mem aw rdata σ k C)
    : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 1234) (morpho_block_5766_taken_stack (ee := ee) (R := R)) mem aw rdata σ (k + 9) (C + ((33))) := by
  let r0 := h
  have d0 := (Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 5759) rfl).drop 5 5766 rfl
  have r1 := r0.push2 (UInt256.ofNat 256) d0.head (by evm_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.calldatasize d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pushConst (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639932) (width := 32) (op := .PUSH32) (by decide) d2.head (by evm_ov)
  have d3 := d2.next (Nat.succ 32) rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup2 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.slt d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (UInt256.ofNat 1234) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiT d8.head hcond (Benchmarks.Morpho.MorphoBlue.Bytecode.jumpdest_code immWords (t := 1234) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem morpho_block_5766_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.slt ((UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639932) + (UInt256.ofNat ee.calldata.size)) (UInt256.ofNat 256)) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 5766) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 1234) (morpho_block_5766_taken_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (morpho_block_5766_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `morpho_block_5766_fallthrough`. -/
def morpho_block_5766_fallthrough_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  (((UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639932) + (UInt256.ofNat ee.calldata.size)) :: (UInt256.ofNat 256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 5766. -/
theorem morpho_block_5766_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.slt ((UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639932) + (UInt256.ofNat ee.calldata.size)) (UInt256.ofNat 256)) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 5766) R mem aw rdata σ k C)
    : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 5811) (morpho_block_5766_fallthrough_stack (ee := ee) (R := R)) mem aw rdata σ (k + 9) (C + ((33))) := by
  let r0 := h
  have d0 := (Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 5759) rfl).drop 5 5766 rfl
  have r1 := r0.push2 (UInt256.ofNat 256) d0.head (by evm_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.calldatasize d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pushConst (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639932) (width := 32) (op := .PUSH32) (by decide) d2.head (by evm_ov)
  have d3 := d2.next (Nat.succ 32) rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup2 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.slt d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (UInt256.ofNat 1234) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiNT d8.head hcond (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem morpho_block_5766_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.slt ((UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639932) + (UInt256.ofNat ee.calldata.size)) (UInt256.ofNat 256)) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 5766) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 5811) (morpho_block_5766_fallthrough_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (morpho_block_5766_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `morpho_block_5811_taken`. -/
def morpho_block_5811_taken_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 5811. -/
theorem morpho_block_5811_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.sgt (UInt256.ofNat 160) x0) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 5811) (x0 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 1249) (morpho_block_5811_taken_stack (R := R)) mem aw rdata σ (k + 4) (C + ((19))) := by
  let r0 := h
  have d0 := (Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 5759) rfl).drop 14 5811 rfl
  have r1 := r0.push1 (UInt256.ofNat 160) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.sgt d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 1249) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.jumpiT d3.head hcond (Benchmarks.Morpho.MorphoBlue.Bytecode.jumpdest_code immWords (t := 1249) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r4 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem morpho_block_5811_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.sgt (UInt256.ofNat 160) x0) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 5811) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 1249) (morpho_block_5811_taken_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (morpho_block_5811_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `morpho_block_5811_fallthrough`. -/
def morpho_block_5811_fallthrough_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 5811. -/
theorem morpho_block_5811_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.sgt (UInt256.ofNat 160) x0) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 5811) (x0 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 5818) (morpho_block_5811_fallthrough_stack (R := R)) mem aw rdata σ (k + 4) (C + ((19))) := by
  let r0 := h
  have d0 := (Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 5759) rfl).drop 14 5811 rfl
  have r1 := r0.push1 (UInt256.ofNat 160) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.sgt d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 1249) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.jumpiNT d3.head hcond (by evm_ov)
  exact RD.normalizeCounters r4 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem morpho_block_5811_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.sgt (UInt256.ofNat 160) x0) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 5811) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 5818) (morpho_block_5811_fallthrough_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (morpho_block_5811_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `morpho_block_5818`. -/
def morpho_block_5818_stack {mem : ByteArray} {R : List UInt256} : List UInt256 :=
  ((memLoad (UInt256.ofNat 64) mem) :: (UInt256.ofNat 5829) :: (memLoad (UInt256.ofNat 64) mem) :: R)

/-- Automatically generated RD summary for bytecode block at pc 5818. -/
theorem morpho_block_5818 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 5818) R mem aw rdata σ k C)
    : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 11479) (morpho_block_5818_stack (mem := mem) (R := R)) mem (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata σ (k + 6) (C + ((23) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 5759) rfl).drop 18 5818 rfl
  have r1 := r0.push1 (UInt256.ofNat 64) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := RD.genMload r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 5829) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.dup2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 11479) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jump d5.head (Benchmarks.Morpho.MorphoBlue.Bytecode.jumpdest_code immWords (t := 11479) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem morpho_block_5818_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 5818) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 11479) (morpho_block_5818_stack (mem := mem) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (morpho_block_5818 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `morpho_block_5829`. -/
def morpho_block_5829_stack {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 5837) :: R)

/-- Automatically generated RD summary for bytecode block at pc 5829. -/
theorem morpho_block_5829 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 5829) R mem aw rdata σ k C)
    : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 11354) (morpho_block_5829_stack (R := R)) mem aw rdata σ (k + 4) (C + ((15))) := by
  let r0 := h
  have d0 := Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 5829) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 5837) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push2 (UInt256.ofNat 11354) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.jump d3.head (Benchmarks.Morpho.MorphoBlue.Bytecode.jumpdest_code immWords (t := 11354) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r4 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem morpho_block_5829_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 5829) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 11354) (morpho_block_5829_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (morpho_block_5829 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `morpho_block_5837`. -/
def morpho_block_5837_stack {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 5847) :: x1 :: R)

/-- Final memory for bytecode block summary `morpho_block_5837`. -/
def morpho_block_5837_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem x1.toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 5837. -/
theorem morpho_block_5837 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 5837) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 11424) (morpho_block_5837_stack (x1 := x1) (R := R)) (morpho_block_5837_memory (mem := mem) (x0 := x0) (x1 := x1)) (M aw x1 (⟨32⟩ : UInt256)) rdata σ (k + 6) (C + ((21) + (memExpansionCost aw x1 (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 5837) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 5847) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.push2 (UInt256.ofNat 11424) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jump d5.head (Benchmarks.Morpho.MorphoBlue.Bytecode.jumpdest_code immWords (t := 11424) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem morpho_block_5837_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 5837) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 11424) (morpho_block_5837_stack (x1 := x1) (R := R)) (morpho_block_5837_memory (mem := mem) (x0 := x0) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (morpho_block_5837 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `morpho_block_5847_taken`. -/
def morpho_block_5847_taken_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  (x2 :: x1 :: (UInt256.ofNat 32) :: (x1 + (UInt256.ofNat 32)) :: (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 68).toNat 32)) :: R)

/-- Final memory for bytecode block summary `morpho_block_5847_taken`. -/
def morpho_block_5847_taken_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (x1 + (UInt256.ofNat 32)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 5847. -/
theorem morpho_block_5847_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.sub (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 68).toNat 32)) (UInt256.isZero (UInt256.isZero (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 68).toNat 32))))) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 5847) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 712) (morpho_block_5847_taken_stack (ee := ee) (x1 := x1) (x2 := x2) (R := R)) (morpho_block_5847_taken_memory (mem := mem) (x0 := x0) (x1 := x1)) (M aw (x1 + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) rdata σ (k + 20) (C + ((65) + (memExpansionCost aw (x1 + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 5847) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 32) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.swap1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup2 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.add d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap3 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup4 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := RD.genMstore r9 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (UInt256.ofNat 68) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.calldataload d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.swap4 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup5 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.iszero d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.iszero d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.dup6 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.sub d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.push2 (UInt256.ofNat 712) d18.head (by evm_ov)
  have d19 := d18.next 3 rfl
  have r20 := r19.jumpiT d19.head hcond (Benchmarks.Morpho.MorphoBlue.Bytecode.jumpdest_code immWords (t := 712) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r20 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem morpho_block_5847_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.sub (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 68).toNat 32)) (UInt256.isZero (UInt256.isZero (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 68).toNat 32))))) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 5847) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 712) (morpho_block_5847_taken_stack (ee := ee) (x1 := x1) (x2 := x2) (R := R)) (morpho_block_5847_taken_memory (mem := mem) (x0 := x0) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (morpho_block_5847_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `morpho_block_5847_fallthrough`. -/
def morpho_block_5847_fallthrough_stack {ee : ExecutionEnv} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  (x2 :: x1 :: (UInt256.ofNat 32) :: (x1 + (UInt256.ofNat 32)) :: (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 68).toNat 32)) :: R)

/-- Final memory for bytecode block summary `morpho_block_5847_fallthrough`. -/
def morpho_block_5847_fallthrough_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (x1 + (UInt256.ofNat 32)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 5847. -/
theorem morpho_block_5847_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.sub (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 68).toNat 32)) (UInt256.isZero (UInt256.isZero (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 68).toNat 32))))) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 5847) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 5871) (morpho_block_5847_fallthrough_stack (ee := ee) (x1 := x1) (x2 := x2) (R := R)) (morpho_block_5847_fallthrough_memory (mem := mem) (x0 := x0) (x1 := x1)) (M aw (x1 + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) rdata σ (k + 20) (C + ((65) + (memExpansionCost aw (x1 + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 5847) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 32) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.swap1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup2 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.add d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap3 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup4 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := RD.genMstore r9 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (UInt256.ofNat 68) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.calldataload d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.swap4 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup5 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.iszero d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.iszero d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.dup6 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.sub d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.push2 (UInt256.ofNat 712) d18.head (by evm_ov)
  have d19 := d18.next 3 rfl
  have r20 := r19.jumpiNT d19.head hcond (by evm_ov)
  exact RD.normalizeCounters r20 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem morpho_block_5847_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hcond : (UInt256.sub (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 68).toNat 32)) (UInt256.isZero (UInt256.isZero (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 68).toNat 32))))) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 5847) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 5871) (morpho_block_5847_fallthrough_stack (ee := ee) (x1 := x1) (x2 := x2) (R := R)) (morpho_block_5847_fallthrough_memory (mem := mem) (x0 := x0) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (morpho_block_5847_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `morpho_block_5871_taken`. -/
def morpho_block_5871_taken_stack {ee : ExecutionEnv} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 132).toNat 32)) :: (x1 + (UInt256.ofNat 128)) :: (x1 + (UInt256.ofNat 96)) :: x0 :: x1 :: x2 :: x3 :: (x1 + (UInt256.ofNat 64)) :: R)

/-- Final memory for bytecode block summary `morpho_block_5871_taken`. -/
def morpho_block_5871_taken_memory {ee : ExecutionEnv} {mem : ByteArray} {x1 : UInt256} {x4 : UInt256} : ByteArray :=
  ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 132).toNat 32)).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 100).toNat 32)).toByteArray.write 0 (x4.toByteArray.write 0 mem (x1 + (UInt256.ofNat 64)).toNat 32) (x1 + (UInt256.ofNat 96)).toNat 32) (x1 + (UInt256.ofNat 128)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 5871. -/
theorem morpho_block_5871_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hcond : (UInt256.slt ((UInt256.ofNat ee.calldata.size) + (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639772)) (UInt256.ofNat 96)) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 5871) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6756) (morpho_block_5871_taken_stack (ee := ee) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (morpho_block_5871_taken_memory (ee := ee) (mem := mem) (x1 := x1) (x4 := x4)) (M (M (M aw (x1 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 128)) (⟨32⟩ : UInt256)) rdata σ (k + 29) (C + ((93) + (memExpansionCost aw (x1 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (x1 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (x1 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 128)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 5847) rfl).drop 20 5871 rfl
  have r1 := r0.push1 (UInt256.ofNat 64) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.dup3 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.add d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap5 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup6 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 96) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.dup3 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.add d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (UInt256.ofNat 100) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup2 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := RD.genMstore r12 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (UInt256.ofNat 132) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.calldataload d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push1 (UInt256.ofNat 128) d15.head (by evm_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.dup5 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.add d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.swap1 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.dup1 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.dup3 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := RD.genMstore r21 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.push1 (UInt256.ofNat 96) d22.head (by evm_ov)
  have d23 := d22.next 2 rfl
  have r24 := r23.pushConst (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639772) (width := 32) (op := .PUSH32) (by decide) d23.head (by evm_ov)
  have d24 := d23.next (Nat.succ 32) rfl
  have r25 := r24.calldatasize d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.add d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.slt d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.push2 (UInt256.ofNat 6756) d27.head (by evm_ov)
  have d28 := d27.next 3 rfl
  have r29 := r28.jumpiT d28.head hcond (Benchmarks.Morpho.MorphoBlue.Bytecode.jumpdest_code immWords (t := 6756) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r29 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem morpho_block_5871_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hcond : (UInt256.slt ((UInt256.ofNat ee.calldata.size) + (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639772)) (UInt256.ofNat 96)) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 5871) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6756) (morpho_block_5871_taken_stack (ee := ee) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (morpho_block_5871_taken_memory (ee := ee) (mem := mem) (x1 := x1) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (morpho_block_5871_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `morpho_block_5871_fallthrough`. -/
def morpho_block_5871_fallthrough_stack {ee : ExecutionEnv} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 132).toNat 32)) :: (x1 + (UInt256.ofNat 128)) :: (x1 + (UInt256.ofNat 96)) :: x0 :: x1 :: x2 :: x3 :: (x1 + (UInt256.ofNat 64)) :: R)

/-- Final memory for bytecode block summary `morpho_block_5871_fallthrough`. -/
def morpho_block_5871_fallthrough_memory {ee : ExecutionEnv} {mem : ByteArray} {x1 : UInt256} {x4 : UInt256} : ByteArray :=
  ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 132).toNat 32)).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 100).toNat 32)).toByteArray.write 0 (x4.toByteArray.write 0 mem (x1 + (UInt256.ofNat 64)).toNat 32) (x1 + (UInt256.ofNat 96)).toNat 32) (x1 + (UInt256.ofNat 128)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 5871. -/
theorem morpho_block_5871_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hcond : (UInt256.slt ((UInt256.ofNat ee.calldata.size) + (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639772)) (UInt256.ofNat 96)) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 5871) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 5940) (morpho_block_5871_fallthrough_stack (ee := ee) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (morpho_block_5871_fallthrough_memory (ee := ee) (mem := mem) (x1 := x1) (x4 := x4)) (M (M (M aw (x1 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 128)) (⟨32⟩ : UInt256)) rdata σ (k + 29) (C + ((93) + (memExpansionCost aw (x1 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (x1 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (x1 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) (x1 + (UInt256.ofNat 128)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 5847) rfl).drop 20 5871 rfl
  have r1 := r0.push1 (UInt256.ofNat 64) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.dup3 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.add d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap5 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup6 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 96) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.dup3 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.add d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (UInt256.ofNat 100) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup2 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := RD.genMstore r12 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (UInt256.ofNat 132) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.calldataload d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push1 (UInt256.ofNat 128) d15.head (by evm_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.dup5 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.add d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.swap1 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.dup1 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.dup3 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := RD.genMstore r21 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.push1 (UInt256.ofNat 96) d22.head (by evm_ov)
  have d23 := d22.next 2 rfl
  have r24 := r23.pushConst (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639772) (width := 32) (op := .PUSH32) (by decide) d23.head (by evm_ov)
  have d24 := d23.next (Nat.succ 32) rfl
  have r25 := r24.calldatasize d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.add d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.slt d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.push2 (UInt256.ofNat 6756) d27.head (by evm_ov)
  have d28 := d27.next 3 rfl
  have r29 := r28.jumpiNT d28.head hcond (by evm_ov)
  exact RD.normalizeCounters r29 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem morpho_block_5871_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hcond : (UInt256.slt ((UInt256.ofNat ee.calldata.size) + (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639772)) (UInt256.ofNat 96)) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 5871) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 5940) (morpho_block_5871_fallthrough_stack (ee := ee) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) (morpho_block_5871_fallthrough_memory (ee := ee) (mem := mem) (x1 := x1) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (morpho_block_5871_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `morpho_block_5940`. -/
def morpho_block_5940_stack {mem : ByteArray} {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((memLoad (UInt256.ofNat 64) mem) :: (UInt256.ofNat 5955) :: x0 :: (memLoad (UInt256.ofNat 64) mem) :: (UInt256.ofNat 6004) :: R)

/-- Automatically generated RD summary for bytecode block at pc 5940. -/
theorem morpho_block_5940 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 5940) (x0 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 11507) (morpho_block_5940_stack (mem := mem) (x0 := x0) (R := R)) mem (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata σ (k + 8) (C + ((29) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 5847) rfl).drop 49 5940 rfl
  have r1 := r0.push1 (UInt256.ofNat 64) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := RD.genMload r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 6004) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.swap2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 5955) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.dup3 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 11507) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jump d7.head (Benchmarks.Morpho.MorphoBlue.Bytecode.jumpdest_code immWords (t := 11507) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem morpho_block_5940_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 5940) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 11507) (morpho_block_5940_stack (mem := mem) (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (morpho_block_5940 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `morpho_block_5955`. -/
def morpho_block_5955_stack {ee : ExecutionEnv} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.isZero (UInt256.gt (UInt256.ofNat ee.header.timestamp) x0)) :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R)

/-- Final memory for bytecode block summary `morpho_block_5955`. -/
def morpho_block_5955_memory {mem : ByteArray} {x1 : UInt256} {x7 : UInt256} : ByteArray :=
  ((UInt256.ofNat 52202210384608418486011761823268687924597144129027754648567040468564079280128).toByteArray.write 0 ((UInt256.ofNat 17).toByteArray.write 0 mem x1.toNat 32) (x1 + x7).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 5955. -/
theorem morpho_block_5955 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 5955) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 12097) (morpho_block_5955_stack (ee := ee) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (R := R)) (morpho_block_5955_memory (mem := mem) (x1 := x1) (x7 := x7)) (M (M aw x1 (⟨32⟩ : UInt256)) (x1 + x7) (⟨32⟩ : UInt256)) rdata σ (k + 14) (C + ((44) + (memExpansionCost aw x1 (⟨32⟩ : UInt256)) + (memExpansionCost (M aw x1 (⟨32⟩ : UInt256)) (x1 + x7) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 5955) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 17) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup3 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := RD.genMstore r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.pushConst (UInt256.ofNat 52202210384608418486011761823268687924597144129027754648567040468564079280128) (width := 32) (op := .PUSH32) (by decide) d4.head (by evm_ov)
  have d5 := d4.next (Nat.succ 32) rfl
  have r6 := r5.dup9 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup4 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.add d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := RD.genMstore r8 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.timestamp d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.gt d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.iszero d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push2 (UInt256.ofNat 12097) d12.head (by evm_ov)
  have d13 := d12.next 3 rfl
  have r14 := r13.jump d13.head (Benchmarks.Morpho.MorphoBlue.Bytecode.jumpdest_code immWords (t := 12097) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r14 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem morpho_block_5955_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 5955) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 12097) (morpho_block_5955_stack (ee := ee) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (R := R)) (morpho_block_5955_memory (mem := mem) (x1 := x1) (x7 := x7)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (morpho_block_5955 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `morpho_block_6004`. -/
def morpho_block_6004_stack {ee : ExecutionEnv} {mem : ByteArray} {σ : AccountMap} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {R : List UInt256} : List UInt256 :=
  ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord x7 (UInt256.ofNat 64) ((UInt256.ofNat 7).toByteArray.write 0 ((UInt256.land (memLoad x3 mem) (UInt256.ofNat 1461501637330902918203684832716283019655932542975)).toByteArray.write 0 mem x7.toNat 32) x4.toNat 32)) (⟨0⟩ : UInt256))) :: (UInt256.ofNat 6058) :: (keccakWord x7 (UInt256.ofNat 64) ((UInt256.ofNat 7).toByteArray.write 0 ((UInt256.land (memLoad x3 mem) (UInt256.ofNat 1461501637330902918203684832716283019655932542975)).toByteArray.write 0 mem x7.toNat 32) x4.toNat 32)) :: (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord x7 (UInt256.ofNat 64) ((UInt256.ofNat 7).toByteArray.write 0 ((UInt256.land (memLoad x3 mem) (UInt256.ofNat 1461501637330902918203684832716283019655932542975)).toByteArray.write 0 mem x7.toNat 32) x4.toNat 32)) (⟨0⟩ : UInt256))) :: (memLoad x1 mem) :: (UInt256.ofNat 6120) :: x2 :: x0 :: x1 :: (UInt256.ofNat 1461501637330902918203684832716283019655932542975) :: x3 :: x4 :: x5 :: x6 :: x7 :: R)

/-- Final memory for bytecode block summary `morpho_block_6004`. -/
def morpho_block_6004_memory {mem : ByteArray} {x3 : UInt256} {x4 : UInt256} {x7 : UInt256} : ByteArray :=
  ((UInt256.ofNat 7).toByteArray.write 0 ((UInt256.land (memLoad x3 mem) (UInt256.ofNat 1461501637330902918203684832716283019655932542975)).toByteArray.write 0 mem x7.toNat 32) x4.toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 6004. -/
theorem morpho_block_6004 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 : UInt256} {R : List UInt256}
    (hstack : R.length + 16 ≤ 1024)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6004) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 13051) (morpho_block_6004_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (R := R)) (morpho_block_6004_memory (mem := mem) (x3 := x3) (x4 := x4) (x7 := x7)) (M (M (M (M (M aw x1 (⟨32⟩ : UInt256)) x3 (⟨32⟩ : UInt256)) x7 (⟨32⟩ : UInt256)) x4 (⟨32⟩ : UInt256)) x7 (UInt256.ofNat 64)) rdata σ k' C' := by
  let r0 := h
  have d0 := Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 6004) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := RD.genMload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 6120) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d5.head (by evm_ov)
  have d6 := d5.next 21 rfl
  have r7 := r6.swap5 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup6 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup8 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := RD.genMload r9 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.and d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup12 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := RD.genMstore r12 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (UInt256.ofNat 7) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.dup9 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := RD.genMstore r15 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (UInt256.ofNat 64) d16.head (by evm_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.dup12 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := RD.genKeccak256 r18 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.dup1 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  obtain ⟨_, _, r21⟩ := RD.sload r20 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.swap1 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.push2 (UInt256.ofNat 6058) d22.head (by evm_ov)
  have d23 := d22.next 3 rfl
  have r24 := r23.dup3 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.push2 (UInt256.ofNat 13051) d24.head (by evm_ov)
  have d25 := d24.next 3 rfl
  have r26 := r25.jump d25.head (Benchmarks.Morpho.MorphoBlue.Bytecode.jumpdest_code immWords (t := 13051) rfl rfl) (by evm_ov)
  exact ⟨_, _, r26⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem morpho_block_6004_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 : UInt256} {R : List UInt256}
    (hstack : R.length + 16 ≤ 1024)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6004) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 13051) (morpho_block_6004_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (R := R)) (morpho_block_6004_memory (mem := mem) (x3 := x3) (x4 := x4) (x7 := x7)) aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := morpho_block_6004 hstack h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `morpho_block_6058`. -/
def morpho_block_6058_stack {mem : ByteArray} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((memLoad (UInt256.ofNat 64) mem) :: (UInt256.ofNat 6073) :: x3 :: x2 :: (memLoad (UInt256.ofNat 64) mem) :: R)

/-- Automatically generated RD summary for bytecode block at pc 6058. -/
theorem morpho_block_6058 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6058) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 11507) (morpho_block_6058_stack (mem := mem) (x2 := x2) (x3 := x3) (R := R)) mem (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata (sstoreAccountMap ee.codeOwner σ x1 x0) k' C' := by
  let r0 := h
  have d0 := Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 6058) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  obtain ⟨_, _, r3⟩ := RD.sstore r2 hperm d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 64) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := RD.genMload r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap2 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 6073) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.dup4 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (UInt256.ofNat 11507) d8.head (by evm_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jump d9.head (Benchmarks.Morpho.MorphoBlue.Bytecode.jumpdest_code immWords (t := 11507) rfl rfl) (by evm_ov)
  exact ⟨_, _, r10⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem morpho_block_6058_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6058) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 11507) (morpho_block_6058_stack (mem := mem) (x2 := x2) (x3 := x3) (R := R)) mem aw' rdata (sstoreAccountMap ee.codeOwner σ x1 x0) k' C' := by
  obtain ⟨k0, C0, h0⟩ := morpho_block_6058 hstack hperm h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `morpho_block_6073`. -/
def morpho_block_6073_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {x8 : UInt256} {x9 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.eq x0 x1) :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: R)

/-- Final memory for bytecode block summary `morpho_block_6073`. -/
def morpho_block_6073_memory {mem : ByteArray} {x2 : UInt256} {x9 : UInt256} : ByteArray :=
  ((UInt256.ofNat 47688019310969423947805581323216735338428712860599360121287913556607181520896).toByteArray.write 0 ((UInt256.ofNat 13).toByteArray.write 0 mem x2.toNat 32) (x2 + x9).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 6073. -/
theorem morpho_block_6073 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : UInt256} {R : List UInt256}
    (hstack : R.length + 13 ≤ 1024)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6073) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 12097) (morpho_block_6073_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (R := R)) (morpho_block_6073_memory (mem := mem) (x2 := x2) (x9 := x9)) (M (M aw x2 (⟨32⟩ : UInt256)) (x2 + x9) (⟨32⟩ : UInt256)) rdata σ (k + 12) (C + ((39) + (memExpansionCost aw x2 (⟨32⟩ : UInt256)) + (memExpansionCost (M aw x2 (⟨32⟩ : UInt256)) (x2 + x9) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 6073) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 13) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup4 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := RD.genMstore r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.pushConst (UInt256.ofNat 47688019310969423947805581323216735338428712860599360121287913556607181520896) (width := 32) (op := .PUSH32) (by decide) d4.head (by evm_ov)
  have d5 := d4.next (Nat.succ 32) rfl
  have r6 := r5.dup11 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup5 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.add d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := RD.genMstore r8 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.eq d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push2 (UInt256.ofNat 12097) d10.head (by evm_ov)
  have d11 := d10.next 3 rfl
  have r12 := r11.jump d11.head (Benchmarks.Morpho.MorphoBlue.Bytecode.jumpdest_code immWords (t := 12097) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r12 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem morpho_block_6073_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : UInt256} {R : List UInt256}
    (hstack : R.length + 13 ≤ 1024)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6073) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 12097) (morpho_block_6073_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (R := R)) (morpho_block_6073_memory (mem := mem) (x2 := x2) (x9 := x9)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (morpho_block_6073 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `morpho_block_6120_taken`. -/
def morpho_block_6120_taken_stack {mem : ByteArray} {x0 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {R : List UInt256} : List UInt256 :=
  (((memLoad (UInt256.ofNat 64) mem) + x5) :: x0 :: (UInt256.ofNat 18446744073709551615) :: ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 224)) :: (memLoad (UInt256.ofNat 64) mem) :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R)

/-- Final memory for bytecode block summary `morpho_block_6120_taken`. -/
def morpho_block_6120_taken_memory {mem : ByteArray} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} : ByteArray :=
  ((UInt256.ofNat 192).toByteArray.write 0 ((memLoad x1 ((memLoad x2 ((UInt256.isZero (UInt256.isZero (memLoad x7 ((UInt256.land (memLoad x6 ((UInt256.land (memLoad x4 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32)) x3).toByteArray.write 0 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)).toNat 32)) x3).toByteArray.write 0 ((UInt256.land (memLoad x4 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32)) x3).toByteArray.write 0 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 96)).toNat 32)))).toByteArray.write 0 ((UInt256.land (memLoad x6 ((UInt256.land (memLoad x4 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32)) x3).toByteArray.write 0 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)).toNat 32)) x3).toByteArray.write 0 ((UInt256.land (memLoad x4 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32)) x3).toByteArray.write 0 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 96)).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 128)).toNat 32)).toByteArray.write 0 ((UInt256.isZero (UInt256.isZero (memLoad x7 ((UInt256.land (memLoad x6 ((UInt256.land (memLoad x4 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32)) x3).toByteArray.write 0 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)).toNat 32)) x3).toByteArray.write 0 ((UInt256.land (memLoad x4 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32)) x3).toByteArray.write 0 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 96)).toNat 32)))).toByteArray.write 0 ((UInt256.land (memLoad x6 ((UInt256.land (memLoad x4 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32)) x3).toByteArray.write 0 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)).toNat 32)) x3).toByteArray.write 0 ((UInt256.land (memLoad x4 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32)) x3).toByteArray.write 0 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 96)).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 128)).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 160)).toNat 32)).toByteArray.write 0 ((memLoad x2 ((UInt256.isZero (UInt256.isZero (memLoad x7 ((UInt256.land (memLoad x6 ((UInt256.land (memLoad x4 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32)) x3).toByteArray.write 0 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)).toNat 32)) x3).toByteArray.write 0 ((UInt256.land (memLoad x4 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32)) x3).toByteArray.write 0 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 96)).toNat 32)))).toByteArray.write 0 ((UInt256.land (memLoad x6 ((UInt256.land (memLoad x4 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32)) x3).toByteArray.write 0 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)).toNat 32)) x3).toByteArray.write 0 ((UInt256.land (memLoad x4 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32)) x3).toByteArray.write 0 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 96)).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 128)).toNat 32)).toByteArray.write 0 ((UInt256.isZero (UInt256.isZero (memLoad x7 ((UInt256.land (memLoad x6 ((UInt256.land (memLoad x4 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32)) x3).toByteArray.write 0 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)).toNat 32)) x3).toByteArray.write 0 ((UInt256.land (memLoad x4 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32)) x3).toByteArray.write 0 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 96)).toNat 32)))).toByteArray.write 0 ((UInt256.land (memLoad x6 ((UInt256.land (memLoad x4 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32)) x3).toByteArray.write 0 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)).toNat 32)) x3).toByteArray.write 0 ((UInt256.land (memLoad x4 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32)) x3).toByteArray.write 0 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 96)).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 128)).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 160)).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 192)).toNat 32) (memLoad (UInt256.ofNat 64) mem).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 6120. -/
theorem morpho_block_6120_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 : UInt256} {R : List UInt256}
    (hstack : R.length + 14 ≤ 1024)
    (hcond : (UInt256.lor (UInt256.gt ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 224)) (UInt256.ofNat 18446744073709551615)) (UInt256.lt ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 224)) (memLoad (UInt256.ofNat 64) mem))) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6120) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6709) (morpho_block_6120_taken_stack (mem := mem) (x0 := x0) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (R := R)) (morpho_block_6120_taken_memory (mem := mem) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7)) (M (M (M (M (M (M (M (M (M (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + x5) (⟨32⟩ : UInt256)) x4 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) x6 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) x7 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 128)) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 160)) (⟨32⟩ : UInt256)) x1 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 192)) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) rdata σ (k + 64) (C + ((197) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + x5) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + x5) (⟨32⟩ : UInt256)) x4 (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + x5) (⟨32⟩ : UInt256)) x4 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + x5) (⟨32⟩ : UInt256)) x4 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) x6 (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + x5) (⟨32⟩ : UInt256)) x4 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) x6 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + x5) (⟨32⟩ : UInt256)) x4 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) x6 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) x7 (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + x5) (⟨32⟩ : UInt256)) x4 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) x6 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) x7 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 128)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + x5) (⟨32⟩ : UInt256)) x4 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) x6 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) x7 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 128)) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + x5) (⟨32⟩ : UInt256)) x4 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) x6 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) x7 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 128)) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 160)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + x5) (⟨32⟩ : UInt256)) x4 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) x6 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) x7 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 128)) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 160)) (⟨32⟩ : UInt256)) x1 (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + x5) (⟨32⟩ : UInt256)) x4 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) x6 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) x7 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 128)) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 160)) (⟨32⟩ : UInt256)) x1 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 192)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + x5) (⟨32⟩ : UInt256)) x4 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) x6 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) x7 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 128)) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 160)) (⟨32⟩ : UInt256)) x1 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 192)) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 6120) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup7 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup4 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.add d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap1 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.pushConst (UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857) (width := 32) (op := .PUSH32) (by decide) d8.head (by evm_ov)
  have d9 := d8.next (Nat.succ 32) rfl
  have r10 := r9.dup3 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := RD.genMstore r10 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup6 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.dup8 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := RD.genMload r13 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.and d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push1 (UInt256.ofNat 64) d15.head (by evm_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.dup6 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.add d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := RD.genMstore r18 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.dup6 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.dup10 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := RD.genMload r21 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.and d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.push1 (UInt256.ofNat 96) d23.head (by evm_ov)
  have d24 := d23.next 2 rfl
  have r25 := r24.dup6 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.add d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := RD.genMstore r26 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.dup10 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := RD.genMload r28 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.iszero d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.iszero d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.push1 (UInt256.ofNat 128) d31.head (by evm_ov)
  have d32 := d31.next 2 rfl
  have r33 := r32.dup6 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.add d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := RD.genMstore r34 d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.dup5 d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := RD.genMload r36 d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.push1 (UInt256.ofNat 160) d37.head (by evm_ov)
  have d38 := d37.next 2 rfl
  have r39 := r38.dup6 d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.add d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := RD.genMstore r40 d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := RD.genMload r41 d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.push1 (UInt256.ofNat 192) d42.head (by evm_ov)
  have d43 := d42.next 2 rfl
  have r44 := r43.dup5 d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.add d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := RD.genMstore r45 d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.push1 (UInt256.ofNat 192) d46.head (by evm_ov)
  have d47 := d46.next 2 rfl
  have r48 := r47.dup4 d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  have r49 := RD.genMstore r48 d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := r49.push1 (UInt256.ofNat 224) d49.head (by evm_ov)
  have d50 := d49.next 2 rfl
  have r51 := r50.dup4 d50.head (by evm_ov)
  have d51 := d50.next 1 rfl
  have r52 := r51.add d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := r52.swap2 d52.head (by evm_ov)
  have d53 := d52.next 1 rfl
  have r54 := r53.pushConst (UInt256.ofNat 18446744073709551615) (width := 8) (op := .PUSH8) (by decide) d53.head (by evm_ov)
  have d54 := d53.next (Nat.succ 8) rfl
  have r55 := r54.swap2 d54.head (by evm_ov)
  have d55 := d54.next 1 rfl
  have r56 := r55.dup5 d55.head (by evm_ov)
  have d56 := d55.next 1 rfl
  have r57 := r56.dup5 d56.head (by evm_ov)
  have d57 := d56.next 1 rfl
  have r58 := r57.lt d57.head (by evm_ov)
  have d58 := d57.next 1 rfl
  have r59 := r58.dup4 d58.head (by evm_ov)
  have d59 := d58.next 1 rfl
  have r60 := r59.dup6 d59.head (by evm_ov)
  have d60 := d59.next 1 rfl
  have r61 := r60.gt d60.head (by evm_ov)
  have d61 := d60.next 1 rfl
  have r62 := r61.or d61.head (by evm_ov)
  have d62 := d61.next 1 rfl
  have r63 := r62.push2 (UInt256.ofNat 6709) d62.head (by evm_ov)
  have d63 := d62.next 3 rfl
  have r64 := r63.jumpiT d63.head hcond (Benchmarks.Morpho.MorphoBlue.Bytecode.jumpdest_code immWords (t := 6709) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r64 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem morpho_block_6120_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 : UInt256} {R : List UInt256}
    (hstack : R.length + 14 ≤ 1024)
    (hcond : (UInt256.lor (UInt256.gt ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 224)) (UInt256.ofNat 18446744073709551615)) (UInt256.lt ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 224)) (memLoad (UInt256.ofNat 64) mem))) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6120) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6709) (morpho_block_6120_taken_stack (mem := mem) (x0 := x0) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (R := R)) (morpho_block_6120_taken_memory (mem := mem) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (morpho_block_6120_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `morpho_block_6120_fallthrough`. -/
def morpho_block_6120_fallthrough_stack {mem : ByteArray} {x0 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {R : List UInt256} : List UInt256 :=
  (((memLoad (UInt256.ofNat 64) mem) + x5) :: x0 :: (UInt256.ofNat 18446744073709551615) :: ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 224)) :: (memLoad (UInt256.ofNat 64) mem) :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R)

/-- Final memory for bytecode block summary `morpho_block_6120_fallthrough`. -/
def morpho_block_6120_fallthrough_memory {mem : ByteArray} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} : ByteArray :=
  ((UInt256.ofNat 192).toByteArray.write 0 ((memLoad x1 ((memLoad x2 ((UInt256.isZero (UInt256.isZero (memLoad x7 ((UInt256.land (memLoad x6 ((UInt256.land (memLoad x4 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32)) x3).toByteArray.write 0 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)).toNat 32)) x3).toByteArray.write 0 ((UInt256.land (memLoad x4 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32)) x3).toByteArray.write 0 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 96)).toNat 32)))).toByteArray.write 0 ((UInt256.land (memLoad x6 ((UInt256.land (memLoad x4 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32)) x3).toByteArray.write 0 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)).toNat 32)) x3).toByteArray.write 0 ((UInt256.land (memLoad x4 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32)) x3).toByteArray.write 0 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 96)).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 128)).toNat 32)).toByteArray.write 0 ((UInt256.isZero (UInt256.isZero (memLoad x7 ((UInt256.land (memLoad x6 ((UInt256.land (memLoad x4 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32)) x3).toByteArray.write 0 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)).toNat 32)) x3).toByteArray.write 0 ((UInt256.land (memLoad x4 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32)) x3).toByteArray.write 0 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 96)).toNat 32)))).toByteArray.write 0 ((UInt256.land (memLoad x6 ((UInt256.land (memLoad x4 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32)) x3).toByteArray.write 0 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)).toNat 32)) x3).toByteArray.write 0 ((UInt256.land (memLoad x4 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32)) x3).toByteArray.write 0 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 96)).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 128)).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 160)).toNat 32)).toByteArray.write 0 ((memLoad x2 ((UInt256.isZero (UInt256.isZero (memLoad x7 ((UInt256.land (memLoad x6 ((UInt256.land (memLoad x4 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32)) x3).toByteArray.write 0 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)).toNat 32)) x3).toByteArray.write 0 ((UInt256.land (memLoad x4 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32)) x3).toByteArray.write 0 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 96)).toNat 32)))).toByteArray.write 0 ((UInt256.land (memLoad x6 ((UInt256.land (memLoad x4 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32)) x3).toByteArray.write 0 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)).toNat 32)) x3).toByteArray.write 0 ((UInt256.land (memLoad x4 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32)) x3).toByteArray.write 0 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 96)).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 128)).toNat 32)).toByteArray.write 0 ((UInt256.isZero (UInt256.isZero (memLoad x7 ((UInt256.land (memLoad x6 ((UInt256.land (memLoad x4 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32)) x3).toByteArray.write 0 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)).toNat 32)) x3).toByteArray.write 0 ((UInt256.land (memLoad x4 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32)) x3).toByteArray.write 0 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 96)).toNat 32)))).toByteArray.write 0 ((UInt256.land (memLoad x6 ((UInt256.land (memLoad x4 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32)) x3).toByteArray.write 0 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)).toNat 32)) x3).toByteArray.write 0 ((UInt256.land (memLoad x4 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32)) x3).toByteArray.write 0 ((UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + x5).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 96)).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 128)).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 160)).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 192)).toNat 32) (memLoad (UInt256.ofNat 64) mem).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 6120. -/
theorem morpho_block_6120_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 : UInt256} {R : List UInt256}
    (hstack : R.length + 14 ≤ 1024)
    (hcond : (UInt256.lor (UInt256.gt ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 224)) (UInt256.ofNat 18446744073709551615)) (UInt256.lt ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 224)) (memLoad (UInt256.ofNat 64) mem))) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6120) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6234) (morpho_block_6120_fallthrough_stack (mem := mem) (x0 := x0) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (R := R)) (morpho_block_6120_fallthrough_memory (mem := mem) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7)) (M (M (M (M (M (M (M (M (M (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + x5) (⟨32⟩ : UInt256)) x4 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) x6 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) x7 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 128)) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 160)) (⟨32⟩ : UInt256)) x1 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 192)) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) rdata σ (k + 64) (C + ((197) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + x5) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + x5) (⟨32⟩ : UInt256)) x4 (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + x5) (⟨32⟩ : UInt256)) x4 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + x5) (⟨32⟩ : UInt256)) x4 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) x6 (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + x5) (⟨32⟩ : UInt256)) x4 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) x6 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + x5) (⟨32⟩ : UInt256)) x4 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) x6 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) x7 (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + x5) (⟨32⟩ : UInt256)) x4 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) x6 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) x7 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 128)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + x5) (⟨32⟩ : UInt256)) x4 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) x6 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) x7 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 128)) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + x5) (⟨32⟩ : UInt256)) x4 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) x6 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) x7 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 128)) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 160)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + x5) (⟨32⟩ : UInt256)) x4 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) x6 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) x7 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 128)) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 160)) (⟨32⟩ : UInt256)) x1 (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + x5) (⟨32⟩ : UInt256)) x4 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) x6 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) x7 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 128)) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 160)) (⟨32⟩ : UInt256)) x1 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 192)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M (M (M (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + x5) (⟨32⟩ : UInt256)) x4 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) x6 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) x7 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 128)) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 160)) (⟨32⟩ : UInt256)) x1 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 192)) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 6120) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup7 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup4 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.add d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap1 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.pushConst (UInt256.ofNat 58716139875033191547423680425660227735028985010655085009261943264615620979857) (width := 32) (op := .PUSH32) (by decide) d8.head (by evm_ov)
  have d9 := d8.next (Nat.succ 32) rfl
  have r10 := r9.dup3 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := RD.genMstore r10 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup6 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.dup8 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := RD.genMload r13 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.and d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push1 (UInt256.ofNat 64) d15.head (by evm_ov)
  have d16 := d15.next 2 rfl
  have r17 := r16.dup6 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.add d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := RD.genMstore r18 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.dup6 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.dup10 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := RD.genMload r21 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.and d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.push1 (UInt256.ofNat 96) d23.head (by evm_ov)
  have d24 := d23.next 2 rfl
  have r25 := r24.dup6 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.add d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := RD.genMstore r26 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.dup10 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := RD.genMload r28 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.iszero d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.iszero d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.push1 (UInt256.ofNat 128) d31.head (by evm_ov)
  have d32 := d31.next 2 rfl
  have r33 := r32.dup6 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.add d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := RD.genMstore r34 d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.dup5 d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := RD.genMload r36 d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.push1 (UInt256.ofNat 160) d37.head (by evm_ov)
  have d38 := d37.next 2 rfl
  have r39 := r38.dup6 d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.add d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := RD.genMstore r40 d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := RD.genMload r41 d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.push1 (UInt256.ofNat 192) d42.head (by evm_ov)
  have d43 := d42.next 2 rfl
  have r44 := r43.dup5 d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.add d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := RD.genMstore r45 d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.push1 (UInt256.ofNat 192) d46.head (by evm_ov)
  have d47 := d46.next 2 rfl
  have r48 := r47.dup4 d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  have r49 := RD.genMstore r48 d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := r49.push1 (UInt256.ofNat 224) d49.head (by evm_ov)
  have d50 := d49.next 2 rfl
  have r51 := r50.dup4 d50.head (by evm_ov)
  have d51 := d50.next 1 rfl
  have r52 := r51.add d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := r52.swap2 d52.head (by evm_ov)
  have d53 := d52.next 1 rfl
  have r54 := r53.pushConst (UInt256.ofNat 18446744073709551615) (width := 8) (op := .PUSH8) (by decide) d53.head (by evm_ov)
  have d54 := d53.next (Nat.succ 8) rfl
  have r55 := r54.swap2 d54.head (by evm_ov)
  have d55 := d54.next 1 rfl
  have r56 := r55.dup5 d55.head (by evm_ov)
  have d56 := d55.next 1 rfl
  have r57 := r56.dup5 d56.head (by evm_ov)
  have d57 := d56.next 1 rfl
  have r58 := r57.lt d57.head (by evm_ov)
  have d58 := d57.next 1 rfl
  have r59 := r58.dup4 d58.head (by evm_ov)
  have d59 := d58.next 1 rfl
  have r60 := r59.dup6 d59.head (by evm_ov)
  have d60 := d59.next 1 rfl
  have r61 := r60.gt d60.head (by evm_ov)
  have d61 := d60.next 1 rfl
  have r62 := r61.or d61.head (by evm_ov)
  have d62 := d61.next 1 rfl
  have r63 := r62.push2 (UInt256.ofNat 6709) d62.head (by evm_ov)
  have d63 := d62.next 3 rfl
  have r64 := r63.jumpiNT d63.head hcond (by evm_ov)
  exact RD.normalizeCounters r64 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem morpho_block_6120_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 : UInt256} {R : List UInt256}
    (hstack : R.length + 14 ≤ 1024)
    (hcond : (UInt256.lor (UInt256.gt ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 224)) (UInt256.ofNat 18446744073709551615)) (UInt256.lt ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 224)) (memLoad (UInt256.ofNat 64) mem))) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6120) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6234) (morpho_block_6120_fallthrough_stack (mem := mem) (x0 := x0) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (R := R)) (morpho_block_6120_fallthrough_memory (mem := mem) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (morpho_block_6120_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

end morphoBlocks
