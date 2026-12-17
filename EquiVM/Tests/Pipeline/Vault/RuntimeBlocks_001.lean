import Reasoning.Reach
import Reasoning.Immutables
import EquiVM.Tests.Pipeline.Vault.ImmutableCode
import EquiVM.Tests.Pipeline.Vault.Bytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace vaultBlocks

open Reasoning.Immutables
set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `vault_block_0_taken`. -/
def vault_block_0_taken_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  (ee.weiValue :: R)

/-- Final memory for bytecode block summary `vault_block_0_taken`. -/
def vault_block_0_taken_memory {mem : ByteArray} : ByteArray :=
  ((UInt256.ofNat 128).toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem vault_block_0_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero ee.weiValue) ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 15) (vault_block_0_taken_stack (ee := ee) (R := R)) (vault_block_0_taken_memory (mem := mem)) (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata σ (k + 8) (C + ((30) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := EquiVM.Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 0) rfl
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
  have r8 := r7.jumpiT d7.head hcond (EquiVM.Tests.Pipeline.Vault.Bytecode.jumpdest_code immWords (t := 15) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_0_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero ee.weiValue) ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 15) (vault_block_0_taken_stack (ee := ee) (R := R)) (vault_block_0_taken_memory (mem := mem)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_0_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vault_block_0_fallthrough`. -/
def vault_block_0_fallthrough_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  (ee.weiValue :: R)

/-- Final memory for bytecode block summary `vault_block_0_fallthrough`. -/
def vault_block_0_fallthrough_memory {mem : ByteArray} : ByteArray :=
  ((UInt256.ofNat 128).toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 0. -/
theorem vault_block_0_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero ee.weiValue) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 12) (vault_block_0_fallthrough_stack (ee := ee) (R := R)) (vault_block_0_fallthrough_memory (mem := mem)) (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata σ (k + 8) (C + ((30) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := EquiVM.Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 0) rfl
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
theorem vault_block_0_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero ee.weiValue) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 0) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 12) (vault_block_0_fallthrough_stack (ee := ee) (R := R)) (vault_block_0_fallthrough_memory (mem := mem)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_0_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 12. -/
theorem vault_block_12 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 12) R mem aw rdata σ k C)
    : RDrev fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) g s0 := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 0) rfl).drop 8 12 rfl
  have r1 := r0.push0 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head (by evm_ov)

/-- Final stack for bytecode block summary `vault_block_15_taken`. -/
def vault_block_15_taken_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 15. -/
theorem vault_block_15_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.lt (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 4)) ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 15) (x0 :: R) mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 166) (vault_block_15_taken_stack (R := R)) mem aw rdata σ (k + 7) (C + ((24))) := by
  let r0 := h
  have d0 := EquiVM.Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 15) rfl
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
  have r6 := r5.push2 (UInt256.ofNat 166) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (EquiVM.Tests.Pipeline.Vault.Bytecode.jumpdest_code immWords (t := 166) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_15_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.lt (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 4)) ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 15) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 166) (vault_block_15_taken_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_15_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vault_block_15_fallthrough`. -/
def vault_block_15_fallthrough_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 15. -/
theorem vault_block_15_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.lt (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 4)) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 15) (x0 :: R) mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 25) (vault_block_15_fallthrough_stack (R := R)) mem aw rdata σ (k + 7) (C + ((24))) := by
  let r0 := h
  have d0 := EquiVM.Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 15) rfl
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
  have r6 := r5.push2 (UInt256.ofNat 166) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_15_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.lt (UInt256.ofNat ee.calldata.size) (UInt256.ofNat 4)) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 15) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 25) (vault_block_15_fallthrough_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_15_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vault_block_25_taken`. -/
def vault_block_25_taken_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) (UInt256.ofNat 224)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 25. -/
theorem vault_block_25_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.ofNat 773487949) (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) (UInt256.ofNat 224))) ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 25) R mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 110) (vault_block_25_taken_stack (ee := ee) (R := R)) mem aw rdata σ (k + 9) (C + ((33))) := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 15) rfl).drop 7 25 rfl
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
  have r6 := r5.push4 (UInt256.ofNat 773487949) d5.head (by evm_ov)
  have d6 := d5.next 5 rfl
  have r7 := r6.gt d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (UInt256.ofNat 110) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiT d8.head hcond (EquiVM.Tests.Pipeline.Vault.Bytecode.jumpdest_code immWords (t := 110) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_25_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.ofNat 773487949) (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) (UInt256.ofNat 224))) ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 25) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 110) (vault_block_25_taken_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_25_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vault_block_25_fallthrough`. -/
def vault_block_25_fallthrough_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  ((UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) (UInt256.ofNat 224)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 25. -/
theorem vault_block_25_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.ofNat 773487949) (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) (UInt256.ofNat 224))) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 25) R mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 41) (vault_block_25_fallthrough_stack (ee := ee) (R := R)) mem aw rdata σ (k + 9) (C + ((33))) := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 15) rfl).drop 7 25 rfl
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
  have r6 := r5.push4 (UInt256.ofNat 773487949) d5.head (by evm_ov)
  have d6 := d5.next 5 rfl
  have r7 := r6.gt d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (UInt256.ofNat 110) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiNT d8.head hcond (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_25_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.ofNat 773487949) (UInt256.shiftRight (uInt256OfByteArray (ee.calldata.readBytes (⟨0⟩ : UInt256).toNat 32)) (UInt256.ofNat 224))) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 25) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 41) (vault_block_25_fallthrough_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_25_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 41. -/
theorem vault_block_41_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 773487949) x0) ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 41) (x0 :: R) mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 293) (x0 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 15) rfl).drop 16 41 rfl
  have r1 := r0.dup1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 773487949) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 293) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (EquiVM.Tests.Pipeline.Vault.Bytecode.jumpdest_code immWords (t := 293) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_41_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 773487949) x0) ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 41) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 293) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_41_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 41. -/
theorem vault_block_41_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 773487949) x0) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 41) (x0 :: R) mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 52) (x0 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 15) rfl).drop 16 41 rfl
  have r1 := r0.dup1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 773487949) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 293) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_41_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 773487949) x0) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 41) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 52) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_41_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 52. -/
theorem vault_block_52_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 1311789167) x0) ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 52) (x0 :: R) mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 312) (x0 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 15) rfl).drop 21 52 rfl
  have r1 := r0.dup1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 1311789167) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 312) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (EquiVM.Tests.Pipeline.Vault.Bytecode.jumpdest_code immWords (t := 312) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_52_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 1311789167) x0) ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 52) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 312) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_52_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 52. -/
theorem vault_block_52_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 1311789167) x0) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 52) (x0 :: R) mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 63) (x0 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 15) rfl).drop 21 52 rfl
  have r1 := r0.dup1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 1311789167) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 312) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_52_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 1311789167) x0) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 52) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 63) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_52_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 63. -/
theorem vault_block_63_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 2376452955) x0) ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 63) (x0 :: R) mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 320) (x0 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 15) rfl).drop 26 63 rfl
  have r1 := r0.dup1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 2376452955) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 320) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (EquiVM.Tests.Pipeline.Vault.Bytecode.jumpdest_code immWords (t := 320) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_63_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 2376452955) x0) ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 63) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 320) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_63_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 63. -/
theorem vault_block_63_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 2376452955) x0) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 63) (x0 :: R) mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 74) (x0 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 15) rfl).drop 26 63 rfl
  have r1 := r0.dup1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 2376452955) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 320) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_63_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 2376452955) x0) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 63) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 74) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_63_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 74. -/
theorem vault_block_74_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 3065339685) x0) ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 74) (x0 :: R) mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 383) (x0 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 15) rfl).drop 31 74 rfl
  have r1 := r0.dup1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 3065339685) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 383) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (EquiVM.Tests.Pipeline.Vault.Bytecode.jumpdest_code immWords (t := 383) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_74_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 3065339685) x0) ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 74) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 383) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_74_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 74. -/
theorem vault_block_74_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 3065339685) x0) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 74) (x0 :: R) mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 85) (x0 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 15) rfl).drop 31 74 rfl
  have r1 := r0.dup1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 3065339685) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 383) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_74_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 3065339685) x0) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 74) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 85) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_74_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 85. -/
theorem vault_block_85_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 3836935033) x0) ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 85) (x0 :: R) mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 402) (x0 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 15) rfl).drop 36 85 rfl
  have r1 := r0.dup1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 3836935033) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 402) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (EquiVM.Tests.Pipeline.Vault.Bytecode.jumpdest_code immWords (t := 402) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_85_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 3836935033) x0) ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 85) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 402) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_85_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 85. -/
theorem vault_block_85_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 3836935033) x0) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 85) (x0 :: R) mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 96) (x0 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 15) rfl).drop 36 85 rfl
  have r1 := r0.dup1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 3836935033) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 402) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_85_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 3836935033) x0) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 85) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 96) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_85_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 96. -/
theorem vault_block_96_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 4228666474) x0) ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 96) (x0 :: R) mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 421) (x0 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 15) rfl).drop 41 96 rfl
  have r1 := r0.dup1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 4228666474) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 421) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (EquiVM.Tests.Pipeline.Vault.Bytecode.jumpdest_code immWords (t := 421) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_96_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 4228666474) x0) ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 96) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 421) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_96_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 96. -/
theorem vault_block_96_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 4228666474) x0) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 96) (x0 :: R) mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 107) (x0 :: R) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 15) rfl).drop 41 96 rfl
  have r1 := r0.dup1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 4228666474) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.eq d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 421) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_96_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.ofNat 4228666474) x0) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 96) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 107) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_96_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 107. -/
theorem vault_block_107 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 107) R mem aw rdata σ k C)
    : RDrev fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) g s0 := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 15) rfl).drop 46 107 rfl
  have r1 := r0.push0 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  exact RD.genRev r2 d2.head (by evm_ov)

end vaultBlocks
