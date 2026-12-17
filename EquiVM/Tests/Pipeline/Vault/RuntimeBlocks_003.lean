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

/-- Final stack for bytecode block summary `vault_block_284`. -/
def vault_block_284_stack {ee : ExecutionEnv} {σ : AccountMap} {R : List UInt256} : List UInt256 :=
  ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256))) :: (UInt256.ofNat 195) :: R)

/-- Automatically generated RD summary for bytecode block at pc 284. -/
theorem vault_block_284 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 284) R mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 195) (vault_block_284_stack (ee := ee) (σ := σ) (R := R)) mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := EquiVM.Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 284) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 195) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push1 (UInt256.ofNat 3) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  obtain ⟨_, _, r4⟩ := RD.sload r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.jump d5.head (EquiVM.Tests.Pipeline.Vault.Bytecode.jumpdest_code immWords (t := 195) rfl rfl) (by evm_ov)
  exact ⟨_, _, r6⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_284_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 284) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 195) (vault_block_284_stack (ee := ee) (σ := σ) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := vault_block_284 hstack h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vault_block_293`. -/
def vault_block_293_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 4) :: (UInt256.ofNat ee.calldata.size) :: (UInt256.ofNat 307) :: (UInt256.ofNat 189) :: R)

/-- Automatically generated RD summary for bytecode block at pc 293. -/
theorem vault_block_293 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 293) R mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 2112) (vault_block_293_stack (ee := ee) (R := R)) mem aw rdata σ (k + 7) (C + ((23))) := by
  let r0 := h
  have d0 := EquiVM.Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 293) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 189) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push2 (UInt256.ofNat 307) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.calldatasize d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 4) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push2 (UInt256.ofNat 2112) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jump d6.head (EquiVM.Tests.Pipeline.Vault.Bytecode.jumpdest_code immWords (t := 2112) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_293_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 293) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 2112) (vault_block_293_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_293 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 307. -/
theorem vault_block_307 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 307) R mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 953) R mem aw rdata σ (k + 3) (C + ((12))) := by
  let r0 := h
  have d0 := EquiVM.Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 307) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 953) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (EquiVM.Tests.Pipeline.Vault.Bytecode.jumpdest_code immWords (t := 953) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_307_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 307) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 953) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_307 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vault_block_312`. -/
def vault_block_312_stack {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 189) :: R)

/-- Automatically generated RD summary for bytecode block at pc 312. -/
theorem vault_block_312 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 312) R mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1344) (vault_block_312_stack (R := R)) mem aw rdata σ (k + 4) (C + ((15))) := by
  let r0 := h
  have d0 := EquiVM.Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 312) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 189) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push2 (UInt256.ofNat 1344) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.jump d3.head (EquiVM.Tests.Pipeline.Vault.Bytecode.jumpdest_code immWords (t := 1344) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r4 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_312_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 312) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1344) (vault_block_312_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_312 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vault_block_320`. -/
def vault_block_320_stack {immWords : String → UInt256} {R : List UInt256} : List UInt256 :=
  ((immWords "owner") :: (UInt256.ofNat 359) :: R)

/-- Automatically generated RD summary for bytecode block at pc 320. -/
theorem vault_block_320 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 320) R mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 359) (vault_block_320_stack (immWords := immWords) (R := R)) mem aw rdata σ (k + 5) (C + ((18))) := by
  let r0 := h
  have d0 := EquiVM.Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 320) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 359) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.pushConst (immWords "owner") (width := 32) (op := .PUSH32) (by decide) d2.head (by evm_ov)
  have d3 := d2.next (Nat.succ 32) rfl
  have r4 := r3.dup2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.jump d4.head (EquiVM.Tests.Pipeline.Vault.Bytecode.jumpdest_code immWords (t := 359) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_320_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 320) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 359) (vault_block_320_stack (immWords := immWords) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_320 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vault_block_359`. -/
def vault_block_359_stack {mem : ByteArray} {R : List UInt256} : List UInt256 :=
  (((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) mem)) :: R)

/-- Final memory for bytecode block summary `vault_block_359`. -/
def vault_block_359_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.land x0 (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 359. -/
theorem vault_block_359 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 359) (x0 :: R) mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 205) (vault_block_359_stack (mem := mem) (R := R)) (vault_block_359_memory (mem := mem) (x0 := x0)) (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) rdata σ (k + 17) (C + ((54) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := EquiVM.Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 359) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 1) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.push1 (UInt256.ofNat 1) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push1 (UInt256.ofNat 160) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.shl d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.sub d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.swap1 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap2 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.and d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup2 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := RD.genMstore r12 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (UInt256.ofNat 32) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.add d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.push2 (UInt256.ofNat 205) d15.head (by evm_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.jump d16.head (EquiVM.Tests.Pipeline.Vault.Bytecode.jumpdest_code immWords (t := 205) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r17 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_359_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 359) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 205) (vault_block_359_stack (mem := mem) (R := R)) (vault_block_359_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_359 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vault_block_383`. -/
def vault_block_383_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 4) :: (UInt256.ofNat ee.calldata.size) :: (UInt256.ofNat 397) :: (UInt256.ofNat 189) :: R)

/-- Automatically generated RD summary for bytecode block at pc 383. -/
theorem vault_block_383 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 383) R mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 2112) (vault_block_383_stack (ee := ee) (R := R)) mem aw rdata σ (k + 7) (C + ((23))) := by
  let r0 := h
  have d0 := EquiVM.Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 383) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 189) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push2 (UInt256.ofNat 397) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.calldatasize d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 4) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push2 (UInt256.ofNat 2112) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jump d6.head (EquiVM.Tests.Pipeline.Vault.Bytecode.jumpdest_code immWords (t := 2112) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_383_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 383) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 2112) (vault_block_383_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_383 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 397. -/
theorem vault_block_397 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 397) R mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1495) R mem aw rdata σ (k + 3) (C + ((12))) := by
  let r0 := h
  have d0 := EquiVM.Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 397) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 1495) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (EquiVM.Tests.Pipeline.Vault.Bytecode.jumpdest_code immWords (t := 1495) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_397_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 397) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1495) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_397 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vault_block_402`. -/
def vault_block_402_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 4) :: (UInt256.ofNat ee.calldata.size) :: (UInt256.ofNat 416) :: (UInt256.ofNat 359) :: R)

/-- Automatically generated RD summary for bytecode block at pc 402. -/
theorem vault_block_402 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 402) R mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 2112) (vault_block_402_stack (ee := ee) (R := R)) mem aw rdata σ (k + 7) (C + ((23))) := by
  let r0 := h
  have d0 := EquiVM.Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 402) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 359) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.push2 (UInt256.ofNat 416) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.calldatasize d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 4) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push2 (UInt256.ofNat 2112) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jump d6.head (EquiVM.Tests.Pipeline.Vault.Bytecode.jumpdest_code immWords (t := 2112) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_402_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 402) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 2112) (vault_block_402_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_402 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 416. -/
theorem vault_block_416 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 416) R mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 2027) R mem aw rdata σ (k + 3) (C + ((12))) := by
  let r0 := h
  have d0 := EquiVM.Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 416) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 2027) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (EquiVM.Tests.Pipeline.Vault.Bytecode.jumpdest_code immWords (t := 2027) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_416_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 416) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 2027) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_416 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vault_block_421`. -/
def vault_block_421_stack {ee : ExecutionEnv} {σ : AccountMap} {R : List UInt256} : List UInt256 :=
  ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256)))) :: (UInt256.ofNat 359) :: R)

/-- Automatically generated RD summary for bytecode block at pc 421. -/
theorem vault_block_421 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 421) R mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 359) (vault_block_421_stack (ee := ee) (σ := σ) (R := R)) mem aw rdata σ k' C' := by
  let r0 := h
  have d0 := EquiVM.Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 421) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  obtain ⟨_, _, r3⟩ := RD.sload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 359) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.swap1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 1) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.push1 (UInt256.ofNat 1) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push1 (UInt256.ofNat 160) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.shl d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.sub d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.and d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup2 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.jump d12.head (EquiVM.Tests.Pipeline.Vault.Bytecode.jumpdest_code immWords (t := 359) rfl rfl) (by evm_ov)
  exact ⟨_, _, r13⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_421_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 421) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 359) (vault_block_421_stack (ee := ee) (σ := σ) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := vault_block_421 hstack h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 439. -/
theorem vault_block_439_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.land (immWords "owner") (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))) (UInt256.ofNat ee.source.val)) ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 439) R mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 544) R mem aw rdata σ (k + 12) (C + ((40))) := by
  let r0 := h
  have d0 := EquiVM.Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 439) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.caller d1.head (by evm_ov)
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
  have r8 := r7.pushConst (immWords "owner") (width := 32) (op := .PUSH32) (by decide) d7.head (by evm_ov)
  have d8 := d7.next (Nat.succ 32) rfl
  have r9 := r8.and d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.eq d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push2 (UInt256.ofNat 544) d10.head (by evm_ov)
  have d11 := d10.next 3 rfl
  have r12 := r11.jumpiT d11.head hcond (EquiVM.Tests.Pipeline.Vault.Bytecode.jumpdest_code immWords (t := 544) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r12 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_439_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.land (immWords "owner") (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))) (UInt256.ofNat ee.source.val)) ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 439) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 544) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_439_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 439. -/
theorem vault_block_439_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.land (immWords "owner") (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))) (UInt256.ofNat ee.source.val)) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 439) R mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 488) R mem aw rdata σ (k + 12) (C + ((40))) := by
  let r0 := h
  have d0 := EquiVM.Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 439) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.caller d1.head (by evm_ov)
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
  have r8 := r7.pushConst (immWords "owner") (width := 32) (op := .PUSH32) (by decide) d7.head (by evm_ov)
  have d8 := d7.next (Nat.succ 32) rfl
  have r9 := r8.and d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.eq d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push2 (UInt256.ofNat 544) d10.head (by evm_ov)
  have d11 := d10.next 3 rfl
  have r12 := r11.jumpiNT d11.head hcond (by evm_ov)
  exact RD.normalizeCounters r12 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_439_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.land (immWords "owner") (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))) (UInt256.ofNat ee.source.val)) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 439) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 488) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_439_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vault_block_488`. -/
def vault_block_488_stack {mem : ByteArray} {R : List UInt256} : List UInt256 :=
  (((UInt256.ofNat 100) + (memLoad (UInt256.ofNat 64) mem)) :: R)

/-- Final memory for bytecode block summary `vault_block_488`. -/
def vault_block_488_memory {mem : ByteArray} : ByteArray :=
  ((UInt256.shiftLeft (UInt256.ofNat 1018586463903338148537) (UInt256.ofNat 185)).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 4594637) (UInt256.ofNat 229)).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 36)).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 68)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 488. -/
theorem vault_block_488 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 488) R mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 535) (vault_block_488_stack (mem := mem) (R := R)) (vault_block_488_memory (mem := mem)) (M (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 36)) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 68)) (⟨32⟩ : UInt256)) rdata σ (k + 26) (C + ((78) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 36)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 36)) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 68)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 439) rfl).drop 12 488 rfl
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
  have r13 := r12.push1 (UInt256.ofNat 9) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.push1 (UInt256.ofNat 36) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.dup3 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.add d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := RD.genMstore r16 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.pushConst (UInt256.ofNat 1018586463903338148537) (width := 9) (op := .PUSH9) (by decide) d17.head (by evm_ov)
  have d18 := d17.next (Nat.succ 9) rfl
  have r19 := r18.push1 (UInt256.ofNat 185) d18.head (by evm_ov)
  have d19 := d18.next 2 rfl
  have r20 := r19.shl d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push1 (UInt256.ofNat 68) d20.head (by evm_ov)
  have d21 := d20.next 2 rfl
  have r22 := r21.dup3 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.add d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := RD.genMstore r23 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.push1 (UInt256.ofNat 100) d24.head (by evm_ov)
  have d25 := d24.next 2 rfl
  have r26 := r25.add d25.head (by evm_ov)
  exact RD.normalizeCounters r26 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_488_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 488) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 535) (vault_block_488_stack (mem := mem) (R := R)) (vault_block_488_memory (mem := mem)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_488 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 535. -/
theorem vault_block_535 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 535) (x0 :: R) mem aw rdata σ k C)
    : RDrev fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) g s0 := by
  let r0 := h
  have d0 := EquiVM.Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 535) rfl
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
  exact RD.genRev r7 d7.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 544. -/
theorem vault_block_544_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.tstorage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256))) (UInt256.ofNat 255))) ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 544) R mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 578) R mem aw rdata σ (k + 8) (C + ((25) + (Ctload))) := by
  let r0 := h
  have d0 := EquiVM.Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 544) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 255) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push0 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.tload d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.and d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.iszero d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 578) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiT d7.head hcond (EquiVM.Tests.Pipeline.Vault.Bytecode.jumpdest_code immWords (t := 578) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_544_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.tstorage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256))) (UInt256.ofNat 255))) ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 544) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 578) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_544_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 544. -/
theorem vault_block_544_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.tstorage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256))) (UInt256.ofNat 255))) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 544) R mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 555) R mem aw rdata σ (k + 8) (C + ((25) + (Ctload))) := by
  let r0 := h
  have d0 := EquiVM.Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 544) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 255) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push0 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.tload d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.and d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.iszero d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 578) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jumpiNT d7.head hcond (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_544_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.tstorage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256))) (UInt256.ofNat 255))) = (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 544) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 555) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_544_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vault_block_555`. -/
def vault_block_555_stack {mem : ByteArray} {R : List UInt256} : List UInt256 :=
  (((UInt256.ofNat 4) + (memLoad (UInt256.ofNat 64) mem)) :: (UInt256.ofNat 535) :: R)

/-- Final memory for bytecode block summary `vault_block_555`. -/
def vault_block_555_memory {mem : ByteArray} : ByteArray :=
  ((UInt256.shiftLeft (UInt256.ofNat 4594637) (UInt256.ofNat 229)).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 555. -/
theorem vault_block_555 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 555) R mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 2135) (vault_block_555_stack (mem := mem) (R := R)) (vault_block_555_memory (mem := mem)) (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) rdata σ (k + 13) (C + ((44) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 544) rfl).drop 8 555 rfl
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
  have r8 := r7.push1 (UInt256.ofNat 4) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.add d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (UInt256.ofNat 535) d9.head (by evm_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.swap1 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push2 (UInt256.ofNat 2135) d11.head (by evm_ov)
  have d12 := d11.next 3 rfl
  have r13 := r12.jump d12.head (EquiVM.Tests.Pipeline.Vault.Bytecode.jumpdest_code immWords (t := 2135) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r13 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_555_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 555) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 2135) (vault_block_555_stack (mem := mem) (R := R)) (vault_block_555_memory (mem := mem)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_555 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vault_block_578`. -/
def vault_block_578_stack {ee : ExecutionEnv} {mem : ByteArray} {σ : AccountMap} {R : List UInt256} {gasWord0 : UInt256} : List UInt256 :=
  (gasWord0 :: (UInt256.land ((tstoreAccountMap ee.codeOwner σ (⟨0⟩ : UInt256) (UInt256.lor (UInt256.ofNat 1) (UInt256.land (UInt256.lnot (UInt256.ofNat 255)) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.tstorage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256)))))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256))) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))) :: (memLoad (UInt256.ofNat 64) ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 1889567281) (UInt256.ofNat 224)).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)).toNat 32)) :: (UInt256.sub ((UInt256.ofNat 36) + (memLoad (UInt256.ofNat 64) mem)) (memLoad (UInt256.ofNat 64) ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 1889567281) (UInt256.ofNat 224)).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)).toNat 32))) :: (memLoad (UInt256.ofNat 64) ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 1889567281) (UInt256.ofNat 224)).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)).toNat 32)) :: (UInt256.ofNat 32) :: ((UInt256.ofNat 36) + (memLoad (UInt256.ofNat 64) mem)) :: (UInt256.ofNat 1889567281) :: (UInt256.land ((tstoreAccountMap ee.codeOwner σ (⟨0⟩ : UInt256) (UInt256.lor (UInt256.ofNat 1) (UInt256.land (UInt256.lnot (UInt256.ofNat 255)) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.tstorage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256)))))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256))) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))) :: (⟨0⟩ : UInt256) :: R)

/-- Final memory for bytecode block summary `vault_block_578`. -/
def vault_block_578_memory {ee : ExecutionEnv} {mem : ByteArray} : ByteArray :=
  ((UInt256.ofNat ee.codeOwner.val).toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 1889567281) (UInt256.ofNat 224)).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 578. -/
theorem vault_block_578 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 10 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 578) R mem aw rdata σ k C)
    : ∃ (gasWord0 : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 647) (vault_block_578_stack (ee := ee) (mem := mem) (σ := σ) (R := R) (gasWord0 := gasWord0)) (vault_block_578_memory (ee := ee) (mem := mem)) (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata (tstoreAccountMap ee.codeOwner σ (⟨0⟩ : UInt256) (UInt256.lor (UInt256.ofNat 1) (UInt256.land (UInt256.lnot (UInt256.ofNat 255)) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.tstorage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256)))))) k' C' := by
  let r0 := h
  have d0 := EquiVM.Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 578) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 1) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push0 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.tload d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 255) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.not d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.and d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.or d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.swap1 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.tstore hperm d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.pop d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push0 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup1 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  obtain ⟨_, _, r16⟩ := RD.sload r15 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (UInt256.ofNat 64) d16.head (by evm_ov)
  have d17 := d16.next 2 rfl
  have r18 := RD.genMload r17 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.push4 (UInt256.ofNat 1889567281) d18.head (by evm_ov)
  have d19 := d18.next 5 rfl
  have r20 := r19.push1 (UInt256.ofNat 224) d19.head (by evm_ov)
  have d20 := d19.next 2 rfl
  have r21 := r20.shl d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.dup2 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := RD.genMstore r22 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.address d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.push1 (UInt256.ofNat 4) d24.head (by evm_ov)
  have d25 := d24.next 2 rfl
  have r26 := r25.dup3 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.add d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := RD.genMstore r27 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.push1 (UInt256.ofNat 1) d28.head (by evm_ov)
  have d29 := d28.next 2 rfl
  have r30 := r29.push1 (UInt256.ofNat 1) d29.head (by evm_ov)
  have d30 := d29.next 2 rfl
  have r31 := r30.push1 (UInt256.ofNat 160) d30.head (by evm_ov)
  have d31 := d30.next 2 rfl
  have r32 := r31.shl d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.sub d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.swap1 d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.swap2 d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.and d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.swap1 d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.push4 (UInt256.ofNat 1889567281) d37.head (by evm_ov)
  have d38 := d37.next 5 rfl
  have r39 := r38.swap1 d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.push1 (UInt256.ofNat 36) d39.head (by evm_ov)
  have d40 := d39.next 2 rfl
  have r41 := r40.add d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.push1 (UInt256.ofNat 32) d41.head (by evm_ov)
  have d42 := d41.next 2 rfl
  have r43 := r42.push1 (UInt256.ofNat 64) d42.head (by evm_ov)
  have d43 := d42.next 2 rfl
  have r44 := RD.genMload r43 d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.dup1 d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := r45.dup4 d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.sub d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := r47.dup2 d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  have r49 := r48.dup7 d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := RD.genGas r49 d49.head (by evm_ov)
  exact ⟨_, _, _, r50⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_578_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 10 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 578) R mem aw rdata σ k C)
    : ∃ (gasWord0 : UInt256) (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 647) (vault_block_578_stack (ee := ee) (mem := mem) (σ := σ) (R := R) (gasWord0 := gasWord0)) (vault_block_578_memory (ee := ee) (mem := mem)) aw' rdata (tstoreAccountMap ee.codeOwner σ (⟨0⟩ : UInt256) (UInt256.lor (UInt256.ofNat 1) (UInt256.land (UInt256.lnot (UInt256.ofNat 255)) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.tstorage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256)))))) k' C' := by
  obtain ⟨gasWord0, k0, C0, h0⟩ := vault_block_578 hstack hperm h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨gasWord0, _, k', C', h'⟩

/- Unsupported instruction boundary at pc 647: staticcall (0xfa). No RD transition is asserted. Summaries resume at pc 648 from a fresh symbolic RD state. -/

/-- Final stack for bytecode block summary `vault_block_648_taken`. -/
def vault_block_648_taken_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.isZero x0) :: R)

/-- Automatically generated RD summary for bytecode block at pc 648. -/
theorem vault_block_648_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.isZero x0)) ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 648) (x0 :: R) mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 662) (vault_block_648_taken_stack (x0 := x0) (R := R)) mem aw rdata σ (k + 5) (C + ((22))) := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 578) rfl).drop 51 648 rfl
  have r1 := r0.iszero d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.iszero d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 662) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (EquiVM.Tests.Pipeline.Vault.Bytecode.jumpdest_code immWords (t := 662) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_648_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.isZero x0)) ≠ (UInt256.ofNat 0))
    (h : RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 648) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.Vault.immutableLayout.runtime EquiVM.Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 662) (vault_block_648_taken_stack (x0 := x0) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_648_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

end vaultBlocks
