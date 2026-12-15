import Reasoning.Reach
import Reasoning.Immutables
import Tests.Pipeline.Vault.ImmutableCode
import Tests.Pipeline.Vault.Bytecode

variable {fork : Ethereum.Fork} {logs : Ethereum.LogSeries}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace vaultBlocks

open Reasoning.Immutables
set_option maxRecDepth 10000

/-- Final memory for bytecode block summary `vault_block_987_fallthrough`. -/
def vault_block_987_fallthrough_memory {ee : ExecutionEnv} {mem : ByteArray} : ByteArray :=
  ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.ofNat ee.source.val).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 987. -/
theorem vault_block_987_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hperm : ee.perm = true)
    (hcond : (UInt256.isZero (UInt256.gt x0 ((tstoreAccountMap ee.codeOwner σ (⟨0⟩ : UInt256) (UInt256.lor (UInt256.ofNat 1) (UInt256.land (UInt256.lnot (UInt256.ofNat 255)) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.tstorage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256)))))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.ofNat ee.source.val).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32)) (⟨0⟩ : UInt256))))) = (UInt256.ofNat 0))
    (h : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 987) (x0 :: R) mem aw rdata σ k C logs)
    : ∃ (k' C' : ℕ), RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1024) (x0 :: R) (vault_block_987_fallthrough_memory (ee := ee) (mem := mem)) (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 64)) rdata (tstoreAccountMap ee.codeOwner σ (⟨0⟩ : UInt256) (UInt256.lor (UInt256.ofNat 1) (UInt256.land (UInt256.lnot (UInt256.ofNat 255)) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.tstorage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256)))))) k' C' logs := by
  let r0 := h
  have d0 := Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 987) rfl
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
  have r14 := r13.caller d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push0 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.swap1 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.dup2 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := RD.genMstore r17 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.push1 (UInt256.ofNat 1) d18.head (by evm_ov)
  have d19 := d18.next 2 rfl
  have r20 := r19.push1 (UInt256.ofNat 32) d19.head (by evm_ov)
  have d20 := d19.next 2 rfl
  have r21 := RD.genMstore r20 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.push1 (UInt256.ofNat 64) d21.head (by evm_ov)
  have d22 := d21.next 2 rfl
  have r23 := r22.swap1 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := RD.genKeccak256 r23 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  obtain ⟨_, _, r25⟩ := RD.sload r24 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.dup2 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.gt d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.iszero d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.push2 (UInt256.ofNat 1078) d28.head (by evm_ov)
  have d29 := d28.next 3 rfl
  have r30 := r29.jumpiNT d29.head hcond (by evm_ov)
  exact ⟨_, _, r30⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_987_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hperm : ee.perm = true)
    (hcond : (UInt256.isZero (UInt256.gt x0 ((tstoreAccountMap ee.codeOwner σ (⟨0⟩ : UInt256) (UInt256.lor (UInt256.ofNat 1) (UInt256.land (UInt256.lnot (UInt256.ofNat 255)) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.tstorage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256)))))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.ofNat ee.source.val).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32)) (⟨0⟩ : UInt256))))) = (UInt256.ofNat 0))
    (h : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 987) (x0 :: R) mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1024) (x0 :: R) (vault_block_987_fallthrough_memory (ee := ee) (mem := mem)) aw' rdata (tstoreAccountMap ee.codeOwner σ (⟨0⟩ : UInt256) (UInt256.lor (UInt256.ofNat 1) (UInt256.land (UInt256.lnot (UInt256.ofNat 255)) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.tstorage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256)))))) k' C' logs := by
  obtain ⟨k0, C0, h0⟩ := vault_block_987_fallthrough hstack hperm hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vault_block_1024`. -/
def vault_block_1024_stack {mem : ByteArray} {R : List UInt256} : List UInt256 :=
  (((UInt256.ofNat 100) + (memLoad (UInt256.ofNat 64) mem)) :: R)

/-- Final memory for bytecode block summary `vault_block_1024`. -/
def vault_block_1024_memory {mem : ByteArray} : ByteArray :=
  ((UInt256.shiftLeft (UInt256.ofNat 8157363277298032243430218653) (UInt256.ofNat 162)).toByteArray.write 0 ((UInt256.ofNat 12).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 4594637) (UInt256.ofNat 229)).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 36)).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 68)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 1024. -/
theorem vault_block_1024 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1024) R mem aw rdata σ k C logs)
    : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 535) (vault_block_1024_stack (mem := mem) (R := R)) (vault_block_1024_memory (mem := mem)) (M (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 36)) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 68)) (⟨32⟩ : UInt256)) rdata σ (k + 28) (C + ((89) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 36)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 36)) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 68)) (⟨32⟩ : UInt256)))) logs := by
  let r0 := h
  have d0 := (Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 987) rfl).drop 30 1024 rfl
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
  have r13 := r12.push1 (UInt256.ofNat 12) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.push1 (UInt256.ofNat 36) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.dup3 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.add d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := RD.genMstore r16 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.pushConst (UInt256.ofNat 8157363277298032243430218653) (width := 12) (op := .PUSH12) (by decide) d17.head (by evm_ov)
  have d18 := d17.next (Nat.succ 12) rfl
  have r19 := r18.push1 (UInt256.ofNat 162) d18.head (by evm_ov)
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
  have d26 := d25.next 1 rfl
  have r27 := r26.push2 (UInt256.ofNat 535) d26.head (by evm_ov)
  have d27 := d26.next 3 rfl
  have r28 := r27.jump d27.head (Tests.Pipeline.Vault.Bytecode.jumpdest_code immWords (t := 535) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r28 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_1024_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1024) R mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 535) (vault_block_1024_stack (mem := mem) (R := R)) (vault_block_1024_memory (mem := mem)) aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_1024 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vault_block_1078`. -/
def vault_block_1078_stack {ee : ExecutionEnv} {mem : ByteArray} {σ : AccountMap} {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.ofNat ee.source.val).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32)) (⟨0⟩ : UInt256))) :: x0 :: (UInt256.ofNat 1108) :: (⟨0⟩ : UInt256) :: (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.ofNat ee.source.val).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32)) :: x0 :: x0 :: R)

/-- Final memory for bytecode block summary `vault_block_1078`. -/
def vault_block_1078_memory {ee : ExecutionEnv} {mem : ByteArray} : ByteArray :=
  ((UInt256.ofNat 1).toByteArray.write 0 ((UInt256.ofNat ee.source.val).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 1078. -/
theorem vault_block_1078 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1078) (x0 :: R) mem aw rdata σ k C logs)
    : ∃ (k' C' : ℕ), RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 2213) (vault_block_1078_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (R := R)) (vault_block_1078_memory (ee := ee) (mem := mem)) (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 64)) rdata σ k' C' logs := by
  let r0 := h
  have d0 := Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 1078) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.caller d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 1) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push1 (UInt256.ofNat 32) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := RD.genMstore r8 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (UInt256.ofNat 64) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.dup2 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := RD.genKeccak256 r11 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.dup1 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  obtain ⟨_, _, r14⟩ := RD.sload r13 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup4 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.swap3 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.swap1 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.push2 (UInt256.ofNat 1108) d17.head (by evm_ov)
  have d18 := d17.next 3 rfl
  have r19 := r18.swap1 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.dup5 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.swap1 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.push2 (UInt256.ofNat 2213) d21.head (by evm_ov)
  have d22 := d21.next 3 rfl
  have r23 := r22.jump d22.head (Tests.Pipeline.Vault.Bytecode.jumpdest_code immWords (t := 2213) rfl rfl) (by evm_ov)
  exact ⟨_, _, r23⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_1078_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1078) (x0 :: R) mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 2213) (vault_block_1078_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (R := R)) (vault_block_1078_memory (ee := ee) (mem := mem)) aw' rdata σ k' C' logs := by
  obtain ⟨k0, C0, h0⟩ := vault_block_1078 hstack h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vault_block_1108`. -/
def vault_block_1108_stack {ee : ExecutionEnv} {σ : AccountMap} {x0 : UInt256} {x2 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  (((sstoreAccountMap ee.codeOwner σ x2 x0).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 3) (⟨0⟩ : UInt256))) :: x4 :: (UInt256.ofNat 1132) :: (⟨0⟩ : UInt256) :: (UInt256.ofNat 3) :: x4 :: x4 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1108. -/
theorem vault_block_1108 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1108) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C logs)
    : ∃ (k' C' : ℕ), RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 2213) (vault_block_1108_stack (ee := ee) (σ := σ) (x0 := x0) (x2 := x2) (x4 := x4) (R := R)) mem aw rdata (sstoreAccountMap ee.codeOwner σ x2 x0) k' C' logs := by
  let r0 := h
  have d0 := Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 1108) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap3 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  obtain ⟨_, _, r7⟩ := RD.sstore r6 hperm d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.pop d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup1 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (UInt256.ofNat 3) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.push0 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup3 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.dup3 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  obtain ⟨_, _, r14⟩ := RD.sload r13 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 1132) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.swap2 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.swap1 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.push2 (UInt256.ofNat 2213) d17.head (by evm_ov)
  have d18 := d17.next 3 rfl
  have r19 := r18.jump d18.head (Tests.Pipeline.Vault.Bytecode.jumpdest_code immWords (t := 2213) rfl rfl) (by evm_ov)
  exact ⟨_, _, r19⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_1108_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1108) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 2213) (vault_block_1108_stack (ee := ee) (σ := σ) (x0 := x0) (x2 := x2) (x4 := x4) (R := R)) mem aw' rdata (sstoreAccountMap ee.codeOwner σ x2 x0) k' C' logs := by
  obtain ⟨k0, C0, h0⟩ := vault_block_1108 hstack hperm h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vault_block_1132`. -/
def vault_block_1132_stack {ee : ExecutionEnv} {mem : ByteArray} {σ : AccountMap} {x0 : UInt256} {x2 : UInt256} {x4 : UInt256} {R : List UInt256} {gasWord0 : UInt256} : List UInt256 :=
  (gasWord0 :: (UInt256.land ((sstoreAccountMap ee.codeOwner σ x2 x0).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256))) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))) :: (⟨0⟩ : UInt256) :: (memLoad (UInt256.ofNat 64) (x4.toByteArray.write 0 ((UInt256.ofNat ee.source.val).toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 2835717307) (UInt256.ofNat 224)).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 36)).toNat 32)) :: (UInt256.sub ((UInt256.ofNat 68) + (memLoad (UInt256.ofNat 64) mem)) (memLoad (UInt256.ofNat 64) (x4.toByteArray.write 0 ((UInt256.ofNat ee.source.val).toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 2835717307) (UInt256.ofNat 224)).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 36)).toNat 32))) :: (memLoad (UInt256.ofNat 64) (x4.toByteArray.write 0 ((UInt256.ofNat ee.source.val).toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 2835717307) (UInt256.ofNat 224)).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 36)).toNat 32)) :: (UInt256.ofNat 32) :: ((UInt256.ofNat 68) + (memLoad (UInt256.ofNat 64) mem)) :: (UInt256.ofNat 2835717307) :: (UInt256.land ((sstoreAccountMap ee.codeOwner σ x2 x0).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256))) (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))) :: x4 :: R)

/-- Final memory for bytecode block summary `vault_block_1132`. -/
def vault_block_1132_memory {ee : ExecutionEnv} {mem : ByteArray} {x4 : UInt256} : ByteArray :=
  (x4.toByteArray.write 0 ((UInt256.ofNat ee.source.val).toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 2835717307) (UInt256.ofNat 224)).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 36)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 1132. -/
theorem vault_block_1132 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1132) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C logs)
    : ∃ (gasWord0 : UInt256) (k' C' : ℕ), RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1199) (vault_block_1132_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x2 := x2) (x4 := x4) (R := R) (gasWord0 := gasWord0)) (vault_block_1132_memory (ee := ee) (mem := mem) (x4 := x4)) (M (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 36)) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata (sstoreAccountMap ee.codeOwner σ x2 x0) k' C' logs := by
  let r0 := h
  have d0 := Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 1132) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  obtain ⟨_, _, r4⟩ := RD.sstore r3 hperm d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.pop d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push0 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  obtain ⟨_, _, r8⟩ := RD.sload r7 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 64) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := RD.genMload r9 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push4 (UInt256.ofNat 2835717307) d10.head (by evm_ov)
  have d11 := d10.next 5 rfl
  have r12 := r11.push1 (UInt256.ofNat 224) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.shl d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup2 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := RD.genMstore r14 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.caller d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (UInt256.ofNat 4) d16.head (by evm_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.dup3 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.add d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := RD.genMstore r19 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push1 (UInt256.ofNat 36) d20.head (by evm_ov)
  have d21 := d20.next 2 rfl
  have r22 := r21.dup2 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.add d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.dup4 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.swap1 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := RD.genMstore r25 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.push1 (UInt256.ofNat 1) d26.head (by evm_ov)
  have d27 := d26.next 2 rfl
  have r28 := r27.push1 (UInt256.ofNat 1) d27.head (by evm_ov)
  have d28 := d27.next 2 rfl
  have r29 := r28.push1 (UInt256.ofNat 160) d28.head (by evm_ov)
  have d29 := d28.next 2 rfl
  have r30 := r29.shl d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.sub d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.swap1 d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.swap2 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.and d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.swap1 d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.push4 (UInt256.ofNat 2835717307) d35.head (by evm_ov)
  have d36 := d35.next 5 rfl
  have r37 := r36.swap1 d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.push1 (UInt256.ofNat 68) d37.head (by evm_ov)
  have d38 := d37.next 2 rfl
  have r39 := r38.add d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.push1 (UInt256.ofNat 32) d39.head (by evm_ov)
  have d40 := d39.next 2 rfl
  have r41 := r40.push1 (UInt256.ofNat 64) d40.head (by evm_ov)
  have d41 := d40.next 2 rfl
  have r42 := RD.genMload r41 d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.dup1 d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.dup4 d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.sub d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := r45.dup2 d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.push0 d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := r47.dup8 d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  have r49 := RD.genGas r48 d48.head (by evm_ov)
  exact ⟨_, _, _, r49⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_1132_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1132) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C logs)
    : ∃ (gasWord0 : UInt256) (aw' : UInt256) (k' C' : ℕ), RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1199) (vault_block_1132_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x2 := x2) (x4 := x4) (R := R) (gasWord0 := gasWord0)) (vault_block_1132_memory (ee := ee) (mem := mem) (x4 := x4)) aw' rdata (sstoreAccountMap ee.codeOwner σ x2 x0) k' C' logs := by
  obtain ⟨gasWord0, k0, C0, h0⟩ := vault_block_1132 hstack hperm h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨gasWord0, _, k', C', h'⟩

/- Unsupported instruction boundary at pc 1199: call (0xf1). No RD transition is asserted. Summaries resume at pc 1200 from a fresh symbolic RD state. -/

/-- Final stack for bytecode block summary `vault_block_1200_taken`. -/
def vault_block_1200_taken_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.isZero x0) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1200. -/
theorem vault_block_1200_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.isZero x0)) ≠ (UInt256.ofNat 0))
    (h : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1200) (x0 :: R) mem aw rdata σ k C logs)
    : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1214) (vault_block_1200_taken_stack (x0 := x0) (R := R)) mem aw rdata σ (k + 5) (C + ((22))) logs := by
  let r0 := h
  have d0 := (Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 1132) rfl).drop 50 1200 rfl
  have r1 := r0.iszero d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.iszero d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 1214) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiT d4.head hcond (Tests.Pipeline.Vault.Bytecode.jumpdest_code immWords (t := 1214) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_1200_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.isZero x0)) ≠ (UInt256.ofNat 0))
    (h : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1200) (x0 :: R) mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1214) (vault_block_1200_taken_stack (x0 := x0) (R := R)) mem aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_1200_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vault_block_1200_fallthrough`. -/
def vault_block_1200_fallthrough_stack {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.isZero x0) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1200. -/
theorem vault_block_1200_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.isZero x0)) = (UInt256.ofNat 0))
    (h : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1200) (x0 :: R) mem aw rdata σ k C logs)
    : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1207) (vault_block_1200_fallthrough_stack (x0 := x0) (R := R)) mem aw rdata σ (k + 5) (C + ((22))) logs := by
  let r0 := h
  have d0 := (Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 1132) rfl).drop 50 1200 rfl
  have r1 := r0.iszero d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.iszero d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push2 (UInt256.ofNat 1214) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jumpiNT d4.head hcond (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_1200_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.isZero x0)) = (UInt256.ofNat 0))
    (h : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1200) (x0 :: R) mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1207) (vault_block_1200_fallthrough_stack (x0 := x0) (R := R)) mem aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_1200_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 1207. -/
theorem vault_block_1207 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1207) R mem aw rdata σ k C logs)
    : RDrev fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) g s0 := by
  let r0 := h
  have d0 := (Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 1132) rfl).drop 55 1207 rfl
  have r1 := r0.returndatasize d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := RD.genReturndatacopy r3 d3.head (by
    have hz : UInt256.ofNat 0 = (⟨0⟩ : UInt256) := by decide
    simpa only [hz] using returnDataCopyFullGuard rdata) (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.returndatasize d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push0 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  exact RD.genRev r6 d6.head (by evm_ov)

/-- Final stack for bytecode block summary `vault_block_1214`. -/
def vault_block_1214_stack {mem : ByteArray} {rdata : ByteArray} {R : List UInt256} : List UInt256 :=
  ((memLoad (UInt256.ofNat 64) mem) :: ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat rdata.size)) :: (UInt256.ofNat 1250) :: R)

/-- Final memory for bytecode block summary `vault_block_1214`. -/
def vault_block_1214_memory {mem : ByteArray} {rdata : ByteArray} : ByteArray :=
  (((memLoad (UInt256.ofNat 64) mem) + (UInt256.land ((UInt256.ofNat rdata.size) + (UInt256.ofNat 31)) (UInt256.lnot (UInt256.ofNat 31)))).toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 1214. -/
theorem vault_block_1214 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1214) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C logs)
    : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 2238) (vault_block_1214_stack (mem := mem) (rdata := rdata) (R := R)) (vault_block_1214_memory (mem := mem) (rdata := rdata)) (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata σ (k + 28) (C + ((81) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)))) logs := by
  let r0 := h
  have d0 := Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 1214) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 64) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := RD.genMload r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.returndatasize d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 31) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.not d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (UInt256.ofNat 31) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.dup3 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.add d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.and d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup3 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.add d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.dup1 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.push1 (UInt256.ofNat 64) d17.head (by evm_ov)
  have d18 := d17.next 2 rfl
  have r19 := RD.genMstore r18 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.pop d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.dup2 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.add d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.swap1 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.push2 (UInt256.ofNat 1250) d23.head (by evm_ov)
  have d24 := d23.next 3 rfl
  have r25 := r24.swap2 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.swap1 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.push2 (UInt256.ofNat 2238) d26.head (by evm_ov)
  have d27 := d26.next 3 rfl
  have r28 := r27.jump d27.head (Tests.Pipeline.Vault.Bytecode.jumpdest_code immWords (t := 2238) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r28 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_1214_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1214) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 2238) (vault_block_1214_stack (mem := mem) (rdata := rdata) (R := R)) (vault_block_1214_memory (mem := mem) (rdata := rdata)) aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_1214 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vault_block_1250_taken`. -/
def vault_block_1250_taken_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 1250. -/
theorem vault_block_1250_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : x0 ≠ (UInt256.ofNat 0))
    (h : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1250) (x0 :: R) mem aw rdata σ k C logs)
    : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1278) (vault_block_1250_taken_stack (R := R)) mem aw rdata σ (k + 3) (C + ((14))) logs := by
  let r0 := h
  have d0 := Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 1250) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 1278) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiT d2.head hcond (Tests.Pipeline.Vault.Bytecode.jumpdest_code immWords (t := 1278) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_1250_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : x0 ≠ (UInt256.ofNat 0))
    (h : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1250) (x0 :: R) mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1278) (vault_block_1250_taken_stack (R := R)) mem aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_1250_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vault_block_1250_fallthrough`. -/
def vault_block_1250_fallthrough_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 1250. -/
theorem vault_block_1250_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : x0 = (UInt256.ofNat 0))
    (h : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1250) (x0 :: R) mem aw rdata σ k C logs)
    : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1255) (vault_block_1250_fallthrough_stack (R := R)) mem aw rdata σ (k + 3) (C + ((14))) logs := by
  let r0 := h
  have d0 := Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 1250) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 1278) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiNT d2.head hcond (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_1250_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : x0 = (UInt256.ofNat 0))
    (h : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1250) (x0 :: R) mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1255) (vault_block_1250_fallthrough_stack (R := R)) mem aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_1250_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vault_block_1255`. -/
def vault_block_1255_stack {mem : ByteArray} {R : List UInt256} : List UInt256 :=
  (((UInt256.ofNat 4) + (memLoad (UInt256.ofNat 64) mem)) :: (UInt256.ofNat 535) :: R)

/-- Final memory for bytecode block summary `vault_block_1255`. -/
def vault_block_1255_memory {mem : ByteArray} : ByteArray :=
  ((UInt256.shiftLeft (UInt256.ofNat 4594637) (UInt256.ofNat 229)).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 1255. -/
theorem vault_block_1255 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1255) R mem aw rdata σ k C logs)
    : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 2269) (vault_block_1255_stack (mem := mem) (R := R)) (vault_block_1255_memory (mem := mem)) (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) rdata σ (k + 13) (C + ((44) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)))) logs := by
  let r0 := h
  have d0 := (Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 1250) rfl).drop 3 1255 rfl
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
  have r12 := r11.push2 (UInt256.ofNat 2269) d11.head (by evm_ov)
  have d12 := d11.next 3 rfl
  have r13 := r12.jump d12.head (Tests.Pipeline.Vault.Bytecode.jumpdest_code immWords (t := 2269) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r13 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_1255_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1255) R mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 2269) (vault_block_1255_stack (mem := mem) (R := R)) (vault_block_1255_memory (mem := mem)) aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_1255 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vault_block_1278`. -/
def vault_block_1278_stack {R : List UInt256} : List UInt256 :=
  R

/-- Final memory for bytecode block summary `vault_block_1278`. -/
def vault_block_1278_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  (x0.toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 1278. -/
theorem vault_block_1278 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hperm : ee.perm = true)
    (hvalid : (D_J (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) 0).contains x1 = true)
    (h : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1278) (x0 :: x1 :: R) mem aw rdata σ k C logs)
    : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 x1 (vault_block_1278_stack (R := R)) (vault_block_1278_memory (mem := mem) (x0 := x0)) (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) (x0.toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32)) (UInt256.sub ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) mem)) (memLoad (UInt256.ofNat 64) (x0.toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32)))) rdata (tstoreAccountMap ee.codeOwner σ (⟨0⟩ : UInt256) (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.tstorage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256))) (UInt256.lnot (UInt256.ofNat 255)))) (k + 30) (C + ((80) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) (x0.toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32)) (UInt256.sub ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) mem)) (memLoad (UInt256.ofNat 64) (x0.toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32)))) + (375 + 8 * (UInt256.sub ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) mem)) (memLoad (UInt256.ofNat 64) (x0.toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32))).toNat + 2 * 375) + (Ctload) + (Ctstore))) (logs.push (logEntry ee #[(UInt256.ofNat 61653871931129225497400619673525043252581014578873288143200065866771265110884), (UInt256.ofNat ee.source.val)] (x0.toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) (memLoad (UInt256.ofNat 64) (x0.toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32)) (UInt256.sub ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) mem)) (memLoad (UInt256.ofNat 64) (x0.toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32))))) := by
  let r0 := h
  have d0 := Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 1278) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.caller d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap1 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.pushConst (UInt256.ofNat 61653871931129225497400619673525043252581014578873288143200065866771265110884) (width := 32) (op := .PUSH32) (by decide) d8.head (by evm_ov)
  have d9 := d8.next (Nat.succ 32) rfl
  have r10 := r9.swap1 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (UInt256.ofNat 32) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.add d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 64) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := RD.genMload r13 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup1 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.swap2 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.sub d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.swap1 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := RD.genLog2 r18 d18.head hperm (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.push0 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push1 (UInt256.ofNat 255) d20.head (by evm_ov)
  have d21 := d20.next 2 rfl
  have r22 := r21.not d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.dup2 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.tload d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.and d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.dup2 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.tstore hperm d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.pop d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.pop d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.jump d29.head hvalid (by evm_ov)
  exact RD.normalizeCounters r30 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_1278_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hperm : ee.perm = true)
    (hvalid : (D_J (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) 0).contains x1 = true)
    (h : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1278) (x0 :: x1 :: R) mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 x1 (vault_block_1278_stack (R := R)) (vault_block_1278_memory (mem := mem) (x0 := x0)) aw' rdata (tstoreAccountMap ee.codeOwner σ (⟨0⟩ : UInt256) (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.tstorage.getD (⟨0⟩ : UInt256) (⟨0⟩ : UInt256))) (UInt256.lnot (UInt256.ofNat 255)))) k' C' (logs.push (logEntry ee #[(UInt256.ofNat 61653871931129225497400619673525043252581014578873288143200065866771265110884), (UInt256.ofNat ee.source.val)] (x0.toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) (memLoad (UInt256.ofNat 64) (x0.toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32)) (UInt256.sub ((UInt256.ofNat 32) + (memLoad (UInt256.ofNat 64) mem)) (memLoad (UInt256.ofNat 64) (x0.toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32))))) := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_1278 hstack hperm hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 1344. -/
theorem vault_block_1344_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.land (immWords "owner") (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))) (UInt256.ofNat ee.source.val)) ≠ (UInt256.ofNat 0))
    (h : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1344) R mem aw rdata σ k C logs)
    : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1444) R mem aw rdata σ (k + 12) (C + ((40))) logs := by
  let r0 := h
  have d0 := Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 1344) rfl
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
  have r11 := r10.push2 (UInt256.ofNat 1444) d10.head (by evm_ov)
  have d11 := d10.next 3 rfl
  have r12 := r11.jumpiT d11.head hcond (Tests.Pipeline.Vault.Bytecode.jumpdest_code immWords (t := 1444) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r12 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_1344_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.land (immWords "owner") (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))) (UInt256.ofNat ee.source.val)) ≠ (UInt256.ofNat 0))
    (h : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1344) R mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1444) R mem aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_1344_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 1344. -/
theorem vault_block_1344_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.land (immWords "owner") (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))) (UInt256.ofNat ee.source.val)) = (UInt256.ofNat 0))
    (h : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1344) R mem aw rdata σ k C logs)
    : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1393) R mem aw rdata σ (k + 12) (C + ((40))) logs := by
  let r0 := h
  have d0 := Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 1344) rfl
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
  have r11 := r10.push2 (UInt256.ofNat 1444) d10.head (by evm_ov)
  have d11 := d10.next 3 rfl
  have r12 := r11.jumpiNT d11.head hcond (by evm_ov)
  exact RD.normalizeCounters r12 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_1344_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.eq (UInt256.land (immWords "owner") (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))) (UInt256.ofNat ee.source.val)) = (UInt256.ofNat 0))
    (h : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1344) R mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1393) R mem aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_1344_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vault_block_1393`. -/
def vault_block_1393_stack {mem : ByteArray} {R : List UInt256} : List UInt256 :=
  (((UInt256.ofNat 100) + (memLoad (UInt256.ofNat 64) mem)) :: R)

/-- Final memory for bytecode block summary `vault_block_1393`. -/
def vault_block_1393_memory {mem : ByteArray} : ByteArray :=
  ((UInt256.shiftLeft (UInt256.ofNat 1018586463903338148537) (UInt256.ofNat 185)).toByteArray.write 0 ((UInt256.ofNat 9).toByteArray.write 0 ((UInt256.ofNat 32).toByteArray.write 0 ((UInt256.shiftLeft (UInt256.ofNat 4594637) (UInt256.ofNat 229)).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 36)).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 68)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 1393. -/
theorem vault_block_1393 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1393) R mem aw rdata σ k C logs)
    : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 535) (vault_block_1393_stack (mem := mem) (R := R)) (vault_block_1393_memory (mem := mem)) (M (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 36)) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 68)) (⟨32⟩ : UInt256)) rdata σ (k + 28) (C + ((89) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 36)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 36)) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 68)) (⟨32⟩ : UInt256)))) logs := by
  let r0 := h
  have d0 := (Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 1344) rfl).drop 12 1393 rfl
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
  have d26 := d25.next 1 rfl
  have r27 := r26.push2 (UInt256.ofNat 535) d26.head (by evm_ov)
  have d27 := d26.next 3 rfl
  have r28 := r27.jump d27.head (Tests.Pipeline.Vault.Bytecode.jumpdest_code immWords (t := 535) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r28 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_1393_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1393) R mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 535) (vault_block_1393_stack (mem := mem) (R := R)) (vault_block_1393_memory (mem := mem)) aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_1393 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vault_block_1444_taken`. -/
def vault_block_1444_taken_stack {ee : ExecutionEnv} {σ : AccountMap} {R : List UInt256} : List UInt256 :=
  ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256))) :: (UInt256.ofNat 2) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1444. -/
theorem vault_block_1444_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256))) ≠ (UInt256.ofNat 0))
    (h : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1444) R mem aw rdata σ k C logs)
    : ∃ (k' C' : ℕ), RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1461) (vault_block_1444_taken_stack (ee := ee) (σ := σ) (R := R)) mem aw rdata σ k' C' logs := by
  let r0 := h
  have d0 := Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 1444) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 2) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  obtain ⟨_, _, r4⟩ := RD.sload r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 1461) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (Tests.Pipeline.Vault.Bytecode.jumpdest_code immWords (t := 1461) rfl rfl) (by evm_ov)
  exact ⟨_, _, r7⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_1444_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256))) ≠ (UInt256.ofNat 0))
    (h : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1444) R mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1461) (vault_block_1444_taken_stack (ee := ee) (σ := σ) (R := R)) mem aw' rdata σ k' C' logs := by
  obtain ⟨k0, C0, h0⟩ := vault_block_1444_taken hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vault_block_1444_fallthrough`. -/
def vault_block_1444_fallthrough_stack {ee : ExecutionEnv} {σ : AccountMap} {R : List UInt256} : List UInt256 :=
  ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256))) :: (UInt256.ofNat 2) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1444. -/
theorem vault_block_1444_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256))) = (UInt256.ofNat 0))
    (h : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1444) R mem aw rdata σ k C logs)
    : ∃ (k' C' : ℕ), RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1454) (vault_block_1444_fallthrough_stack (ee := ee) (σ := σ) (R := R)) mem aw rdata σ k' C' logs := by
  let r0 := h
  have d0 := Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 1444) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 2) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  obtain ⟨_, _, r4⟩ := RD.sload r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 1461) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond (by evm_ov)
  exact ⟨_, _, r7⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_1444_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (UInt256.ofNat 2) (⟨0⟩ : UInt256))) = (UInt256.ofNat 0))
    (h : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1444) R mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1454) (vault_block_1444_fallthrough_stack (ee := ee) (σ := σ) (R := R)) mem aw' rdata σ k' C' logs := by
  obtain ⟨k0, C0, h0⟩ := vault_block_1444_fallthrough hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vault_block_1454`. -/
def vault_block_1454_stack {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 1461) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1454. -/
theorem vault_block_1454 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1454) R mem aw rdata σ k C logs)
    : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 2310) (vault_block_1454_stack (R := R)) mem aw rdata σ (k + 3) (C + ((14))) logs := by
  let r0 := h
  have d0 := (Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 1444) rfl).drop 7 1454 rfl
  have r1 := r0.push2 (UInt256.ofNat 1461) d0.head (by evm_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.push2 (UInt256.ofNat 2310) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Tests.Pipeline.Vault.Bytecode.jumpdest_code immWords (t := 2310) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_1454_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1454) R mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 2310) (vault_block_1454_stack (R := R)) mem aw' rdata σ k' C' logs := by
  obtain ⟨k', C', h'⟩ := RD.pack (vault_block_1454 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `vault_block_1461`. -/
def vault_block_1461_stack {R : List UInt256} : List UInt256 :=
  R

/-- Final memory for bytecode block summary `vault_block_1461`. -/
def vault_block_1461_memory {mem : ByteArray} {x1 : UInt256} : ByteArray :=
  (x1.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 1461. -/
theorem vault_block_1461 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (hperm : ee.perm = true)
    (hvalid : (D_J (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) 0).contains x2 = true)
    (h : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1461) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C logs)
    : ∃ (k' C' : ℕ), RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 x2 (vault_block_1461_stack (R := R)) (vault_block_1461_memory (mem := mem) (x1 := x1)) (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 32)) rdata (sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner σ ((UInt256.lnot (⟨0⟩ : UInt256)) + (x0 + (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 32) (x1.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32)))) (UInt256.land (UInt256.lnot (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((UInt256.lnot (⟨0⟩ : UInt256)) + (x0 + (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 32) (x1.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32)))) (⟨0⟩ : UInt256))))) x1 ((UInt256.lnot (⟨0⟩ : UInt256)) + x0)) k' C' logs := by
  let r0 := h
  have d0 := Tests.Pipeline.Vault.Bytecode.decodes_code immWords (t := 1461) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup3 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := RD.genMstore r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 32) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.swap1 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := RD.genKeccak256 r7 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup2 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push0 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.not d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.swap1 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup2 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.add d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.dup1 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  obtain ⟨_, _, r17⟩ := RD.sload r16 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.push1 (UInt256.ofNat 1) d17.head (by evm_ov)
  have d18 := d17.next 2 rfl
  have r19 := r18.push1 (UInt256.ofNat 1) d18.head (by evm_ov)
  have d19 := d18.next 2 rfl
  have r20 := r19.push1 (UInt256.ofNat 160) d19.head (by evm_ov)
  have d20 := d19.next 2 rfl
  have r21 := r20.shl d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.sub d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.not d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.and d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.swap1 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  obtain ⟨_, _, r26⟩ := RD.sstore r25 hperm d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.add d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.swap1 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  obtain ⟨_, _, r29⟩ := RD.sstore r28 hperm d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.jump d29.head hvalid (by evm_ov)
  exact ⟨_, _, r30⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem vault_block_1461_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (hperm : ee.perm = true)
    (hvalid : (D_J (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) 0).contains x2 = true)
    (h : RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 (UInt256.ofNat 1461) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C logs)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Tests.Pipeline.Vault.immutableLayout.runtime Tests.Pipeline.Vault.vaultBytecode immWords) ee g s0 x2 (vault_block_1461_stack (R := R)) (vault_block_1461_memory (mem := mem) (x1 := x1)) aw' rdata (sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner σ ((UInt256.lnot (⟨0⟩ : UInt256)) + (x0 + (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 32) (x1.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32)))) (UInt256.land (UInt256.lnot (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1))) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((UInt256.lnot (⟨0⟩ : UInt256)) + (x0 + (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 32) (x1.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32)))) (⟨0⟩ : UInt256))))) x1 ((UInt256.lnot (⟨0⟩ : UInt256)) + x0)) k' C' logs := by
  obtain ⟨k0, C0, h0⟩ := vault_block_1461 hstack hperm hvalid h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

end vaultBlocks
