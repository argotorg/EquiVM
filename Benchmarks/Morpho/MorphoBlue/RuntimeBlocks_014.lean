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

/-- Final stack for bytecode block summary `morpho_block_4415`. -/
def morpho_block_4415_stack {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 4445) :: (UInt256.ofNat 64) :: (UInt256.ofNat 1461501637330902918203684832716283019655932542975) :: R)

/-- Automatically generated RD summary for bytecode block at pc 4415. -/
theorem morpho_block_4415 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 4415) R mem aw rdata σ k C)
    : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 11424) (morpho_block_4415_stack (R := R)) mem aw rdata σ (k + 5) (C + ((20))) := by
  let r0 := h
  have d0 := (Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 4366) rfl).drop 12 4415 rfl
  have r1 := r0.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d0.head (by evm_ov)
  have d1 := d0.next 21 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push2 (UInt256.ofNat 4445) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.push2 (UInt256.ofNat 11424) d3.head (by evm_ov)
  have d4 := d3.next 3 rfl
  have r5 := r4.jump d4.head (Benchmarks.Morpho.MorphoBlue.Bytecode.jumpdest_code immWords (t := 11424) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem morpho_block_4415_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 4415) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 11424) (morpho_block_4415_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (morpho_block_4415 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 4445. -/
theorem morpho_block_4445 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 4445) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RDret fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) g s0 σ (((UInt256.shiftRight (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((keccakWord (UInt256.ofNat 0) (UInt256.ofNat 64) ((keccakWord x3 x1 ((UInt256.ofNat 2).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)).toByteArray.write 0 mem x3.toNat 32) (UInt256.ofNat 32).toNat 32)).toByteArray.write 0 ((UInt256.land x0 x2).toByteArray.write 0 ((UInt256.ofNat 2).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)).toByteArray.write 0 mem x3.toNat 32) (UInt256.ofNat 32).toNat 32) (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32)) + (UInt256.ofNat 1)) (⟨0⟩ : UInt256))) (UInt256.ofNat 128)).toByteArray.write 0 ((UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((keccakWord (UInt256.ofNat 0) (UInt256.ofNat 64) ((keccakWord x3 x1 ((UInt256.ofNat 2).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)).toByteArray.write 0 mem x3.toNat 32) (UInt256.ofNat 32).toNat 32)).toByteArray.write 0 ((UInt256.land x0 x2).toByteArray.write 0 ((UInt256.ofNat 2).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)).toByteArray.write 0 mem x3.toNat 32) (UInt256.ofNat 32).toNat 32) (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32)) + (UInt256.ofNat 1)) (⟨0⟩ : UInt256))) (UInt256.ofNat 340282366920938463463374607431768211455)).toByteArray.write 0 ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (UInt256.ofNat 0) (UInt256.ofNat 64) ((keccakWord x3 x1 ((UInt256.ofNat 2).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)).toByteArray.write 0 mem x3.toNat 32) (UInt256.ofNat 32).toNat 32)).toByteArray.write 0 ((UInt256.land x0 x2).toByteArray.write 0 ((UInt256.ofNat 2).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)).toByteArray.write 0 mem x3.toNat 32) (UInt256.ofNat 32).toNat 32) (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32)) (⟨0⟩ : UInt256))).toByteArray.write 0 ((keccakWord x3 x1 ((UInt256.ofNat 2).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)).toByteArray.write 0 mem x3.toNat 32) (UInt256.ofNat 32).toNat 32)).toByteArray.write 0 ((UInt256.land x0 x2).toByteArray.write 0 ((UInt256.ofNat 2).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)).toByteArray.write 0 mem x3.toNat 32) (UInt256.ofNat 32).toNat 32) (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32) (memLoad (UInt256.ofNat 64) ((keccakWord x3 x1 ((UInt256.ofNat 2).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)).toByteArray.write 0 mem x3.toNat 32) (UInt256.ofNat 32).toNat 32)).toByteArray.write 0 ((UInt256.land x0 x2).toByteArray.write 0 ((UInt256.ofNat 2).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)).toByteArray.write 0 mem x3.toNat 32) (UInt256.ofNat 32).toNat 32) (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32)).toNat 32) ((memLoad (UInt256.ofNat 64) ((keccakWord x3 x1 ((UInt256.ofNat 2).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)).toByteArray.write 0 mem x3.toNat 32) (UInt256.ofNat 32).toNat 32)).toByteArray.write 0 ((UInt256.land x0 x2).toByteArray.write 0 ((UInt256.ofNat 2).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)).toByteArray.write 0 mem x3.toNat 32) (UInt256.ofNat 32).toNat 32) (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32)) + (UInt256.ofNat 32)).toNat 32) ((memLoad (UInt256.ofNat 64) ((keccakWord x3 x1 ((UInt256.ofNat 2).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)).toByteArray.write 0 mem x3.toNat 32) (UInt256.ofNat 32).toNat 32)).toByteArray.write 0 ((UInt256.land x0 x2).toByteArray.write 0 ((UInt256.ofNat 2).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)).toByteArray.write 0 mem x3.toNat 32) (UInt256.ofNat 32).toNat 32) (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32)) + (UInt256.ofNat 64)).toNat 32).readWithPadding (memLoad (UInt256.ofNat 64) ((keccakWord x3 x1 ((UInt256.ofNat 2).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)).toByteArray.write 0 mem x3.toNat 32) (UInt256.ofNat 32).toNat 32)).toByteArray.write 0 ((UInt256.land x0 x2).toByteArray.write 0 ((UInt256.ofNat 2).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 4).toNat 32)).toByteArray.write 0 mem x3.toNat 32) (UInt256.ofNat 32).toNat 32) (UInt256.ofNat 0).toNat 32) (UInt256.ofNat 32).toNat 32)).toNat (UInt256.ofNat 96).toNat) := by
  let r0 := h
  have d0 := Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 4445) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap3 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 4) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.calldataload d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 2) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push1 (UInt256.ofNat 32) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := RD.genMstore r8 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := RD.genKeccak256 r9 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.swap2 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.and d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 0) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := RD.genMstore r13 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push1 (UInt256.ofNat 32) d14.head (by evm_ov)
  have d15 := d14.next 2 rfl
  have r16 := RD.genMstore r15 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (UInt256.ofNat 96) d16.head (by evm_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.push1 (UInt256.ofNat 64) d17.head (by evm_ov)
  have d18 := d17.next 2 rfl
  have r19 := r18.push1 (UInt256.ofNat 0) d18.head (by evm_ov)
  have d19 := d18.next 2 rfl
  have r20 := RD.genKeccak256 r19 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push1 (UInt256.ofNat 1) d20.head (by evm_ov)
  have d21 := d20.next 2 rfl
  have r22 := r21.dup2 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  obtain ⟨_, _, r23⟩ := RD.sload r22 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.swap2 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.add d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  obtain ⟨_, _, r26⟩ := RD.sload r25 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.push1 (UInt256.ofNat 64) d26.head (by evm_ov)
  have d27 := d26.next 2 rfl
  have r28 := RD.genMload r27 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.swap2 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.dup3 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := RD.genMstore r30 d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.pushConst (UInt256.ofNat 340282366920938463463374607431768211455) (width := 16) (op := .PUSH16) (by decide) d31.head (by evm_ov)
  have d32 := d31.next (Nat.succ 16) rfl
  have r33 := r32.dup2 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.and d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.push1 (UInt256.ofNat 32) d34.head (by evm_ov)
  have d35 := d34.next 2 rfl
  have r36 := r35.dup4 d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.add d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := RD.genMstore r37 d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.push1 (UInt256.ofNat 128) d38.head (by evm_ov)
  have d39 := d38.next 2 rfl
  have r40 := r39.shr d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.push1 (UInt256.ofNat 64) d40.head (by evm_ov)
  have d41 := d40.next 2 rfl
  have r42 := r41.dup3 d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.add d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := RD.genMstore r43 d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  exact RD.genRet r44 d44.head (by evm_ov)

/-- Final stack for bytecode block summary `morpho_block_4519_taken`. -/
def morpho_block_4519_taken_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 4519. -/
theorem morpho_block_4519_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 4519) (x0 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 440) (morpho_block_4519_taken_stack (R := R)) mem aw rdata σ (k + 5) (C + ((18))) := by
  let r0 := h
  have d0 := Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 4519) rfl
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
theorem morpho_block_4519_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 4519) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 440) (morpho_block_4519_taken_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (morpho_block_4519_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `morpho_block_4519_fallthrough`. -/
def morpho_block_4519_fallthrough_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 4519. -/
theorem morpho_block_4519_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 4519) (x0 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 4526) (morpho_block_4519_fallthrough_stack (R := R)) mem aw rdata σ (k + 5) (C + ((18))) := by
  let r0 := h
  have d0 := Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 4519) rfl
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
theorem morpho_block_4519_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 4519) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 4526) (morpho_block_4519_fallthrough_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (morpho_block_4519_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 4526. -/
theorem morpho_block_4526_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.slt ((UInt256.ofNat ee.calldata.size) + (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639932)) x0) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 4526) (x0 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 440) (x0 :: R) mem aw rdata σ (k + 7) (C + ((27))) := by
  let r0 := h
  have d0 := (Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 4519) rfl).drop 5 4526 rfl
  have r1 := r0.dup1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pushConst (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639932) (width := 32) (op := .PUSH32) (by decide) d1.head (by evm_ov)
  have d2 := d1.next (Nat.succ 32) rfl
  have r3 := r2.calldatasize d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.slt d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 440) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (Benchmarks.Morpho.MorphoBlue.Bytecode.jumpdest_code immWords (t := 440) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem morpho_block_4526_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.slt ((UInt256.ofNat ee.calldata.size) + (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639932)) x0) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 4526) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 440) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (morpho_block_4526_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 4526. -/
theorem morpho_block_4526_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.slt ((UInt256.ofNat ee.calldata.size) + (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639932)) x0) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 4526) (x0 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 4567) (x0 :: R) mem aw rdata σ (k + 7) (C + ((27))) := by
  let r0 := h
  have d0 := (Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 4519) rfl).drop 5 4526 rfl
  have r1 := r0.dup1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pushConst (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639932) (width := 32) (op := .PUSH32) (by decide) d1.head (by evm_ov)
  have d2 := d1.next (Nat.succ 32) rfl
  have r3 := r2.calldatasize d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.slt d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 440) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem morpho_block_4526_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.slt ((UInt256.ofNat ee.calldata.size) + (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639932)) x0) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 4526) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 4567) (x0 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (morpho_block_4526_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 4567. -/
theorem morpho_block_4567 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 4567) (x0 :: R) mem aw rdata σ k C)
    : RDret fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) g s0 σ (((UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD x0 (⟨0⟩ : UInt256))) (UInt256.ofNat 1461501637330902918203684832716283019655932542975)).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32).readWithPadding (memLoad (UInt256.ofNat 64) mem).toNat (UInt256.ofNat 32).toNat) := by
  let r0 := h
  have d0 := (Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 4519) rfl).drop 12 4567 rfl
  have r1 := r0.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d0.head (by evm_ov)
  have d1 := d0.next 21 rfl
  have r2 := r1.push1 (UInt256.ofNat 32) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.swap2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  obtain ⟨_, _, r4⟩ := RD.sload r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.and d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 64) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := RD.genMload r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap1 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup2 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := RD.genMstore r9 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  exact RD.genRet r10 d10.head (by evm_ov)

/-- Final stack for bytecode block summary `morpho_block_4600_taken`. -/
def morpho_block_4600_taken_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 4600. -/
theorem morpho_block_4600_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 4600) (x0 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 440) (morpho_block_4600_taken_stack (R := R)) mem aw rdata σ (k + 5) (C + ((18))) := by
  let r0 := h
  have d0 := Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 4600) rfl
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
theorem morpho_block_4600_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 4600) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 440) (morpho_block_4600_taken_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (morpho_block_4600_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `morpho_block_4600_fallthrough`. -/
def morpho_block_4600_fallthrough_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 4600. -/
theorem morpho_block_4600_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 4600) (x0 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 4607) (morpho_block_4600_fallthrough_stack (R := R)) mem aw rdata σ (k + 5) (C + ((18))) := by
  let r0 := h
  have d0 := Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 4600) rfl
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
theorem morpho_block_4600_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 4600) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 4607) (morpho_block_4600_fallthrough_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (morpho_block_4600_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 4607. -/
theorem morpho_block_4607_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.slt ((UInt256.ofNat ee.calldata.size) + (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639932)) (UInt256.ofNat 160)) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 4607) R mem aw rdata σ k C)
    : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 440) R mem aw rdata σ (k + 7) (C + ((27))) := by
  let r0 := h
  have d0 := (Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 4600) rfl).drop 5 4607 rfl
  have r1 := r0.push1 (UInt256.ofNat 160) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.pushConst (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639932) (width := 32) (op := .PUSH32) (by decide) d1.head (by evm_ov)
  have d2 := d1.next (Nat.succ 32) rfl
  have r3 := r2.calldatasize d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.slt d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 440) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiT d6.head hcond (Benchmarks.Morpho.MorphoBlue.Bytecode.jumpdest_code immWords (t := 440) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem morpho_block_4607_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.slt ((UInt256.ofNat ee.calldata.size) + (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639932)) (UInt256.ofNat 160)) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 4607) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 440) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (morpho_block_4607_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 4607. -/
theorem morpho_block_4607_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.slt ((UInt256.ofNat ee.calldata.size) + (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639932)) (UInt256.ofNat 160)) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 4607) R mem aw rdata σ k C)
    : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 4649) R mem aw rdata σ (k + 7) (C + ((27))) := by
  let r0 := h
  have d0 := (Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 4600) rfl).drop 5 4607 rfl
  have r1 := r0.push1 (UInt256.ofNat 160) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.pushConst (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639932) (width := 32) (op := .PUSH32) (by decide) d1.head (by evm_ov)
  have d2 := d1.next (Nat.succ 32) rfl
  have r3 := r2.calldatasize d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.slt d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 440) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.jumpiNT d6.head hcond (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem morpho_block_4607_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hcond : (UInt256.slt ((UInt256.ofNat ee.calldata.size) + (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639932)) (UInt256.ofNat 160)) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 4607) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 4649) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (morpho_block_4607_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `morpho_block_4649`. -/
def morpho_block_4649_stack {ee : ExecutionEnv} {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat ee.calldata.size) :: (UInt256.ofNat 4657) :: R)

/-- Automatically generated RD summary for bytecode block at pc 4649. -/
theorem morpho_block_4649 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 4649) R mem aw rdata σ k C)
    : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 11600) (morpho_block_4649_stack (ee := ee) (R := R)) mem aw rdata σ (k + 4) (C + ((16))) := by
  let r0 := h
  have d0 := (Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 4600) rfl).drop 12 4649 rfl
  have r1 := r0.push2 (UInt256.ofNat 4657) d0.head (by evm_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.calldatasize d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 11600) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.jump d3.head (Benchmarks.Morpho.MorphoBlue.Bytecode.jumpdest_code immWords (t := 11600) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r4 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem morpho_block_4649_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 4649) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 11600) (morpho_block_4649_stack (ee := ee) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (morpho_block_4649 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `morpho_block_4657`. -/
def morpho_block_4657_stack {ee : ExecutionEnv} {mem : ByteArray} {σ : AccountMap} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 4).toByteArray.write 0 ((UInt256.land (memLoad (x0 + (UInt256.ofNat 96)) mem) (UInt256.ofNat 1461501637330902918203684832716283019655932542975)).toByteArray.write 0 mem x1.toNat 32) (UInt256.ofNat 32).toNat 32)) :: (UInt256.ofNat 4725) :: (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord x1 (UInt256.ofNat 64) ((UInt256.ofNat 4).toByteArray.write 0 ((UInt256.land (memLoad (x0 + (UInt256.ofNat 96)) mem) (UInt256.ofNat 1461501637330902918203684832716283019655932542975)).toByteArray.write 0 mem x1.toNat 32) (UInt256.ofNat 32).toNat 32)) (⟨0⟩ : UInt256))) (UInt256.ofNat 255)) :: (memLoad (UInt256.ofNat 64) ((UInt256.ofNat 4).toByteArray.write 0 ((UInt256.land (memLoad (x0 + (UInt256.ofNat 96)) mem) (UInt256.ofNat 1461501637330902918203684832716283019655932542975)).toByteArray.write 0 mem x1.toNat 32) (UInt256.ofNat 32).toNat 32)) :: (UInt256.ofNat 4771) :: (x0 + (UInt256.ofNat 96)) :: (UInt256.ofNat 1461501637330902918203684832716283019655932542975) :: (keccakWord x0 (UInt256.ofNat 160) mem) :: x0 :: (UInt256.ofNat 32) :: x1 :: R)

/-- Final memory for bytecode block summary `morpho_block_4657`. -/
def morpho_block_4657_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} : ByteArray :=
  ((UInt256.ofNat 4).toByteArray.write 0 ((UInt256.land (memLoad (x0 + (UInt256.ofNat 96)) mem) (UInt256.ofNat 1461501637330902918203684832716283019655932542975)).toByteArray.write 0 mem x1.toNat 32) (UInt256.ofNat 32).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 4657. -/
theorem morpho_block_4657 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 12 ≤ 1024)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 4657) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 11507) (morpho_block_4657_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x1 := x1) (R := R)) (morpho_block_4657_memory (mem := mem) (x0 := x0) (x1 := x1)) (M (M (M (M (M (M aw x0 (UInt256.ofNat 160)) (x0 + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) x1 (⟨32⟩ : UInt256)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) x1 (UInt256.ofNat 64)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata σ k' C' := by
  let r0 := h
  have d0 := Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 4657) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 160) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := RD.genKeccak256 r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 96) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.dup2 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.add d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.swap2 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d9.head (by evm_ov)
  have d10 := d9.next 21 rfl
  have r11 := r10.dup1 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := RD.genMload r12 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.and d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup6 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := RD.genMstore r15 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (UInt256.ofNat 32) d16.head (by evm_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.swap4 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.push1 (UInt256.ofNat 4) d18.head (by evm_ov)
  have d19 := d18.next 2 rfl
  have r20 := r19.dup6 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := RD.genMstore r20 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.push2 (UInt256.ofNat 4771) d21.head (by evm_ov)
  have d22 := d21.next 3 rfl
  have r23 := r22.push1 (UInt256.ofNat 255) d22.head (by evm_ov)
  have d23 := d22.next 2 rfl
  have r24 := r23.push1 (UInt256.ofNat 64) d23.head (by evm_ov)
  have d24 := d23.next 2 rfl
  have r25 := r24.dup9 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := RD.genKeccak256 r25 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  obtain ⟨_, _, r27⟩ := RD.sload r26 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.and d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.push1 (UInt256.ofNat 64) d28.head (by evm_ov)
  have d29 := d28.next 2 rfl
  have r30 := RD.genMload r29 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.swap1 d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.push2 (UInt256.ofNat 4725) d31.head (by evm_ov)
  have d32 := d31.next 3 rfl
  have r33 := r32.dup3 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.push2 (UInt256.ofNat 11507) d33.head (by evm_ov)
  have d34 := d33.next 3 rfl
  have r35 := r34.jump d34.head (Benchmarks.Morpho.MorphoBlue.Bytecode.jumpdest_code immWords (t := 11507) rfl rfl) (by evm_ov)
  exact ⟨_, _, r35⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem morpho_block_4657_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 12 ≤ 1024)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 4657) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 11507) (morpho_block_4657_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x1 := x1) (R := R)) (morpho_block_4657_memory (mem := mem) (x0 := x0) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := morpho_block_4657 hstack h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final memory for bytecode block summary `morpho_block_4725`. -/
def morpho_block_4725_memory {mem : ByteArray} {x1 : UInt256} {x7 : UInt256} : ByteArray :=
  ((UInt256.ofNat 33164251714707471531685028710914369538198252872362372732198613325951038128128).toByteArray.write 0 ((UInt256.ofNat 15).toByteArray.write 0 mem x1.toNat 32) (x1 + x7).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 4725. -/
theorem morpho_block_4725 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 4725) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 12097) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) (morpho_block_4725_memory (mem := mem) (x1 := x1) (x7 := x7)) (M (M aw x1 (⟨32⟩ : UInt256)) (x1 + x7) (⟨32⟩ : UInt256)) rdata σ (k + 11) (C + ((36) + (memExpansionCost aw x1 (⟨32⟩ : UInt256)) + (memExpansionCost (M aw x1 (⟨32⟩ : UInt256)) (x1 + x7) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 4725) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 15) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup3 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := RD.genMstore r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.pushConst (UInt256.ofNat 33164251714707471531685028710914369538198252872362372732198613325951038128128) (width := 32) (op := .PUSH32) (by decide) d4.head (by evm_ov)
  have d5 := d4.next (Nat.succ 32) rfl
  have r6 := r5.dup9 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup4 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.add d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := RD.genMstore r8 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (UInt256.ofNat 12097) d9.head (by evm_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jump d10.head (Benchmarks.Morpho.MorphoBlue.Bytecode.jumpdest_code immWords (t := 12097) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r11 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem morpho_block_4725_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 4725) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 12097) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) (morpho_block_4725_memory (mem := mem) (x1 := x1) (x7 := x7)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (morpho_block_4725 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `morpho_block_4771`. -/
def morpho_block_4771_stack {ee : ExecutionEnv} {mem : ByteArray} {σ : AccountMap} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {R : List UInt256} : List UInt256 :=
  ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 5).toByteArray.write 0 ((memLoad (x3 + (UInt256.ofNat 128)) mem).toByteArray.write 0 mem x5.toNat 32) x4.toNat 32)) :: (UInt256.ofNat 4807) :: (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord x5 (UInt256.ofNat 64) ((UInt256.ofNat 5).toByteArray.write 0 ((memLoad (x3 + (UInt256.ofNat 128)) mem).toByteArray.write 0 mem x5.toNat 32) x4.toNat 32)) (⟨0⟩ : UInt256))) (UInt256.ofNat 255)) :: (memLoad (UInt256.ofNat 64) ((UInt256.ofNat 5).toByteArray.write 0 ((memLoad (x3 + (UInt256.ofNat 128)) mem).toByteArray.write 0 mem x5.toNat 32) x4.toNat 32)) :: (UInt256.ofNat 4853) :: (x3 + (UInt256.ofNat 128)) :: x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R)

/-- Final memory for bytecode block summary `morpho_block_4771`. -/
def morpho_block_4771_memory {mem : ByteArray} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} : ByteArray :=
  ((UInt256.ofNat 5).toByteArray.write 0 ((memLoad (x3 + (UInt256.ofNat 128)) mem).toByteArray.write 0 mem x5.toNat 32) x4.toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 4771. -/
theorem morpho_block_4771 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 13 ≤ 1024)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 4771) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 11507) (morpho_block_4771_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (morpho_block_4771_memory (mem := mem) (x3 := x3) (x4 := x4) (x5 := x5)) (M (M (M (M (M aw (x3 + (UInt256.ofNat 128)) (⟨32⟩ : UInt256)) x5 (⟨32⟩ : UInt256)) x4 (⟨32⟩ : UInt256)) x5 (UInt256.ofNat 64)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata σ k' C' := by
  let r0 := h
  have d0 := Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 4771) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 128) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup5 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.add d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genMload r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup8 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := RD.genMstore r7 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 5) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.dup7 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := RD.genMstore r10 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push2 (UInt256.ofNat 4853) d11.head (by evm_ov)
  have d12 := d11.next 3 rfl
  have r13 := r12.push1 (UInt256.ofNat 255) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.push1 (UInt256.ofNat 64) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.dup10 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := RD.genKeccak256 r15 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  obtain ⟨_, _, r17⟩ := RD.sload r16 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.and d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.push1 (UInt256.ofNat 64) d18.head (by evm_ov)
  have d19 := d18.next 2 rfl
  have r20 := RD.genMload r19 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.swap1 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.push2 (UInt256.ofNat 4807) d21.head (by evm_ov)
  have d22 := d21.next 3 rfl
  have r23 := r22.dup3 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.push2 (UInt256.ofNat 11507) d23.head (by evm_ov)
  have d24 := d23.next 3 rfl
  have r25 := r24.jump d24.head (Benchmarks.Morpho.MorphoBlue.Bytecode.jumpdest_code immWords (t := 11507) rfl rfl) (by evm_ov)
  exact ⟨_, _, r25⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem morpho_block_4771_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 13 ≤ 1024)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 4771) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 11507) (morpho_block_4771_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) (morpho_block_4771_memory (mem := mem) (x3 := x3) (x4 := x4) (x5 := x5)) aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := morpho_block_4771 hstack h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final memory for bytecode block summary `morpho_block_4807`. -/
def morpho_block_4807_memory {mem : ByteArray} {x1 : UInt256} {x8 : UInt256} : ByteArray :=
  ((UInt256.ofNat 34510638937915370315515363731873320992723177039537578968211748559238524305408).toByteArray.write 0 ((UInt256.ofNat 16).toByteArray.write 0 mem x1.toNat 32) (x1 + x8).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 4807. -/
theorem morpho_block_4807 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : UInt256} {R : List UInt256}
    (hstack : R.length + 12 ≤ 1024)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 4807) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 12097) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) (morpho_block_4807_memory (mem := mem) (x1 := x1) (x8 := x8)) (M (M aw x1 (⟨32⟩ : UInt256)) (x1 + x8) (⟨32⟩ : UInt256)) rdata σ (k + 11) (C + ((36) + (memExpansionCost aw x1 (⟨32⟩ : UInt256)) + (memExpansionCost (M aw x1 (⟨32⟩ : UInt256)) (x1 + x8) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 4807) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 16) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup3 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := RD.genMstore r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.pushConst (UInt256.ofNat 34510638937915370315515363731873320992723177039537578968211748559238524305408) (width := 32) (op := .PUSH32) (by decide) d4.head (by evm_ov)
  have d5 := d4.next (Nat.succ 32) rfl
  have r6 := r5.dup10 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup4 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.add d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := RD.genMstore r8 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (UInt256.ofNat 12097) d9.head (by evm_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jump d10.head (Benchmarks.Morpho.MorphoBlue.Bytecode.jumpdest_code immWords (t := 12097) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r11 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem morpho_block_4807_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : UInt256} {R : List UInt256}
    (hstack : R.length + 12 ≤ 1024)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 4807) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 12097) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) (morpho_block_4807_memory (mem := mem) (x1 := x1) (x8 := x8)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (morpho_block_4807 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `morpho_block_4853`. -/
def morpho_block_4853_stack {ee : ExecutionEnv} {mem : ByteArray} {σ : AccountMap} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {R : List UInt256} : List UInt256 :=
  ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 3).toByteArray.write 0 (x3.toByteArray.write 0 mem x6.toNat 32) x5.toNat 32)) :: (UInt256.ofNat 4904) :: (UInt256.isZero (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((keccakWord x6 (UInt256.ofNat 64) ((UInt256.ofNat 3).toByteArray.write 0 (x3.toByteArray.write 0 mem x6.toNat 32) x5.toNat 32)) + (UInt256.ofNat 2)) (⟨0⟩ : UInt256))) (UInt256.ofNat 340282366920938463463374607431768211455))) :: (memLoad (UInt256.ofNat 64) ((UInt256.ofNat 3).toByteArray.write 0 (x3.toByteArray.write 0 mem x6.toNat 32) x5.toNat 32)) :: (UInt256.ofNat 4950) :: (UInt256.ofNat 340282366920938463463374607431768211455) :: x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R)

/-- Final memory for bytecode block summary `morpho_block_4853`. -/
def morpho_block_4853_memory {mem : ByteArray} {x3 : UInt256} {x5 : UInt256} {x6 : UInt256} : ByteArray :=
  ((UInt256.ofNat 3).toByteArray.write 0 (x3.toByteArray.write 0 mem x6.toNat 32) x5.toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 4853. -/
theorem morpho_block_4853 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 14 ≤ 1024)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 4853) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 11507) (morpho_block_4853_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) (morpho_block_4853_memory (mem := mem) (x3 := x3) (x5 := x5) (x6 := x6)) (M (M (M (M aw x6 (⟨32⟩ : UInt256)) x5 (⟨32⟩ : UInt256)) x6 (UInt256.ofNat 64)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata σ k' C' := by
  let r0 := h
  have d0 := Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 4853) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup4 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup8 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := RD.genMstore r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 3) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.dup7 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := RD.genMstore r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.pushConst (UInt256.ofNat 340282366920938463463374607431768211455) (width := 16) (op := .PUSH16) (by decide) d7.head (by evm_ov)
  have d8 := d7.next (Nat.succ 16) rfl
  have r9 := r8.push2 (UInt256.ofNat 4950) d8.head (by evm_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.dup2 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (UInt256.ofNat 2) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.push1 (UInt256.ofNat 64) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.dup12 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := RD.genKeccak256 r13 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.add d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  obtain ⟨_, _, r16⟩ := RD.sload r15 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.and d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.iszero d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.push1 (UInt256.ofNat 64) d18.head (by evm_ov)
  have d19 := d18.next 2 rfl
  have r20 := RD.genMload r19 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.swap1 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.push2 (UInt256.ofNat 4904) d21.head (by evm_ov)
  have d22 := d21.next 3 rfl
  have r23 := r22.dup3 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.push2 (UInt256.ofNat 11507) d23.head (by evm_ov)
  have d24 := d23.next 3 rfl
  have r25 := r24.jump d24.head (Benchmarks.Morpho.MorphoBlue.Bytecode.jumpdest_code immWords (t := 11507) rfl rfl) (by evm_ov)
  exact ⟨_, _, r25⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem morpho_block_4853_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 14 ≤ 1024)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 4853) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 11507) (morpho_block_4853_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) (morpho_block_4853_memory (mem := mem) (x3 := x3) (x5 := x5) (x6 := x6)) aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := morpho_block_4853 hstack h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final memory for bytecode block summary `morpho_block_4904`. -/
def morpho_block_4904_memory {mem : ByteArray} {x1 : UInt256} {x9 : UInt256} : ByteArray :=
  ((UInt256.ofNat 49474274355341680246294123618020960933857875614369968334246212219823082962944).toByteArray.write 0 ((UInt256.ofNat 22).toByteArray.write 0 mem x1.toNat 32) (x1 + x9).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 4904. -/
theorem morpho_block_4904 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : UInt256} {R : List UInt256}
    (hstack : R.length + 13 ≤ 1024)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 4904) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 12097) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: R) (morpho_block_4904_memory (mem := mem) (x1 := x1) (x9 := x9)) (M (M aw x1 (⟨32⟩ : UInt256)) (x1 + x9) (⟨32⟩ : UInt256)) rdata σ (k + 11) (C + ((36) + (memExpansionCost aw x1 (⟨32⟩ : UInt256)) + (memExpansionCost (M aw x1 (⟨32⟩ : UInt256)) (x1 + x9) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 4904) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 22) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup3 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := RD.genMstore r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.pushConst (UInt256.ofNat 49474274355341680246294123618020960933857875614369968334246212219823082962944) (width := 32) (op := .PUSH32) (by decide) d4.head (by evm_ov)
  have d5 := d4.next (Nat.succ 32) rfl
  have r6 := r5.dup11 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup4 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.add d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := RD.genMstore r8 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (UInt256.ofNat 12097) d9.head (by evm_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jump d10.head (Benchmarks.Morpho.MorphoBlue.Bytecode.jumpdest_code immWords (t := 12097) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r11 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem morpho_block_4904_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : UInt256} {R : List UInt256}
    (hstack : R.length + 13 ≤ 1024)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 4904) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 12097) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: R) (morpho_block_4904_memory (mem := mem) (x1 := x1) (x9 := x9)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (morpho_block_4904 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `morpho_block_4950`. -/
def morpho_block_4950_stack {mem : ByteArray} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 64) :: x3 :: ((keccakWord x7 (UInt256.ofNat 64) ((UInt256.ofNat 8).toByteArray.write 0 ((UInt256.ofNat 3).toByteArray.write 0 (x4.toByteArray.write 0 mem x7.toNat 32) x6.toNat 32) x6.toNat 32)) + (UInt256.ofNat 2)) :: (UInt256.ofNat 115792089237316195423570985007226406215939081747436879206741300988257197096960) :: x1 :: (UInt256.ofNat 4) :: (keccakWord x7 (UInt256.ofNat 64) ((UInt256.ofNat 8).toByteArray.write 0 ((UInt256.ofNat 3).toByteArray.write 0 (x4.toByteArray.write 0 mem x7.toNat 32) x6.toNat 32) x6.toNat 32)) :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R)

/-- Final memory for bytecode block summary `morpho_block_4950`. -/
def morpho_block_4950_memory {mem : ByteArray} {x4 : UInt256} {x6 : UInt256} {x7 : UInt256} : ByteArray :=
  ((UInt256.ofNat 8).toByteArray.write 0 ((UInt256.ofNat 3).toByteArray.write 0 (x4.toByteArray.write 0 mem x7.toNat 32) x6.toNat 32) x6.toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 4950. -/
theorem morpho_block_4950 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 : UInt256} {R : List UInt256}
    (hstack : R.length + 14 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 4950) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 5087) (morpho_block_4950_stack (mem := mem) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (R := R)) (morpho_block_4950_memory (mem := mem) (x4 := x4) (x6 := x6) (x7 := x7)) (M (M (M (M (M (M (M aw x7 (⟨32⟩ : UInt256)) x6 (⟨32⟩ : UInt256)) x7 (UInt256.ofNat 64)) x6 (⟨32⟩ : UInt256)) x7 (UInt256.ofNat 64)) x5 (⟨32⟩ : UInt256)) (x5 + x6) (⟨32⟩ : UInt256)) rdata (sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner σ ((keccakWord x7 (UInt256.ofNat 64) ((UInt256.ofNat 3).toByteArray.write 0 (x4.toByteArray.write 0 mem x7.toNat 32) x6.toNat 32)) + (UInt256.ofNat 2)) (UInt256.lor (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((keccakWord x7 (UInt256.ofNat 64) ((UInt256.ofNat 3).toByteArray.write 0 (x4.toByteArray.write 0 mem x7.toNat 32) x6.toNat 32)) + (UInt256.ofNat 2)) (⟨0⟩ : UInt256))) (UInt256.ofNat 115792089237316195423570985008687907852929702298719625575994209400481361428480)) (UInt256.land (UInt256.ofNat ee.header.timestamp) x0))) (keccakWord x7 (UInt256.ofNat 64) ((UInt256.ofNat 8).toByteArray.write 0 ((UInt256.ofNat 3).toByteArray.write 0 (x4.toByteArray.write 0 mem x7.toNat 32) x6.toNat 32) x6.toNat 32)) (UInt256.lor (UInt256.land ((sstoreAccountMap ee.codeOwner σ ((keccakWord x7 (UInt256.ofNat 64) ((UInt256.ofNat 3).toByteArray.write 0 (x4.toByteArray.write 0 mem x7.toNat 32) x6.toNat 32)) + (UInt256.ofNat 2)) (UInt256.lor (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((keccakWord x7 (UInt256.ofNat 64) ((UInt256.ofNat 3).toByteArray.write 0 (x4.toByteArray.write 0 mem x7.toNat 32) x6.toNat 32)) + (UInt256.ofNat 2)) (⟨0⟩ : UInt256))) (UInt256.ofNat 115792089237316195423570985008687907852929702298719625575994209400481361428480)) (UInt256.land (UInt256.ofNat ee.header.timestamp) x0))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord x7 (UInt256.ofNat 64) ((UInt256.ofNat 8).toByteArray.write 0 ((UInt256.ofNat 3).toByteArray.write 0 (x4.toByteArray.write 0 mem x7.toNat 32) x6.toNat 32) x6.toNat 32)) (⟨0⟩ : UInt256))) (UInt256.ofNat 115792089237316195423570985007226406215939081747436879206741300988257197096960)) (UInt256.land (memLoad x5 ((UInt256.ofNat 8).toByteArray.write 0 ((UInt256.ofNat 3).toByteArray.write 0 (x4.toByteArray.write 0 mem x7.toNat 32) x6.toNat 32) x6.toNat 32)) x3))) ((keccakWord x7 (UInt256.ofNat 64) ((UInt256.ofNat 8).toByteArray.write 0 ((UInt256.ofNat 3).toByteArray.write 0 (x4.toByteArray.write 0 mem x7.toNat 32) x6.toNat 32) x6.toNat 32)) + (UInt256.ofNat 1)) (UInt256.lor (UInt256.land ((sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner σ ((keccakWord x7 (UInt256.ofNat 64) ((UInt256.ofNat 3).toByteArray.write 0 (x4.toByteArray.write 0 mem x7.toNat 32) x6.toNat 32)) + (UInt256.ofNat 2)) (UInt256.lor (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((keccakWord x7 (UInt256.ofNat 64) ((UInt256.ofNat 3).toByteArray.write 0 (x4.toByteArray.write 0 mem x7.toNat 32) x6.toNat 32)) + (UInt256.ofNat 2)) (⟨0⟩ : UInt256))) (UInt256.ofNat 115792089237316195423570985008687907852929702298719625575994209400481361428480)) (UInt256.land (UInt256.ofNat ee.header.timestamp) x0))) (keccakWord x7 (UInt256.ofNat 64) ((UInt256.ofNat 8).toByteArray.write 0 ((UInt256.ofNat 3).toByteArray.write 0 (x4.toByteArray.write 0 mem x7.toNat 32) x6.toNat 32) x6.toNat 32)) (UInt256.lor (UInt256.land ((sstoreAccountMap ee.codeOwner σ ((keccakWord x7 (UInt256.ofNat 64) ((UInt256.ofNat 3).toByteArray.write 0 (x4.toByteArray.write 0 mem x7.toNat 32) x6.toNat 32)) + (UInt256.ofNat 2)) (UInt256.lor (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((keccakWord x7 (UInt256.ofNat 64) ((UInt256.ofNat 3).toByteArray.write 0 (x4.toByteArray.write 0 mem x7.toNat 32) x6.toNat 32)) + (UInt256.ofNat 2)) (⟨0⟩ : UInt256))) (UInt256.ofNat 115792089237316195423570985008687907852929702298719625575994209400481361428480)) (UInt256.land (UInt256.ofNat ee.header.timestamp) x0))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord x7 (UInt256.ofNat 64) ((UInt256.ofNat 8).toByteArray.write 0 ((UInt256.ofNat 3).toByteArray.write 0 (x4.toByteArray.write 0 mem x7.toNat 32) x6.toNat 32) x6.toNat 32)) (⟨0⟩ : UInt256))) (UInt256.ofNat 115792089237316195423570985007226406215939081747436879206741300988257197096960)) (UInt256.land (memLoad x5 ((UInt256.ofNat 8).toByteArray.write 0 ((UInt256.ofNat 3).toByteArray.write 0 (x4.toByteArray.write 0 mem x7.toNat 32) x6.toNat 32) x6.toNat 32)) x3))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((keccakWord x7 (UInt256.ofNat 64) ((UInt256.ofNat 8).toByteArray.write 0 ((UInt256.ofNat 3).toByteArray.write 0 (x4.toByteArray.write 0 mem x7.toNat 32) x6.toNat 32) x6.toNat 32)) + (UInt256.ofNat 1)) (⟨0⟩ : UInt256))) (UInt256.ofNat 115792089237316195423570985007226406215939081747436879206741300988257197096960)) (UInt256.land (memLoad (x5 + x6) ((UInt256.ofNat 8).toByteArray.write 0 ((UInt256.ofNat 3).toByteArray.write 0 (x4.toByteArray.write 0 mem x7.toNat 32) x6.toNat 32) x6.toNat 32)) x3))) k' C' := by
  let r0 := h
  have d0 := Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 4950) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup5 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup9 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := RD.genMstore r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 3) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.dup8 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := RD.genMstore r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (UInt256.ofNat 2) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.push1 (UInt256.ofNat 64) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.dup10 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := RD.genKeccak256 r10 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.add d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.swap1 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.timestamp d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.and d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.pushConst (UInt256.ofNat 115792089237316195423570985008687907852929702298719625575994209400481361428480) (width := 32) (op := .PUSH32) (by decide) d15.head (by evm_ov)
  have d16 := d15.next (Nat.succ 32) rfl
  have r17 := r16.dup3 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  obtain ⟨_, _, r18⟩ := RD.sload r17 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.and d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.or d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.swap1 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  obtain ⟨_, _, r22⟩ := RD.sstore r21 hperm d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.push1 (UInt256.ofNat 8) d22.head (by evm_ov)
  have d23 := d22.next 2 rfl
  have r24 := r23.dup7 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := RD.genMstore r24 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.push1 (UInt256.ofNat 4) d25.head (by evm_ov)
  have d26 := d25.next 2 rfl
  have r27 := r26.push1 (UInt256.ofNat 64) d26.head (by evm_ov)
  have d27 := d26.next 2 rfl
  have r28 := r27.dup9 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := RD.genKeccak256 r28 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.swap2 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.dup5 d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.dup8 d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := RD.genMload r32 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.and d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.pushConst (UInt256.ofNat 115792089237316195423570985007226406215939081747436879206741300988257197096960) (width := 32) (op := .PUSH32) (by decide) d34.head (by evm_ov)
  have d35 := d34.next (Nat.succ 32) rfl
  have r36 := r35.swap1 d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.dup2 d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.dup6 d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  obtain ⟨_, _, r39⟩ := RD.sload r38 d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.and d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.or d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.dup5 d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  obtain ⟨_, _, r43⟩ := RD.sstore r42 hperm d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.push1 (UInt256.ofNat 1) d43.head (by evm_ov)
  have d44 := d43.next 2 rfl
  have r45 := r44.dup5 d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := r45.add d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.dup7 d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := r47.dup11 d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  have r49 := r48.dup11 d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := r49.add d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := RD.genMload r50 d50.head (by evm_ov)
  have d51 := d50.next 1 rfl
  have r52 := r51.and d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := r52.dup3 d52.head (by evm_ov)
  have d53 := d52.next 1 rfl
  have r54 := r53.dup3 d53.head (by evm_ov)
  have d54 := d53.next 1 rfl
  obtain ⟨_, _, r55⟩ := RD.sload r54 d54.head (by evm_ov)
  have d55 := d54.next 1 rfl
  have r56 := r55.and d55.head (by evm_ov)
  have d56 := d55.next 1 rfl
  have r57 := r56.or d56.head (by evm_ov)
  have d57 := d56.next 1 rfl
  have r58 := r57.swap1 d57.head (by evm_ov)
  have d58 := d57.next 1 rfl
  obtain ⟨_, _, r59⟩ := RD.sstore r58 hperm d58.head (by evm_ov)
  have d59 := d58.next 1 rfl
  have r60 := r59.push1 (UInt256.ofNat 2) d59.head (by evm_ov)
  have d60 := d59.next 2 rfl
  have r61 := r60.dup5 d60.head (by evm_ov)
  have d61 := d60.next 1 rfl
  have r62 := r61.add d61.head (by evm_ov)
  have d62 := d61.next 1 rfl
  have r63 := r62.dup7 d62.head (by evm_ov)
  have d63 := d62.next 1 rfl
  have r64 := r63.push1 (UInt256.ofNat 64) d63.head (by evm_ov)
  exact ⟨_, _, r64⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem morpho_block_4950_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 : UInt256} {R : List UInt256}
    (hstack : R.length + 14 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 4950) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 5087) (morpho_block_4950_stack (mem := mem) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (R := R)) (morpho_block_4950_memory (mem := mem) (x4 := x4) (x6 := x6) (x7 := x7)) aw' rdata (sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner σ ((keccakWord x7 (UInt256.ofNat 64) ((UInt256.ofNat 3).toByteArray.write 0 (x4.toByteArray.write 0 mem x7.toNat 32) x6.toNat 32)) + (UInt256.ofNat 2)) (UInt256.lor (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((keccakWord x7 (UInt256.ofNat 64) ((UInt256.ofNat 3).toByteArray.write 0 (x4.toByteArray.write 0 mem x7.toNat 32) x6.toNat 32)) + (UInt256.ofNat 2)) (⟨0⟩ : UInt256))) (UInt256.ofNat 115792089237316195423570985008687907852929702298719625575994209400481361428480)) (UInt256.land (UInt256.ofNat ee.header.timestamp) x0))) (keccakWord x7 (UInt256.ofNat 64) ((UInt256.ofNat 8).toByteArray.write 0 ((UInt256.ofNat 3).toByteArray.write 0 (x4.toByteArray.write 0 mem x7.toNat 32) x6.toNat 32) x6.toNat 32)) (UInt256.lor (UInt256.land ((sstoreAccountMap ee.codeOwner σ ((keccakWord x7 (UInt256.ofNat 64) ((UInt256.ofNat 3).toByteArray.write 0 (x4.toByteArray.write 0 mem x7.toNat 32) x6.toNat 32)) + (UInt256.ofNat 2)) (UInt256.lor (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((keccakWord x7 (UInt256.ofNat 64) ((UInt256.ofNat 3).toByteArray.write 0 (x4.toByteArray.write 0 mem x7.toNat 32) x6.toNat 32)) + (UInt256.ofNat 2)) (⟨0⟩ : UInt256))) (UInt256.ofNat 115792089237316195423570985008687907852929702298719625575994209400481361428480)) (UInt256.land (UInt256.ofNat ee.header.timestamp) x0))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord x7 (UInt256.ofNat 64) ((UInt256.ofNat 8).toByteArray.write 0 ((UInt256.ofNat 3).toByteArray.write 0 (x4.toByteArray.write 0 mem x7.toNat 32) x6.toNat 32) x6.toNat 32)) (⟨0⟩ : UInt256))) (UInt256.ofNat 115792089237316195423570985007226406215939081747436879206741300988257197096960)) (UInt256.land (memLoad x5 ((UInt256.ofNat 8).toByteArray.write 0 ((UInt256.ofNat 3).toByteArray.write 0 (x4.toByteArray.write 0 mem x7.toNat 32) x6.toNat 32) x6.toNat 32)) x3))) ((keccakWord x7 (UInt256.ofNat 64) ((UInt256.ofNat 8).toByteArray.write 0 ((UInt256.ofNat 3).toByteArray.write 0 (x4.toByteArray.write 0 mem x7.toNat 32) x6.toNat 32) x6.toNat 32)) + (UInt256.ofNat 1)) (UInt256.lor (UInt256.land ((sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner σ ((keccakWord x7 (UInt256.ofNat 64) ((UInt256.ofNat 3).toByteArray.write 0 (x4.toByteArray.write 0 mem x7.toNat 32) x6.toNat 32)) + (UInt256.ofNat 2)) (UInt256.lor (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((keccakWord x7 (UInt256.ofNat 64) ((UInt256.ofNat 3).toByteArray.write 0 (x4.toByteArray.write 0 mem x7.toNat 32) x6.toNat 32)) + (UInt256.ofNat 2)) (⟨0⟩ : UInt256))) (UInt256.ofNat 115792089237316195423570985008687907852929702298719625575994209400481361428480)) (UInt256.land (UInt256.ofNat ee.header.timestamp) x0))) (keccakWord x7 (UInt256.ofNat 64) ((UInt256.ofNat 8).toByteArray.write 0 ((UInt256.ofNat 3).toByteArray.write 0 (x4.toByteArray.write 0 mem x7.toNat 32) x6.toNat 32) x6.toNat 32)) (UInt256.lor (UInt256.land ((sstoreAccountMap ee.codeOwner σ ((keccakWord x7 (UInt256.ofNat 64) ((UInt256.ofNat 3).toByteArray.write 0 (x4.toByteArray.write 0 mem x7.toNat 32) x6.toNat 32)) + (UInt256.ofNat 2)) (UInt256.lor (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((keccakWord x7 (UInt256.ofNat 64) ((UInt256.ofNat 3).toByteArray.write 0 (x4.toByteArray.write 0 mem x7.toNat 32) x6.toNat 32)) + (UInt256.ofNat 2)) (⟨0⟩ : UInt256))) (UInt256.ofNat 115792089237316195423570985008687907852929702298719625575994209400481361428480)) (UInt256.land (UInt256.ofNat ee.header.timestamp) x0))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord x7 (UInt256.ofNat 64) ((UInt256.ofNat 8).toByteArray.write 0 ((UInt256.ofNat 3).toByteArray.write 0 (x4.toByteArray.write 0 mem x7.toNat 32) x6.toNat 32) x6.toNat 32)) (⟨0⟩ : UInt256))) (UInt256.ofNat 115792089237316195423570985007226406215939081747436879206741300988257197096960)) (UInt256.land (memLoad x5 ((UInt256.ofNat 8).toByteArray.write 0 ((UInt256.ofNat 3).toByteArray.write 0 (x4.toByteArray.write 0 mem x7.toNat 32) x6.toNat 32) x6.toNat 32)) x3))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((keccakWord x7 (UInt256.ofNat 64) ((UInt256.ofNat 8).toByteArray.write 0 ((UInt256.ofNat 3).toByteArray.write 0 (x4.toByteArray.write 0 mem x7.toNat 32) x6.toNat 32) x6.toNat 32)) + (UInt256.ofNat 1)) (⟨0⟩ : UInt256))) (UInt256.ofNat 115792089237316195423570985007226406215939081747436879206741300988257197096960)) (UInt256.land (memLoad (x5 + x6) ((UInt256.ofNat 8).toByteArray.write 0 ((UInt256.ofNat 3).toByteArray.write 0 (x4.toByteArray.write 0 mem x7.toNat 32) x6.toNat 32) x6.toNat 32)) x3))) k' C' := by
  obtain ⟨k0, C0, h0⟩ := morpho_block_4950 hstack hperm h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `morpho_block_5087`. -/
def morpho_block_5087_stack {mem : ByteArray} {x7 : UInt256} {x8 : UInt256} {x9 : UInt256} {x10 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.land (memLoad (x10 + (UInt256.ofNat 64)) ((UInt256.land (memLoad (x10 + (UInt256.ofNat 32)) ((UInt256.land (memLoad x10 mem) (UInt256.ofNat 1461501637330902918203684832716283019655932542975)).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32)) (UInt256.ofNat 1461501637330902918203684832716283019655932542975)).toByteArray.write 0 ((UInt256.land (memLoad x10 mem) (UInt256.ofNat 1461501637330902918203684832716283019655932542975)).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 32)).toNat 32)) (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) :: (UInt256.ofNat 1461501637330902918203684832716283019655932542975) :: x10 :: (UInt256.ofNat 128) :: (UInt256.ofNat 128) :: (memLoad (UInt256.ofNat 64) mem) :: (UInt256.ofNat 5234) :: (memLoad (UInt256.ofNat 64) mem) :: (UInt256.ofNat 160) :: (UInt256.ofNat 77930571974472193577215730001454066985566282397930517691434906231634542363564) :: x9 :: x7 :: x8 :: x9 :: x10 :: R)

/-- Final memory for bytecode block summary `morpho_block_5087`. -/
def morpho_block_5087_memory {mem : ByteArray} {x10 : UInt256} : ByteArray :=
  ((UInt256.land (memLoad (x10 + (UInt256.ofNat 32)) ((UInt256.land (memLoad x10 mem) (UInt256.ofNat 1461501637330902918203684832716283019655932542975)).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32)) (UInt256.ofNat 1461501637330902918203684832716283019655932542975)).toByteArray.write 0 ((UInt256.land (memLoad x10 mem) (UInt256.ofNat 1461501637330902918203684832716283019655932542975)).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 32)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 5087. -/
theorem morpho_block_5087 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt256} {R : List UInt256}
    (hstack : R.length + 17 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 5087) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 5212) (morpho_block_5087_stack (mem := mem) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (R := R)) (morpho_block_5087_memory (mem := mem) (x10 := x10)) (M (M (M (M (M (M (M (M (M aw (x10 + x0) (⟨32⟩ : UInt256)) x7 (⟨32⟩ : UInt256)) x4 (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) x10 (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) (x10 + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (x10 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) rdata (sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner σ x2 (UInt256.lor (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD x2 (⟨0⟩ : UInt256))) x3) (UInt256.land (memLoad (x10 + x0) mem) x1))) (x6 + (UInt256.ofNat 3)) (UInt256.lor (UInt256.land ((sstoreAccountMap ee.codeOwner σ x2 (UInt256.lor (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD x2 (⟨0⟩ : UInt256))) x3) (UInt256.land (memLoad (x10 + x0) mem) x1))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (x6 + (UInt256.ofNat 3)) (⟨0⟩ : UInt256))) x3) (UInt256.land (memLoad x7 mem) x8))) (x6 + x5) (memLoad x4 mem)) k' C' := by
  let r0 := h
  have d0 := (Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 4950) rfl).drop 64 5087 rfl
  have r1 := r0.dup11 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.add d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := RD.genMload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.and d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup3 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup3 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  obtain ⟨_, _, r7⟩ := RD.sload r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.and d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.or d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap1 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  obtain ⟨_, _, r11⟩ := RD.sstore r10 hperm d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 3) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.dup5 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.add d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.swap1 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.dup7 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.dup7 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := RD.genMload r17 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.and d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.swap1 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.dup3 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  obtain ⟨_, _, r22⟩ := RD.sload r21 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.and d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.or d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.swap1 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  obtain ⟨_, _, r26⟩ := RD.sstore r25 hperm d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := RD.genMload r26 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.swap2 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.add d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  obtain ⟨_, _, r30⟩ := RD.sstore r29 hperm d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.dup3 d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.pushConst (UInt256.ofNat 77930571974472193577215730001454066985566282397930517691434906231634542363564) (width := 32) (op := .PUSH32) (by decide) d31.head (by evm_ov)
  have d32 := d31.next (Nat.succ 32) rfl
  have r33 := r32.push1 (UInt256.ofNat 160) d32.head (by evm_ov)
  have d33 := d32.next 2 rfl
  have r34 := r33.push1 (UInt256.ofNat 64) d33.head (by evm_ov)
  have d34 := d33.next 2 rfl
  have r35 := RD.genMload r34 d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.push2 (UInt256.ofNat 5234) d35.head (by evm_ov)
  have d36 := d35.next 3 rfl
  have r37 := r36.dup2 d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.dup10 d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.push1 (UInt256.ofNat 128) d38.head (by evm_ov)
  have d39 := d38.next 2 rfl
  have r40 := r39.dup1 d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.swap2 d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d41.head (by evm_ov)
  have d42 := d41.next 21 rfl
  have r43 := r42.dup1 d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.dup3 d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := RD.genMload r44 d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := r45.and d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.dup6 d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := RD.genMstore r47 d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  have r49 := r48.dup1 d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := r49.push1 (UInt256.ofNat 32) d49.head (by evm_ov)
  have d50 := d49.next 2 rfl
  have r51 := r50.dup4 d50.head (by evm_ov)
  have d51 := d50.next 1 rfl
  have r52 := r51.add d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := RD.genMload r52 d52.head (by evm_ov)
  have d53 := d52.next 1 rfl
  have r54 := r53.and d53.head (by evm_ov)
  have d54 := d53.next 1 rfl
  have r55 := r54.push1 (UInt256.ofNat 32) d54.head (by evm_ov)
  have d55 := d54.next 2 rfl
  have r56 := r55.dup7 d55.head (by evm_ov)
  have d56 := d55.next 1 rfl
  have r57 := r56.add d56.head (by evm_ov)
  have d57 := d56.next 1 rfl
  have r58 := RD.genMstore r57 d57.head (by evm_ov)
  have d58 := d57.next 1 rfl
  have r59 := r58.dup1 d58.head (by evm_ov)
  have d59 := d58.next 1 rfl
  have r60 := r59.push1 (UInt256.ofNat 64) d59.head (by evm_ov)
  have d60 := d59.next 2 rfl
  have r61 := r60.dup4 d60.head (by evm_ov)
  have d61 := d60.next 1 rfl
  have r62 := r61.add d61.head (by evm_ov)
  have d62 := d61.next 1 rfl
  have r63 := RD.genMload r62 d62.head (by evm_ov)
  have d63 := d62.next 1 rfl
  have r64 := r63.and d63.head (by evm_ov)
  exact ⟨_, _, r64⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem morpho_block_5087_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt256} {R : List UInt256}
    (hstack : R.length + 17 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 5087) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 5212) (morpho_block_5087_stack (mem := mem) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (R := R)) (morpho_block_5087_memory (mem := mem) (x10 := x10)) aw' rdata (sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner σ x2 (UInt256.lor (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD x2 (⟨0⟩ : UInt256))) x3) (UInt256.land (memLoad (x10 + x0) mem) x1))) (x6 + (UInt256.ofNat 3)) (UInt256.lor (UInt256.land ((sstoreAccountMap ee.codeOwner σ x2 (UInt256.lor (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD x2 (⟨0⟩ : UInt256))) x3) (UInt256.land (memLoad (x10 + x0) mem) x1))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (x6 + (UInt256.ofNat 3)) (⟨0⟩ : UInt256))) x3) (UInt256.land (memLoad x7 mem) x8))) (x6 + x5) (memLoad x4 mem)) k' C' := by
  obtain ⟨k0, C0, h0⟩ := morpho_block_5087 hstack hperm h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

end morphoBlocks
