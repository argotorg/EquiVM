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

/-- Final stack for bytecode block summary `morpho_block_6234_taken`. -/
def morpho_block_6234_taken_stack {x1 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  ((x4 + x1) :: (x4 + (UInt256.ofNat 352)) :: x3 :: x4 :: R)

/-- Final memory for bytecode block summary `morpho_block_6234_taken`. -/
def morpho_block_6234_taken_memory {immWords : String → UInt256} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x3 : UInt256} {x4 : UInt256} : ByteArray :=
  ((UInt256.ofNat 66).toByteArray.write 0 ((keccakWord x0 (memLoad x4 (x3.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32)) (x3.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32)).toByteArray.write 0 ((immWords "DOMAIN_SEPARATOR").toByteArray.write 0 ((UInt256.ofNat 11309588061646438093662687302255421419811724423900836950936401294474059186176).toByteArray.write 0 (x3.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32) (x4 + x1).toNat 32) (x4 + (UInt256.ofNat 258)).toNat 32) (x4 + (UInt256.ofNat 290)).toNat 32) x3.toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 6234. -/
theorem morpho_block_6234_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.lor (UInt256.gt (x4 + (UInt256.ofNat 352)) x2) (UInt256.lt (x4 + (UInt256.ofNat 352)) x3)) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6234) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6709) (morpho_block_6234_taken_stack (x1 := x1) (x3 := x3) (x4 := x4) (R := R)) (morpho_block_6234_taken_memory (immWords := immWords) (mem := mem) (x0 := x0) (x1 := x1) (x3 := x3) (x4 := x4)) (M (M (M (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) x4 (⟨32⟩ : UInt256)) x0 (memLoad x4 (x3.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32))) (x4 + x1) (⟨32⟩ : UInt256)) (x4 + (UInt256.ofNat 258)) (⟨32⟩ : UInt256)) (x4 + (UInt256.ofNat 290)) (⟨32⟩ : UInt256)) x3 (⟨32⟩ : UInt256)) rdata σ (k + 39) (C + ((121) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) x4 (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) x4 (⟨32⟩ : UInt256)) x0 (memLoad x4 (x3.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32))) + (30 + 6 * (((memLoad x4 (x3.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32)).toNat + 31) / 32)) + (memExpansionCost (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) x4 (⟨32⟩ : UInt256)) x0 (memLoad x4 (x3.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32))) (x4 + x1) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) x4 (⟨32⟩ : UInt256)) x0 (memLoad x4 (x3.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32))) (x4 + x1) (⟨32⟩ : UInt256)) (x4 + (UInt256.ofNat 258)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) x4 (⟨32⟩ : UInt256)) x0 (memLoad x4 (x3.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32))) (x4 + x1) (⟨32⟩ : UInt256)) (x4 + (UInt256.ofNat 258)) (⟨32⟩ : UInt256)) (x4 + (UInt256.ofNat 290)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) x4 (⟨32⟩ : UInt256)) x0 (memLoad x4 (x3.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32))) (x4 + x1) (⟨32⟩ : UInt256)) (x4 + (UInt256.ofNat 258)) (⟨32⟩ : UInt256)) (x4 + (UInt256.ofNat 290)) (⟨32⟩ : UInt256)) x3 (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 6120) rfl).drop 64 6234 rfl
  have r1 := r0.dup4 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup5 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := RD.genMload r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := RD.genKeccak256 r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap1 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup5 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.swap1 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.pushConst (UInt256.ofNat 11309588061646438093662687302255421419811724423900836950936401294474059186176) (width := 32) (op := .PUSH32) (by decide) d11.head (by evm_ov)
  have d12 := d11.next (Nat.succ 32) rfl
  have r13 := r12.dup3 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := RD.genMstore r13 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.pushConst (immWords "DOMAIN_SEPARATOR") (width := 32) (op := .PUSH32) (by decide) d14.head (by evm_ov)
  have d15 := d14.next (Nat.succ 32) rfl
  have r16 := r15.push2 (UInt256.ofNat 258) d15.head (by evm_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.dup7 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.add d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := RD.genMstore r18 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.push2 (UInt256.ofNat 290) d19.head (by evm_ov)
  have d20 := d19.next 3 rfl
  have r21 := r20.dup6 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.add d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := RD.genMstore r22 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.push1 (UInt256.ofNat 66) d23.head (by evm_ov)
  have d24 := d23.next 2 rfl
  have r25 := r24.dup4 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := RD.genMstore r25 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.push2 (UInt256.ofNat 352) d26.head (by evm_ov)
  have d27 := d26.next 3 rfl
  have r28 := r27.dup5 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.add d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.swap2 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.dup4 d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.dup4 d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.lt d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.swap1 d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.dup4 d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.gt d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.or d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.push2 (UInt256.ofNat 6709) d37.head (by evm_ov)
  have d38 := d37.next 3 rfl
  have r39 := r38.jumpiT d38.head hcond (Benchmarks.Morpho.MorphoBlue.Bytecode.jumpdest_code immWords (t := 6709) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r39 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem morpho_block_6234_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.lor (UInt256.gt (x4 + (UInt256.ofNat 352)) x2) (UInt256.lt (x4 + (UInt256.ofNat 352)) x3)) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6234) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6709) (morpho_block_6234_taken_stack (x1 := x1) (x3 := x3) (x4 := x4) (R := R)) (morpho_block_6234_taken_memory (immWords := immWords) (mem := mem) (x0 := x0) (x1 := x1) (x3 := x3) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (morpho_block_6234_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `morpho_block_6234_fallthrough`. -/
def morpho_block_6234_fallthrough_stack {x1 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  ((x4 + x1) :: (x4 + (UInt256.ofNat 352)) :: x3 :: x4 :: R)

/-- Final memory for bytecode block summary `morpho_block_6234_fallthrough`. -/
def morpho_block_6234_fallthrough_memory {immWords : String → UInt256} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x3 : UInt256} {x4 : UInt256} : ByteArray :=
  ((UInt256.ofNat 66).toByteArray.write 0 ((keccakWord x0 (memLoad x4 (x3.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32)) (x3.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32)).toByteArray.write 0 ((immWords "DOMAIN_SEPARATOR").toByteArray.write 0 ((UInt256.ofNat 11309588061646438093662687302255421419811724423900836950936401294474059186176).toByteArray.write 0 (x3.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32) (x4 + x1).toNat 32) (x4 + (UInt256.ofNat 258)).toNat 32) (x4 + (UInt256.ofNat 290)).toNat 32) x3.toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 6234. -/
theorem morpho_block_6234_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.lor (UInt256.gt (x4 + (UInt256.ofNat 352)) x2) (UInt256.lt (x4 + (UInt256.ofNat 352)) x3)) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6234) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6347) (morpho_block_6234_fallthrough_stack (x1 := x1) (x3 := x3) (x4 := x4) (R := R)) (morpho_block_6234_fallthrough_memory (immWords := immWords) (mem := mem) (x0 := x0) (x1 := x1) (x3 := x3) (x4 := x4)) (M (M (M (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) x4 (⟨32⟩ : UInt256)) x0 (memLoad x4 (x3.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32))) (x4 + x1) (⟨32⟩ : UInt256)) (x4 + (UInt256.ofNat 258)) (⟨32⟩ : UInt256)) (x4 + (UInt256.ofNat 290)) (⟨32⟩ : UInt256)) x3 (⟨32⟩ : UInt256)) rdata σ (k + 39) (C + ((121) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) x4 (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) x4 (⟨32⟩ : UInt256)) x0 (memLoad x4 (x3.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32))) + (30 + 6 * (((memLoad x4 (x3.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32)).toNat + 31) / 32)) + (memExpansionCost (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) x4 (⟨32⟩ : UInt256)) x0 (memLoad x4 (x3.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32))) (x4 + x1) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) x4 (⟨32⟩ : UInt256)) x0 (memLoad x4 (x3.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32))) (x4 + x1) (⟨32⟩ : UInt256)) (x4 + (UInt256.ofNat 258)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) x4 (⟨32⟩ : UInt256)) x0 (memLoad x4 (x3.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32))) (x4 + x1) (⟨32⟩ : UInt256)) (x4 + (UInt256.ofNat 258)) (⟨32⟩ : UInt256)) (x4 + (UInt256.ofNat 290)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) x4 (⟨32⟩ : UInt256)) x0 (memLoad x4 (x3.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32))) (x4 + x1) (⟨32⟩ : UInt256)) (x4 + (UInt256.ofNat 258)) (⟨32⟩ : UInt256)) (x4 + (UInt256.ofNat 290)) (⟨32⟩ : UInt256)) x3 (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 6120) rfl).drop 64 6234 rfl
  have r1 := r0.dup4 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup5 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := RD.genMload r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := RD.genKeccak256 r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap1 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup5 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.swap1 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.pushConst (UInt256.ofNat 11309588061646438093662687302255421419811724423900836950936401294474059186176) (width := 32) (op := .PUSH32) (by decide) d11.head (by evm_ov)
  have d12 := d11.next (Nat.succ 32) rfl
  have r13 := r12.dup3 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := RD.genMstore r13 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.pushConst (immWords "DOMAIN_SEPARATOR") (width := 32) (op := .PUSH32) (by decide) d14.head (by evm_ov)
  have d15 := d14.next (Nat.succ 32) rfl
  have r16 := r15.push2 (UInt256.ofNat 258) d15.head (by evm_ov)
  have d16 := d15.next 3 rfl
  have r17 := r16.dup7 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.add d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := RD.genMstore r18 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.push2 (UInt256.ofNat 290) d19.head (by evm_ov)
  have d20 := d19.next 3 rfl
  have r21 := r20.dup6 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.add d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := RD.genMstore r22 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.push1 (UInt256.ofNat 66) d23.head (by evm_ov)
  have d24 := d23.next 2 rfl
  have r25 := r24.dup4 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := RD.genMstore r25 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.push2 (UInt256.ofNat 352) d26.head (by evm_ov)
  have d27 := d26.next 3 rfl
  have r28 := r27.dup5 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.add d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.swap2 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.dup4 d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.dup4 d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.lt d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.swap1 d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.dup4 d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.gt d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.or d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.push2 (UInt256.ofNat 6709) d37.head (by evm_ov)
  have d38 := d37.next 3 rfl
  have r39 := r38.jumpiNT d38.head hcond (by evm_ov)
  exact RD.normalizeCounters r39 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem morpho_block_6234_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.lor (UInt256.gt (x4 + (UInt256.ofNat 352)) x2) (UInt256.lt (x4 + (UInt256.ofNat 352)) x3)) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6234) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6347) (morpho_block_6234_fallthrough_stack (x1 := x1) (x3 := x3) (x4 := x4) (R := R)) (morpho_block_6234_fallthrough_memory (immWords := immWords) (mem := mem) (x0 := x0) (x1 := x1) (x3 := x3) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (morpho_block_6234_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `morpho_block_6347_taken`. -/
def morpho_block_6347_taken_stack {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {x8 : UInt256} {x9 : UInt256} {x10 : UInt256} {R : List UInt256} : List UInt256 :=
  (x3 :: x1 :: (keccakWord x0 (memLoad x2 (x1.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32)) (x1.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32)) :: x10 :: (UInt256.land (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 164).toNat 32)) (UInt256.ofNat 255)) :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: R)

/-- Final memory for bytecode block summary `morpho_block_6347_taken`. -/
def morpho_block_6347_taken_memory {mem : ByteArray} {x1 : UInt256} : ByteArray :=
  (x1.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 6347. -/
theorem morpho_block_6347_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt256} {R : List UInt256}
    (hstack : R.length + 14 ≤ 1024)
    (hcond : (UInt256.sub (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 164).toNat 32)) (UInt256.land (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 164).toNat 32)) (UInt256.ofNat 255))) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6347) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6705) (morpho_block_6347_taken_stack (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (R := R)) (morpho_block_6347_taken_memory (mem := mem) (x1 := x1)) (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) x0 (memLoad x2 (x1.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32))) rdata σ (k + 20) (C + ((64) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) x0 (memLoad x2 (x1.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32))) + (30 + 6 * (((memLoad x2 (x1.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32)).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := (Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 6120) rfl).drop 103 6347 rfl
  have r1 := r0.dup11 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap3 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup3 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 64) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := RD.genMstore r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genMload r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.swap1 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := RD.genKeccak256 r7 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.swap1 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (UInt256.ofNat 164) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.swap4 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 255) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.dup6 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.and d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.dup1 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.swap6 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.sub d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.push2 (UInt256.ofNat 6705) d18.head (by evm_ov)
  have d19 := d18.next 3 rfl
  have r20 := r19.jumpiT d19.head hcond (Benchmarks.Morpho.MorphoBlue.Bytecode.jumpdest_code immWords (t := 6705) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r20 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem morpho_block_6347_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt256} {R : List UInt256}
    (hstack : R.length + 14 ≤ 1024)
    (hcond : (UInt256.sub (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 164).toNat 32)) (UInt256.land (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 164).toNat 32)) (UInt256.ofNat 255))) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6347) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6705) (morpho_block_6347_taken_stack (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (R := R)) (morpho_block_6347_taken_memory (mem := mem) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (morpho_block_6347_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `morpho_block_6347_fallthrough`. -/
def morpho_block_6347_fallthrough_stack {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {x8 : UInt256} {x9 : UInt256} {x10 : UInt256} {R : List UInt256} : List UInt256 :=
  (x3 :: x1 :: (keccakWord x0 (memLoad x2 (x1.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32)) (x1.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32)) :: x10 :: (UInt256.land (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 164).toNat 32)) (UInt256.ofNat 255)) :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: R)

/-- Final memory for bytecode block summary `morpho_block_6347_fallthrough`. -/
def morpho_block_6347_fallthrough_memory {mem : ByteArray} {x1 : UInt256} : ByteArray :=
  (x1.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 6347. -/
theorem morpho_block_6347_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt256} {R : List UInt256}
    (hstack : R.length + 14 ≤ 1024)
    (hcond : (UInt256.sub (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 164).toNat 32)) (UInt256.land (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 164).toNat 32)) (UInt256.ofNat 255))) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6347) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6372) (morpho_block_6347_fallthrough_stack (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (R := R)) (morpho_block_6347_fallthrough_memory (mem := mem) (x1 := x1)) (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) x0 (memLoad x2 (x1.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32))) rdata σ (k + 20) (C + ((64) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) x0 (memLoad x2 (x1.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32))) + (30 + 6 * (((memLoad x2 (x1.toByteArray.write 0 mem (UInt256.ofNat 64).toNat 32)).toNat + 31) / 32)))) := by
  let r0 := h
  have d0 := (Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 6120) rfl).drop 103 6347 rfl
  have r1 := r0.dup11 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap3 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup3 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 64) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := RD.genMstore r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genMload r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.swap1 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := RD.genKeccak256 r7 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.swap1 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (UInt256.ofNat 164) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.calldataload d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.swap4 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 255) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.dup6 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.and d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.dup1 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.swap6 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.sub d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.push2 (UInt256.ofNat 6705) d18.head (by evm_ov)
  have d19 := d18.next 3 rfl
  have r20 := r19.jumpiNT d19.head hcond (by evm_ov)
  exact RD.normalizeCounters r20 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem morpho_block_6347_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt256} {R : List UInt256}
    (hstack : R.length + 14 ≤ 1024)
    (hcond : (UInt256.sub (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 164).toNat 32)) (UInt256.land (uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 164).toNat 32)) (UInt256.ofNat 255))) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6347) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6372) (morpho_block_6347_fallthrough_stack (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (R := R)) (morpho_block_6347_fallthrough_memory (mem := mem) (x1 := x1)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (morpho_block_6347_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `morpho_block_6372`. -/
def morpho_block_6372_stack {g : Sat256} {aw : UInt256} {C : ℕ} {x0 : UInt256} {x1 : UInt256} {x3 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {x8 : UInt256} {R : List UInt256} : List UInt256 :=
  (((g.subNat (C + ((78) + (memExpansionCost aw x1 (⟨32⟩ : UInt256)) + (memExpansionCost (M aw x1 (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 384)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw x1 (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 384)) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 416)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw x1 (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 384)) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 416)) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 448)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M aw x1 (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 384)) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 416)) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 448)) (⟨32⟩ : UInt256)) x3 (⟨32⟩ : UInt256))) + 2)).toUInt256) :: (UInt256.ofNat 1) :: x1 :: (UInt256.ofNat 128) :: x3 :: x8 :: x5 :: x6 :: x7 :: x8 :: R)

/-- Final memory for bytecode block summary `morpho_block_6372`. -/
def morpho_block_6372_memory {ee : ExecutionEnv} {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} : ByteArray :=
  (x3.toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 228).toNat 32)).toByteArray.write 0 ((uInt256OfByteArray (ee.calldata.readBytes (UInt256.ofNat 196).toNat 32)).toByteArray.write 0 (x4.toByteArray.write 0 (x2.toByteArray.write 0 mem x1.toNat 32) (x0 + (UInt256.ofNat 384)).toNat 32) (x0 + (UInt256.ofNat 416)).toNat 32) (x0 + (UInt256.ofNat 448)).toNat 32) x3.toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 6372. -/
theorem morpho_block_6372 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : UInt256} {R : List UInt256}
    (hstack : R.length + 12 ≤ 1024)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6372) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6409) (morpho_block_6372_stack (g := g) (aw := aw) (C := C) (x0 := x0) (x1 := x1) (x3 := x3) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (R := R)) (morpho_block_6372_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4)) (M (M (M (M (M aw x1 (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 384)) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 416)) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 448)) (⟨32⟩ : UInt256)) x3 (⟨32⟩ : UInt256)) rdata σ (k + 27) (C + ((80) + (memExpansionCost aw x1 (⟨32⟩ : UInt256)) + (memExpansionCost (M aw x1 (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 384)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw x1 (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 384)) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 416)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw x1 (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 384)) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 416)) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 448)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M aw x1 (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 384)) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 416)) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 448)) (⟨32⟩ : UInt256)) x3 (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 6120) rfl).drop 123 6372 rfl
  have r1 := r0.dup9 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap5 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 128) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.swap4 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 384) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.dup3 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.add d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := RD.genMstore r9 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (UInt256.ofNat 196) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.calldataload d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push2 (UInt256.ofNat 416) d12.head (by evm_ov)
  have d13 := d12.next 3 rfl
  have r14 := r13.dup3 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.add d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := RD.genMstore r15 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push2 (UInt256.ofNat 448) d16.head (by evm_ov)
  have d17 := d16.next 3 rfl
  have r18 := r17.push1 (UInt256.ofNat 228) d17.head (by evm_ov)
  have d18 := d17.next 2 rfl
  have r19 := r18.calldataload d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.swap2 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.add d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := RD.genMstore r21 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.dup3 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.dup1 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := RD.genMstore r24 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.push1 (UInt256.ofNat 1) d25.head (by evm_ov)
  have d26 := d25.next 2 rfl
  have r27 := RD.genGas (RD.normalizeCounters (k' := k + 26) (C' := C + ((78) + (memExpansionCost aw x1 (⟨32⟩ : UInt256)) + (memExpansionCost (M aw x1 (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 384)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw x1 (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 384)) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 416)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw x1 (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 384)) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 416)) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 448)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M aw x1 (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 384)) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 416)) (⟨32⟩ : UInt256)) (x0 + (UInt256.ofNat 448)) (⟨32⟩ : UInt256)) x3 (⟨32⟩ : UInt256)))) r26 (by omega) (by omega)) d26.head (by evm_ov)
  exact RD.normalizeCounters r27 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem morpho_block_6372_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : UInt256} {R : List UInt256}
    (hstack : R.length + 12 ≤ 1024)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6372) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6409) (morpho_block_6372_stack (g := g) (aw := aw) (C := C) (x0 := x0) (x1 := x1) (x3 := x3) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (R := R)) (morpho_block_6372_memory (ee := ee) (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (morpho_block_6372 hstack h)
  exact ⟨_, k', C', h'⟩

/- Unsupported instruction boundary at pc 6409: staticcall (0xfa). No RD transition is asserted. Summaries resume at pc 6410 from a fresh symbolic RD state. -/

/-- Final stack for bytecode block summary `morpho_block_6410_taken`. -/
def morpho_block_6410_taken_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 6410. -/
theorem morpho_block_6410_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.isZero x0) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6410) (x0 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6694) (morpho_block_6410_taken_stack (R := R)) mem aw rdata σ (k + 3) (C + ((16))) := by
  let r0 := h
  have d0 := (Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 6120) rfl).drop 151 6410 rfl
  have r1 := r0.iszero d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 6694) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiT d2.head hcond (Benchmarks.Morpho.MorphoBlue.Bytecode.jumpdest_code immWords (t := 6694) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem morpho_block_6410_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.isZero x0) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6410) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6694) (morpho_block_6410_taken_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (morpho_block_6410_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `morpho_block_6410_fallthrough`. -/
def morpho_block_6410_fallthrough_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 6410. -/
theorem morpho_block_6410_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.isZero x0) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6410) (x0 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6415) (morpho_block_6410_fallthrough_stack (R := R)) mem aw rdata σ (k + 3) (C + ((16))) := by
  let r0 := h
  have d0 := (Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 6120) rfl).drop 151 6410 rfl
  have r1 := r0.iszero d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 6694) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiNT d2.head hcond (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem morpho_block_6410_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.isZero x0) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6410) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6415) (morpho_block_6410_fallthrough_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (morpho_block_6410_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `morpho_block_6415_taken`. -/
def morpho_block_6415_taken_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.land (memLoad x6 mem) x1) :: (UInt256.isZero (UInt256.isZero (UInt256.land (memLoad x6 mem) x1))) :: (UInt256.ofNat 6527) :: x0 :: x2 :: x1 :: x1 :: (UInt256.ofNat 96755043271346810483655308149819952342970126887685366761742111973171219597760) :: x3 :: x4 :: x5 :: x6 :: R)

/-- Automatically generated RD summary for bytecode block at pc 6415. -/
theorem morpho_block_6415_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 14 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.isZero (UInt256.land (memLoad x6 mem) x1))) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6415) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6681) (morpho_block_6415_taken_stack (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) mem (M aw x6 (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((55) + (memExpansionCost aw x6 (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 6120) rfl).drop 154 6415 rfl
  have r1 := r0.pushConst (UInt256.ofNat 96755043271346810483655308149819952342970126887685366761742111973171219597760) (width := 32) (op := .PUSH32) (by decide) d0.head (by evm_ov)
  have d1 := d0.next (Nat.succ 32) rfl
  have r2 := r1.swap3 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup3 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 6527) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.dup4 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup11 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := RD.genMload r7 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.and d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup1 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.iszero d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.iszero d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.swap1 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup2 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 6681) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jumpiT d15.head hcond (Benchmarks.Morpho.MorphoBlue.Bytecode.jumpdest_code immWords (t := 6681) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem morpho_block_6415_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 14 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.isZero (UInt256.land (memLoad x6 mem) x1))) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6415) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6681) (morpho_block_6415_taken_stack (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (morpho_block_6415_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `morpho_block_6415_fallthrough`. -/
def morpho_block_6415_fallthrough_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.land (memLoad x6 mem) x1) :: (UInt256.isZero (UInt256.isZero (UInt256.land (memLoad x6 mem) x1))) :: (UInt256.ofNat 6527) :: x0 :: x2 :: x1 :: x1 :: (UInt256.ofNat 96755043271346810483655308149819952342970126887685366761742111973171219597760) :: x3 :: x4 :: x5 :: x6 :: R)

/-- Automatically generated RD summary for bytecode block at pc 6415. -/
theorem morpho_block_6415_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 14 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.isZero (UInt256.land (memLoad x6 mem) x1))) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6415) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6467) (morpho_block_6415_fallthrough_stack (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) mem (M aw x6 (⟨32⟩ : UInt256)) rdata σ (k + 16) (C + ((55) + (memExpansionCost aw x6 (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 6120) rfl).drop 154 6415 rfl
  have r1 := r0.pushConst (UInt256.ofNat 96755043271346810483655308149819952342970126887685366761742111973171219597760) (width := 32) (op := .PUSH32) (by decide) d0.head (by evm_ov)
  have d1 := d0.next (Nat.succ 32) rfl
  have r2 := r1.swap3 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup3 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 6527) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.dup4 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup11 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := RD.genMload r7 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.and d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup1 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.iszero d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.iszero d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.swap1 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup2 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 6681) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jumpiNT d15.head hcond (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem morpho_block_6415_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 14 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.isZero (UInt256.land (memLoad x6 mem) x1))) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6415) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6467) (morpho_block_6415_fallthrough_stack (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (morpho_block_6415_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `morpho_block_6467`. -/
def morpho_block_6467_stack {mem : ByteArray} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((memLoad (UInt256.ofNat 64) mem) :: (UInt256.ofNat 6481) :: x1 :: (memLoad (UInt256.ofNat 64) mem) :: R)

/-- Automatically generated RD summary for bytecode block at pc 6467. -/
theorem morpho_block_6467 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6467) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 11507) (morpho_block_6467_stack (mem := mem) (x1 := x1) (R := R)) mem (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) rdata σ (k + 9) (C + ((29) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 6467) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 64) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := RD.genMload r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 6481) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.dup3 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (UInt256.ofNat 11507) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jump d8.head (Benchmarks.Morpho.MorphoBlue.Bytecode.jumpdest_code immWords (t := 11507) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem morpho_block_6467_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6467) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 11507) (morpho_block_6467_stack (mem := mem) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (morpho_block_6467 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final memory for bytecode block summary `morpho_block_6481`. -/
def morpho_block_6481_memory {mem : ByteArray} {x1 : UInt256} {x8 : UInt256} : ByteArray :=
  ((UInt256.ofNat 47688019310969423947927603677703526806861028988571120983126164496379122024448).toByteArray.write 0 ((UInt256.ofNat 17).toByteArray.write 0 mem x1.toNat 32) (x1 + x8).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 6481. -/
theorem morpho_block_6481 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : UInt256} {R : List UInt256}
    (hstack : R.length + 12 ≤ 1024)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6481) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 12097) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) (morpho_block_6481_memory (mem := mem) (x1 := x1) (x8 := x8)) (M (M aw x1 (⟨32⟩ : UInt256)) (x1 + x8) (⟨32⟩ : UInt256)) rdata σ (k + 11) (C + ((36) + (memExpansionCost aw x1 (⟨32⟩ : UInt256)) + (memExpansionCost (M aw x1 (⟨32⟩ : UInt256)) (x1 + x8) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 6481) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 17) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.dup3 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := RD.genMstore r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.pushConst (UInt256.ofNat 47688019310969423947927603677703526806861028988571120983126164496379122024448) (width := 32) (op := .PUSH32) (by decide) d4.head (by evm_ov)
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
theorem morpho_block_6481_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : UInt256} {R : List UInt256}
    (hstack : R.length + 12 ≤ 1024)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6481) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 12097) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) (morpho_block_6481_memory (mem := mem) (x1 := x1) (x8 := x8)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (morpho_block_6481 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `morpho_block_6527`. -/
def morpho_block_6527_stack {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {x8 : UInt256} {R : List UInt256} : List UInt256 :=
  (x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R)

/-- Final memory for bytecode block summary `morpho_block_6527`. -/
def morpho_block_6527_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x5 : UInt256} {x6 : UInt256} {x8 : UInt256} : ByteArray :=
  ((keccakWord x8 (UInt256.ofNat 64) ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.land (memLoad x1 ((memLoad x0 mem).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32)) x2).toByteArray.write 0 ((memLoad x0 mem).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) x8.toNat 32) x5.toNat 32)).toByteArray.write 0 ((UInt256.land (memLoad x6 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.land (memLoad x1 ((memLoad x0 mem).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32)) x2).toByteArray.write 0 ((memLoad x0 mem).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) x8.toNat 32) x5.toNat 32)) x2).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.land (memLoad x1 ((memLoad x0 mem).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32)) x2).toByteArray.write 0 ((memLoad x0 mem).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) x8.toNat 32) x5.toNat 32) (UInt256.ofNat 0).toNat 32) x5.toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 6527. -/
theorem morpho_block_6527 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : UInt256} {R : List UInt256}
    (hstack : R.length + 14 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6527) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6659) (morpho_block_6527_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (R := R)) (morpho_block_6527_memory (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x5 := x5) (x6 := x6) (x8 := x8)) (M (M (M (M (M (M (M (M (M (M (M (M (M (M aw x1 (⟨32⟩ : UInt256)) x0 (⟨32⟩ : UInt256)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) x5) x7 (⟨32⟩ : UInt256)) x1 (⟨32⟩ : UInt256)) x8 (⟨32⟩ : UInt256)) x5 (⟨32⟩ : UInt256)) x8 (UInt256.ofNat 64)) x6 (⟨32⟩ : UInt256)) (UInt256.ofNat 0) (⟨32⟩ : UInt256)) x5 (⟨32⟩ : UInt256)) (UInt256.ofNat 0) (UInt256.ofNat 64)) rdata (sstoreAccountMap ee.codeOwner σ (keccakWord (UInt256.ofNat 0) (UInt256.ofNat 64) ((keccakWord x8 (UInt256.ofNat 64) ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.land (memLoad x1 ((memLoad x0 mem).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32)) x2).toByteArray.write 0 ((memLoad x0 mem).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) x8.toNat 32) x5.toNat 32)).toByteArray.write 0 ((UInt256.land (memLoad x6 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.land (memLoad x1 ((memLoad x0 mem).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32)) x2).toByteArray.write 0 ((memLoad x0 mem).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) x8.toNat 32) x5.toNat 32)) x2).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.land (memLoad x1 ((memLoad x0 mem).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32)) x2).toByteArray.write 0 ((memLoad x0 mem).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) x8.toNat 32) x5.toNat 32) (UInt256.ofNat 0).toNat 32) x5.toNat 32)) (UInt256.lor (UInt256.land (UInt256.isZero (UInt256.isZero (UInt256.isZero (UInt256.isZero (memLoad x7 ((memLoad x0 mem).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32)))))) (UInt256.ofNat 255)) (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (UInt256.ofNat 0) (UInt256.ofNat 64) ((keccakWord x8 (UInt256.ofNat 64) ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.land (memLoad x1 ((memLoad x0 mem).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32)) x2).toByteArray.write 0 ((memLoad x0 mem).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) x8.toNat 32) x5.toNat 32)).toByteArray.write 0 ((UInt256.land (memLoad x6 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.land (memLoad x1 ((memLoad x0 mem).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32)) x2).toByteArray.write 0 ((memLoad x0 mem).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) x8.toNat 32) x5.toNat 32)) x2).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.land (memLoad x1 ((memLoad x0 mem).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32)) x2).toByteArray.write 0 ((memLoad x0 mem).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) x8.toNat 32) x5.toNat 32) (UInt256.ofNat 0).toNat 32) x5.toNat 32)) (⟨0⟩ : UInt256))) (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639680)))) k' C' := by
  let r0 := h
  have d0 := Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 6527) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup3 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup3 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := RD.genMload r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.and d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := RD.genMload r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (UInt256.ofNat 64) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := RD.genMload r8 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap1 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.dup2 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := RD.genMstore r11 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.pushConst (UInt256.ofNat 74877112566602207289719083317754815751689506509892373221050099368687940661959) (width := 32) (op := .PUSH32) (by decide) d12.head (by evm_ov)
  have d13 := d12.next (Nat.succ 32) rfl
  have r14 := r13.dup8 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.caller d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.swap3 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := RD.genLog3 r16 d16.head hperm (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.push2 (UInt256.ofNat 6659) d17.head (by evm_ov)
  have d18 := d17.next 3 rfl
  have r19 := r18.dup8 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := RD.genMload r19 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.iszero d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.iszero d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.dup4 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.dup4 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := RD.genMload r24 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.and d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.dup11 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := RD.genMstore r27 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.push1 (UInt256.ofNat 6) d28.head (by evm_ov)
  have d29 := d28.next 2 rfl
  have r30 := r29.dup8 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := RD.genMstore r30 d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.push1 (UInt256.ofNat 64) d31.head (by evm_ov)
  have d32 := d31.next 2 rfl
  have r33 := r32.dup11 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := RD.genKeccak256 r33 d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.dup5 d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.dup10 d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := RD.genMload r36 d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.and d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.push1 (UInt256.ofNat 0) d38.head (by evm_ov)
  have d39 := d38.next 2 rfl
  have r40 := RD.genMstore r39 d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.dup8 d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := RD.genMstore r41 d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.push1 (UInt256.ofNat 64) d42.head (by evm_ov)
  have d43 := d42.next 2 rfl
  have r44 := r43.push1 (UInt256.ofNat 0) d43.head (by evm_ov)
  have d44 := d43.next 2 rfl
  have r45 := RD.genKeccak256 r44 d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := r45.swap1 d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.push1 (UInt256.ofNat 255) d46.head (by evm_ov)
  have d47 := d46.next 2 rfl
  have r48 := r47.pushConst (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639680) (width := 32) (op := .PUSH32) (by decide) d47.head (by evm_ov)
  have d48 := d47.next (Nat.succ 32) rfl
  have r49 := r48.dup4 d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  obtain ⟨_, _, r50⟩ := RD.sload r49 d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := r50.and d50.head (by evm_ov)
  have d51 := d50.next 1 rfl
  have r52 := r51.swap2 d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := r52.iszero d52.head (by evm_ov)
  have d53 := d52.next 1 rfl
  have r54 := r53.iszero d53.head (by evm_ov)
  have d54 := d53.next 1 rfl
  have r55 := r54.and d54.head (by evm_ov)
  have d55 := d54.next 1 rfl
  have r56 := r55.or d55.head (by evm_ov)
  have d56 := d55.next 1 rfl
  have r57 := r56.swap1 d56.head (by evm_ov)
  have d57 := d56.next 1 rfl
  obtain ⟨_, _, r58⟩ := RD.sstore r57 hperm d57.head (by evm_ov)
  have d58 := d57.next 1 rfl
  have r59 := r58.jump d58.head (Benchmarks.Morpho.MorphoBlue.Bytecode.jumpdest_code immWords (t := 6659) rfl rfl) (by evm_ov)
  exact ⟨_, _, r59⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem morpho_block_6527_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : UInt256} {R : List UInt256}
    (hstack : R.length + 14 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6527) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6659) (morpho_block_6527_stack (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (R := R)) (morpho_block_6527_memory (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x5 := x5) (x6 := x6) (x8 := x8)) aw' rdata (sstoreAccountMap ee.codeOwner σ (keccakWord (UInt256.ofNat 0) (UInt256.ofNat 64) ((keccakWord x8 (UInt256.ofNat 64) ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.land (memLoad x1 ((memLoad x0 mem).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32)) x2).toByteArray.write 0 ((memLoad x0 mem).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) x8.toNat 32) x5.toNat 32)).toByteArray.write 0 ((UInt256.land (memLoad x6 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.land (memLoad x1 ((memLoad x0 mem).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32)) x2).toByteArray.write 0 ((memLoad x0 mem).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) x8.toNat 32) x5.toNat 32)) x2).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.land (memLoad x1 ((memLoad x0 mem).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32)) x2).toByteArray.write 0 ((memLoad x0 mem).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) x8.toNat 32) x5.toNat 32) (UInt256.ofNat 0).toNat 32) x5.toNat 32)) (UInt256.lor (UInt256.land (UInt256.isZero (UInt256.isZero (UInt256.isZero (UInt256.isZero (memLoad x7 ((memLoad x0 mem).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32)))))) (UInt256.ofNat 255)) (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (UInt256.ofNat 0) (UInt256.ofNat 64) ((keccakWord x8 (UInt256.ofNat 64) ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.land (memLoad x1 ((memLoad x0 mem).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32)) x2).toByteArray.write 0 ((memLoad x0 mem).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) x8.toNat 32) x5.toNat 32)).toByteArray.write 0 ((UInt256.land (memLoad x6 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.land (memLoad x1 ((memLoad x0 mem).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32)) x2).toByteArray.write 0 ((memLoad x0 mem).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) x8.toNat 32) x5.toNat 32)) x2).toByteArray.write 0 ((UInt256.ofNat 6).toByteArray.write 0 ((UInt256.land (memLoad x1 ((memLoad x0 mem).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32)) x2).toByteArray.write 0 ((memLoad x0 mem).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) x8.toNat 32) x5.toNat 32) (UInt256.ofNat 0).toNat 32) x5.toNat 32)) (⟨0⟩ : UInt256))) (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639680)))) k' C' := by
  obtain ⟨k0, C0, h0⟩ := morpho_block_6527 hstack hperm h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 6659. -/
theorem morpho_block_6659 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6659) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: R) mem aw rdata σ k C)
    : RDret fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) g s0 σ (((UInt256.isZero (UInt256.isZero (memLoad x6 mem))).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32).readWithPadding x7.toNat x7.toNat) := by
  let r0 := h
  have d0 := Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 6659) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := RD.genMload r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.and d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap4 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := RD.genMload r4 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.and d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.swap4 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := RD.genMload r7 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.iszero d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.iszero d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.swap2 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 64) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := RD.genMload r12 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.swap3 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup4 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := RD.genMstore r15 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.caller d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.swap3 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := RD.genLog4 r18 d18.head hperm (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.dup1 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  exact RD.genRet r20 d20.head (by evm_ov)

/-- Final stack for bytecode block summary `morpho_block_6681`. -/
def morpho_block_6681_stack {immWords : String → UInt256} {mem : ByteArray} {x0 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords).size) :: (UInt256.eq (UInt256.land (memLoad x4 mem) x5) x0) :: x2 :: x3 :: x4 :: x5 :: R)

/-- Automatically generated RD summary for bytecode block at pc 6681. -/
theorem morpho_block_6681 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6681) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6467) (morpho_block_6681_stack (immWords := immWords) (mem := mem) (x0 := x0) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) mem (M aw x4 (⟨32⟩ : UInt256)) rdata σ (k + 11) (C + ((34) + (memExpansionCost aw x4 (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 6681) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup5 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup5 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genMload r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.and d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.eq d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.codesize d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (UInt256.ofNat 6467) d9.head (by evm_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jump d10.head (Benchmarks.Morpho.MorphoBlue.Bytecode.jumpdest_code immWords (t := 6467) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r11 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem morpho_block_6681_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6681) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6467) (morpho_block_6681_stack (immWords := immWords) (mem := mem) (x0 := x0) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (morpho_block_6681 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 6694. -/
theorem morpho_block_6694 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hguard0 : x6.toNat + (UInt256.ofNat rdata.size).toNat ≤ rdata.size)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6694) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : RDrev fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) g s0 := by
  let r0 := h
  have d0 := Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 6694) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.returndatasize d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup9 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup3 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := RD.genReturndatacopy r6 d6.head hguard0 (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.returndatasize d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.swap1 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  exact RD.genRev r9 d9.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 6705. -/
theorem morpho_block_6705 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6705) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RDrev fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) g s0 := by
  let r0 := h
  have d0 := Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 6705) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup4 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  exact RD.genRev r3 d3.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 6709. -/
theorem morpho_block_6709 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6709) R mem aw rdata σ k C)
    : RDrev fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) g s0 := by
  let r0 := h
  have d0 := Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 6709) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pushConst (UInt256.ofNat 35408467139433450592217433187231851964531694900788300625387963629091585785856) (width := 32) (op := .PUSH32) (by decide) d1.head (by evm_ov)
  have d2 := d1.next (Nat.succ 32) rfl
  have r3 := r2.push1 (UInt256.ofNat 0) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := RD.genMstore r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 65) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push1 (UInt256.ofNat 4) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := RD.genMstore r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (UInt256.ofNat 36) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.push1 (UInt256.ofNat 0) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  exact RD.genRev r9 d9.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 6756. -/
theorem morpho_block_6756 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6756) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem aw rdata σ k C)
    : RDrev fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) g s0 := by
  let r0 := h
  have d0 := Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 6756) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup9 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  exact RD.genRev r3 d3.head (by evm_ov)

/-- Final stack for bytecode block summary `morpho_block_6760_taken`. -/
def morpho_block_6760_taken_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 6760. -/
theorem morpho_block_6760_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6760) (x0 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 440) (morpho_block_6760_taken_stack (R := R)) mem aw rdata σ (k + 5) (C + ((18))) := by
  let r0 := h
  have d0 := Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 6760) rfl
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
theorem morpho_block_6760_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6760) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 440) (morpho_block_6760_taken_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (morpho_block_6760_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `morpho_block_6760_fallthrough`. -/
def morpho_block_6760_fallthrough_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 6760. -/
theorem morpho_block_6760_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6760) (x0 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6767) (morpho_block_6760_fallthrough_stack (R := R)) mem aw rdata σ (k + 5) (C + ((18))) := by
  let r0 := h
  have d0 := Benchmarks.Morpho.MorphoBlue.Bytecode.decodes_code immWords (t := 6760) rfl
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
theorem morpho_block_6760_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : ee.weiValue = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6760) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.Morpho.MorphoBlue.immutableLayout.runtime Benchmarks.Morpho.MorphoBlue.morphoBytecode immWords) ee g s0 (UInt256.ofNat 6767) (morpho_block_6760_fallthrough_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (morpho_block_6760_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

end morphoBlocks
