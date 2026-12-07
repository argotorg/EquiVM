import Reasoning.Reach
import Benchmarks.Midnight.Bytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace midnightBlocks

set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `midnight_block_21130`. -/
def midnight_block_21130_stack {ee : ExecutionEnv} {mem : ByteArray} {σ : AccountMap} {x2 : UInt256} {x3 : UInt256} {x5 : UInt256} {R : List UInt256} : List UInt256 :=
  (((sstoreAccountMap ee.codeOwner σ ((UInt256.ofNat 2) + (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 (x5.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32))) (UInt256.lor (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((UInt256.ofNat 2) + (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 (x5.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32))) (⟨0⟩ : UInt256))) (UInt256.lnot (UInt256.shiftLeft (UInt256.ofNat 255) (UInt256.ofNat 144)))) (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 146)))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((UInt256.ofNat 4).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad (x3 + (UInt256.ofNat 64)) ((UInt256.ofNat 1).toByteArray.write 0 (x5.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32))).toByteArray.write 0 ((UInt256.ofNat 1).toByteArray.write 0 (x5.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32)) (⟨0⟩ : UInt256))) :: ((memLoad (UInt256.ofNat 64) ((UInt256.ofNat 4).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad (x3 + (UInt256.ofNat 64)) ((UInt256.ofNat 1).toByteArray.write 0 (x5.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32))).toByteArray.write 0 ((UInt256.ofNat 1).toByteArray.write 0 (x5.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32)) + (UInt256.ofNat 32)) :: (memLoad (UInt256.ofNat 64) ((UInt256.ofNat 4).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad (x3 + (UInt256.ofNat 64)) ((UInt256.ofNat 1).toByteArray.write 0 (x5.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32))).toByteArray.write 0 ((UInt256.ofNat 1).toByteArray.write 0 (x5.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32)) :: ((sstoreAccountMap ee.codeOwner σ ((UInt256.ofNat 2) + (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 (x5.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32))) (UInt256.lor (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((UInt256.ofNat 2) + (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 (x5.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32))) (⟨0⟩ : UInt256))) (UInt256.lnot (UInt256.shiftLeft (UInt256.ofNat 255) (UInt256.ofNat 144)))) (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 146)))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((UInt256.ofNat 4).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad (x3 + (UInt256.ofNat 64)) ((UInt256.ofNat 1).toByteArray.write 0 (x5.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32))).toByteArray.write 0 ((UInt256.ofNat 1).toByteArray.write 0 (x5.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32)) (⟨0⟩ : UInt256))) :: (x3 + (UInt256.ofNat 64)) :: ((UInt256.ofNat 2) + (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 (x5.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32))) :: x3 :: x5 :: x2 :: R)

/-- Final memory for bytecode block summary `midnight_block_21130`. -/
def midnight_block_21130_memory {ee : ExecutionEnv} {mem : ByteArray} {σ : AccountMap} {x3 : UInt256} {x5 : UInt256} : ByteArray :=
  ((UInt256.land ((sstoreAccountMap ee.codeOwner σ ((UInt256.ofNat 2) + (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 (x5.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32))) (UInt256.lor (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((UInt256.ofNat 2) + (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 (x5.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32))) (⟨0⟩ : UInt256))) (UInt256.lnot (UInt256.shiftLeft (UInt256.ofNat 255) (UInt256.ofNat 144)))) (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 146)))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((UInt256.ofNat 4).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad (x3 + (UInt256.ofNat 64)) ((UInt256.ofNat 1).toByteArray.write 0 (x5.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32))).toByteArray.write 0 ((UInt256.ofNat 1).toByteArray.write 0 (x5.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32)) (⟨0⟩ : UInt256))) (UInt256.ofNat 65535)).toByteArray.write 0 ((UInt256.ofNat 4).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad (x3 + (UInt256.ofNat 64)) ((UInt256.ofNat 1).toByteArray.write 0 (x5.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32))).toByteArray.write 0 ((UInt256.ofNat 1).toByteArray.write 0 (x5.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32) (memLoad (UInt256.ofNat 64) ((UInt256.ofNat 4).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad (x3 + (UInt256.ofNat 64)) ((UInt256.ofNat 1).toByteArray.write 0 (x5.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32))).toByteArray.write 0 ((UInt256.ofNat 1).toByteArray.write 0 (x5.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 21130. -/
theorem midnight_block_21130 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 21130) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 21213) (midnight_block_21130_stack (ee := ee) (mem := mem) (σ := σ) (x2 := x2) (x3 := x3) (x5 := x5) (R := R)) (midnight_block_21130_memory (ee := ee) (mem := mem) (σ := σ) (x3 := x3) (x5 := x5)) (M (M (M (M (M (M (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 64)) (x3 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 64)) (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) ((UInt256.ofNat 4).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad (x3 + (UInt256.ofNat 64)) ((UInt256.ofNat 1).toByteArray.write 0 (x5.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32))).toByteArray.write 0 ((UInt256.ofNat 1).toByteArray.write 0 (x5.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32) (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32)) (⟨32⟩ : UInt256)) rdata (sstoreAccountMap ee.codeOwner σ ((UInt256.ofNat 2) + (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 (x5.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32))) (UInt256.lor (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((UInt256.ofNat 2) + (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 (x5.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32))) (⟨0⟩ : UInt256))) (UInt256.lnot (UInt256.shiftLeft (UInt256.ofNat 255) (UInt256.ofNat 144)))) (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 146)))) k' C' := by
  let r0 := h
  have d0 := Benchmarks.Midnight.Bytecode.decodes_code (t := 21130) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap4 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.pop d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup2 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push0 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := RD.genMstore r9 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (UInt256.ofNat 1) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.push1 (UInt256.ofNat 32) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := RD.genMstore r12 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (UInt256.ofNat 64) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.push0 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := RD.genKeccak256 r15 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (UInt256.ofNat 2) d16.head (by evm_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.add d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.push1 (UInt256.ofNat 1) d18.head (by evm_ov)
  have d19 := d18.next 2 rfl
  have r20 := r19.push1 (UInt256.ofNat 146) d19.head (by evm_ov)
  have d20 := d19.next 2 rfl
  have r21 := r20.shl d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.push1 (UInt256.ofNat 255) d21.head (by evm_ov)
  have d22 := d21.next 2 rfl
  have r23 := r22.push1 (UInt256.ofNat 144) d22.head (by evm_ov)
  have d23 := d22.next 2 rfl
  have r24 := r23.shl d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.not d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.dup3 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  obtain ⟨_, _, r27⟩ := RD.sload r26 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.and d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.or d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.dup2 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  obtain ⟨_, _, r31⟩ := RD.sstore r30 hperm d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.push1 (UInt256.ofNat 64) d31.head (by evm_ov)
  have d32 := d31.next 2 rfl
  have r33 := r32.dup3 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.add d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.dup1 d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := RD.genMload r35 d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.push1 (UInt256.ofNat 1) d36.head (by evm_ov)
  have d37 := d36.next 2 rfl
  have r38 := r37.push1 (UInt256.ofNat 1) d37.head (by evm_ov)
  have d38 := d37.next 2 rfl
  have r39 := r38.push1 (UInt256.ofNat 160) d38.head (by evm_ov)
  have d39 := d38.next 2 rfl
  have r40 := r39.shl d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.sub d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.and d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.push0 d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := RD.genMstore r43 d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.push1 (UInt256.ofNat 4) d44.head (by evm_ov)
  have d45 := d44.next 2 rfl
  have r46 := r45.push1 (UInt256.ofNat 32) d45.head (by evm_ov)
  have d46 := d45.next 2 rfl
  have r47 := RD.genMstore r46 d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := r47.push1 (UInt256.ofNat 64) d47.head (by evm_ov)
  have d48 := d47.next 2 rfl
  have r49 := r48.push0 d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := RD.genKeccak256 r49 d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := r50.push1 (UInt256.ofNat 64) d50.head (by evm_ov)
  have d51 := d50.next 2 rfl
  have r52 := RD.genMload r51 d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := r52.swap1 d52.head (by evm_ov)
  have d53 := d52.next 1 rfl
  obtain ⟨_, _, r54⟩ := RD.sload r53 d53.head (by evm_ov)
  have d54 := d53.next 1 rfl
  have r55 := r54.swap1 d54.head (by evm_ov)
  have d55 := d54.next 1 rfl
  have r56 := r55.push2 (UInt256.ofNat 65535) d55.head (by evm_ov)
  have d56 := d55.next 3 rfl
  have r57 := r56.dup3 d56.head (by evm_ov)
  have d57 := d56.next 1 rfl
  have r58 := r57.and d57.head (by evm_ov)
  have d58 := d57.next 1 rfl
  have r59 := r58.dup2 d58.head (by evm_ov)
  have d59 := d58.next 1 rfl
  have r60 := RD.genMstore r59 d59.head (by evm_ov)
  have d60 := d59.next 1 rfl
  have r61 := r60.push1 (UInt256.ofNat 32) d60.head (by evm_ov)
  have d61 := d60.next 2 rfl
  have r62 := r61.dup2 d61.head (by evm_ov)
  have d62 := d61.next 1 rfl
  have r63 := r62.add d62.head (by evm_ov)
  have d63 := d62.next 1 rfl
  have r64 := r63.dup3 d63.head (by evm_ov)
  exact ⟨_, _, r64⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_21130_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 21130) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 21213) (midnight_block_21130_stack (ee := ee) (mem := mem) (σ := σ) (x2 := x2) (x3 := x3) (x5 := x5) (R := R)) (midnight_block_21130_memory (ee := ee) (mem := mem) (σ := σ) (x3 := x3) (x5 := x5)) aw' rdata (sstoreAccountMap ee.codeOwner σ ((UInt256.ofNat 2) + (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 (x5.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32))) (UInt256.lor (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((UInt256.ofNat 2) + (keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 (x5.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32))) (⟨0⟩ : UInt256))) (UInt256.lnot (UInt256.shiftLeft (UInt256.ofNat 255) (UInt256.ofNat 144)))) (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 146)))) k' C' := by
  obtain ⟨k0, C0, h0⟩ := midnight_block_21130 hstack hperm h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_21213`. -/
def midnight_block_21213_stack {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  (x2 :: (UInt256.ofNat 224) :: (UInt256.ofNat 21305) :: x2 :: x1 :: (x2 + (UInt256.ofNat 64)) :: (x2 + (UInt256.ofNat 96)) :: (x2 + (UInt256.ofNat 128)) :: (x2 + (UInt256.ofNat 160)) :: (x2 + (UInt256.ofNat 192)) :: R)

/-- Final memory for bytecode block summary `midnight_block_21213`. -/
def midnight_block_21213_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} : ByteArray :=
  ((UInt256.land (UInt256.ofNat 65535) (UInt256.shiftRight x3 (UInt256.ofNat 96))).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 65535) (UInt256.shiftRight x3 (UInt256.ofNat 80))).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 65535) (UInt256.shiftRight x3 (UInt256.ofNat 64))).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 65535) (UInt256.shiftRight x3 (UInt256.ofNat 48))).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 65535) (UInt256.shiftRight x3 (UInt256.ofNat 32))).toByteArray.write 0 ((UInt256.land (UInt256.ofNat 65535) (UInt256.shiftRight x0 (UInt256.ofNat 16))).toByteArray.write 0 mem x1.toNat 32) (x2 + (UInt256.ofNat 64)).toNat 32) (x2 + (UInt256.ofNat 96)).toNat 32) (x2 + (UInt256.ofNat 128)).toNat 32) (x2 + (UInt256.ofNat 160)).toNat 32) (x2 + (UInt256.ofNat 192)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 21213. -/
theorem midnight_block_21213 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 21213) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 18444) (midnight_block_21213_stack (x1 := x1) (x2 := x2) (R := R)) (midnight_block_21213_memory (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3)) (M (M (M (M (M (M aw x1 (⟨32⟩ : UInt256)) (x2 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) (x2 + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) (x2 + (UInt256.ofNat 128)) (⟨32⟩ : UInt256)) (x2 + (UInt256.ofNat 160)) (⟨32⟩ : UInt256)) (x2 + (UInt256.ofNat 192)) (⟨32⟩ : UInt256)) rdata σ (k + 64) (C + ((197) + (memExpansionCost aw x1 (⟨32⟩ : UInt256)) + (memExpansionCost (M aw x1 (⟨32⟩ : UInt256)) (x2 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw x1 (⟨32⟩ : UInt256)) (x2 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) (x2 + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw x1 (⟨32⟩ : UInt256)) (x2 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) (x2 + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) (x2 + (UInt256.ofNat 128)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M aw x1 (⟨32⟩ : UInt256)) (x2 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) (x2 + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) (x2 + (UInt256.ofNat 128)) (⟨32⟩ : UInt256)) (x2 + (UInt256.ofNat 160)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M (M (M aw x1 (⟨32⟩ : UInt256)) (x2 + (UInt256.ofNat 64)) (⟨32⟩ : UInt256)) (x2 + (UInt256.ofNat 96)) (⟨32⟩ : UInt256)) (x2 + (UInt256.ofNat 128)) (⟨32⟩ : UInt256)) (x2 + (UInt256.ofNat 160)) (⟨32⟩ : UInt256)) (x2 + (UInt256.ofNat 192)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Benchmarks.Midnight.Bytecode.decodes_code (t := 21130) rfl).drop 64 21213 rfl
  have r1 := r0.push1 (UInt256.ofNat 16) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.shr d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 65535) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.and d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 64) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.dup3 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.add d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup4 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (UInt256.ofNat 32) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.shr d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push2 (UInt256.ofNat 65535) d12.head (by evm_ov)
  have d13 := d12.next 3 rfl
  have r14 := r13.and d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup2 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := RD.genMstore r15 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (UInt256.ofNat 96) d16.head (by evm_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.dup4 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.add d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.swap1 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.dup5 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.push1 (UInt256.ofNat 48) d21.head (by evm_ov)
  have d22 := d21.next 2 rfl
  have r23 := r22.shr d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.push2 (UInt256.ofNat 65535) d23.head (by evm_ov)
  have d24 := d23.next 3 rfl
  have r25 := r24.and d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.dup3 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := RD.genMstore r26 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.push1 (UInt256.ofNat 128) d27.head (by evm_ov)
  have d28 := d27.next 2 rfl
  have r29 := r28.dup5 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.add d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.swap3 d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.dup6 d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.push1 (UInt256.ofNat 64) d32.head (by evm_ov)
  have d33 := d32.next 2 rfl
  have r34 := r33.shr d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.push2 (UInt256.ofNat 65535) d34.head (by evm_ov)
  have d35 := d34.next 3 rfl
  have r36 := r35.and d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.dup5 d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := RD.genMstore r37 d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.push1 (UInt256.ofNat 160) d38.head (by evm_ov)
  have d39 := d38.next 2 rfl
  have r40 := r39.dup6 d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.add d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.swap5 d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.dup7 d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.push1 (UInt256.ofNat 80) d43.head (by evm_ov)
  have d44 := d43.next 2 rfl
  have r45 := r44.shr d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := r45.push2 (UInt256.ofNat 65535) d45.head (by evm_ov)
  have d46 := d45.next 3 rfl
  have r47 := r46.and d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := r47.dup7 d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  have r49 := RD.genMstore r48 d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := r49.push1 (UInt256.ofNat 192) d49.head (by evm_ov)
  have d50 := d49.next 2 rfl
  have r51 := r50.dup2 d50.head (by evm_ov)
  have d51 := d50.next 1 rfl
  have r52 := r51.add d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := r52.swap7 d52.head (by evm_ov)
  have d53 := d52.next 1 rfl
  have r54 := r53.push1 (UInt256.ofNat 96) d53.head (by evm_ov)
  have d54 := d53.next 2 rfl
  have r55 := r54.shr d54.head (by evm_ov)
  have d55 := d54.next 1 rfl
  have r56 := r55.push2 (UInt256.ofNat 65535) d55.head (by evm_ov)
  have d56 := d55.next 3 rfl
  have r57 := r56.and d56.head (by evm_ov)
  have d57 := d56.next 1 rfl
  have r58 := r57.dup8 d57.head (by evm_ov)
  have d58 := d57.next 1 rfl
  have r59 := RD.genMstore r58 d58.head (by evm_ov)
  have d59 := d58.next 1 rfl
  have r60 := r59.push2 (UInt256.ofNat 21305) d59.head (by evm_ov)
  have d60 := d59.next 3 rfl
  have r61 := r60.push1 (UInt256.ofNat 224) d60.head (by evm_ov)
  have d61 := d60.next 2 rfl
  have r62 := r61.dup3 d61.head (by evm_ov)
  have d62 := d61.next 1 rfl
  have r63 := r62.push2 (UInt256.ofNat 18444) d62.head (by evm_ov)
  have d63 := d62.next 3 rfl
  have r64 := r63.jump d63.head (Benchmarks.Midnight.Bytecode.jumpdest_code (t := 18444) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r64 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_21213_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 21213) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 18444) (midnight_block_21213_stack (x1 := x1) (x2 := x2) (R := R)) (midnight_block_21213_memory (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_21213 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_21305`. -/
def midnight_block_21305_stack {ee : ExecutionEnv} {mem : ByteArray} {σ : AccountMap} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {x8 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.land (UInt256.lnot (UInt256.ofNat 1208907372870555465154560)) ((sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner σ x8 (UInt256.lor (UInt256.land (UInt256.ofNat 4294901760) (UInt256.shiftLeft (memLoad x1 mem) (UInt256.ofNat 16))) (UInt256.lor (UInt256.land (memLoad x0 mem) (UInt256.ofNat 65535)) (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD x8 (⟨0⟩ : UInt256))) (UInt256.lnot (UInt256.ofNat 4294967295)))))) x8 (UInt256.lor (UInt256.land (UInt256.ofNat 281470681743360) (UInt256.shiftLeft (memLoad x2 mem) (UInt256.ofNat 32))) (UInt256.land (UInt256.lnot (UInt256.ofNat 281470681743360)) ((sstoreAccountMap ee.codeOwner σ x8 (UInt256.lor (UInt256.land (UInt256.ofNat 4294901760) (UInt256.shiftLeft (memLoad x1 mem) (UInt256.ofNat 16))) (UInt256.lor (UInt256.land (memLoad x0 mem) (UInt256.ofNat 65535)) (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD x8 (⟨0⟩ : UInt256))) (UInt256.lnot (UInt256.ofNat 4294967295)))))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD x8 (⟨0⟩ : UInt256)))))) x8 (UInt256.lor (UInt256.land (UInt256.ofNat 18446462598732840960) (UInt256.shiftLeft (memLoad x3 mem) (UInt256.ofNat 48))) (UInt256.land (UInt256.lnot (UInt256.ofNat 18446462598732840960)) ((sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner σ x8 (UInt256.lor (UInt256.land (UInt256.ofNat 4294901760) (UInt256.shiftLeft (memLoad x1 mem) (UInt256.ofNat 16))) (UInt256.lor (UInt256.land (memLoad x0 mem) (UInt256.ofNat 65535)) (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD x8 (⟨0⟩ : UInt256))) (UInt256.lnot (UInt256.ofNat 4294967295)))))) x8 (UInt256.lor (UInt256.land (UInt256.ofNat 281470681743360) (UInt256.shiftLeft (memLoad x2 mem) (UInt256.ofNat 32))) (UInt256.land (UInt256.lnot (UInt256.ofNat 281470681743360)) ((sstoreAccountMap ee.codeOwner σ x8 (UInt256.lor (UInt256.land (UInt256.ofNat 4294901760) (UInt256.shiftLeft (memLoad x1 mem) (UInt256.ofNat 16))) (UInt256.lor (UInt256.land (memLoad x0 mem) (UInt256.ofNat 65535)) (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD x8 (⟨0⟩ : UInt256))) (UInt256.lnot (UInt256.ofNat 4294967295)))))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD x8 (⟨0⟩ : UInt256)))))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD x8 (⟨0⟩ : UInt256)))))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD x8 (⟨0⟩ : UInt256)))) :: (memLoad x4 mem) :: x5 :: x6 :: x7 :: x8 :: R)

/-- Automatically generated RD summary for bytecode block at pc 21305. -/
theorem midnight_block_21305 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 21305) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 21420) (midnight_block_21305_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (R := R)) mem (M (M (M (M (M aw x0 (⟨32⟩ : UInt256)) x1 (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) x3 (⟨32⟩ : UInt256)) x4 (⟨32⟩ : UInt256)) rdata (sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner σ x8 (UInt256.lor (UInt256.land (UInt256.ofNat 4294901760) (UInt256.shiftLeft (memLoad x1 mem) (UInt256.ofNat 16))) (UInt256.lor (UInt256.land (memLoad x0 mem) (UInt256.ofNat 65535)) (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD x8 (⟨0⟩ : UInt256))) (UInt256.lnot (UInt256.ofNat 4294967295)))))) x8 (UInt256.lor (UInt256.land (UInt256.ofNat 281470681743360) (UInt256.shiftLeft (memLoad x2 mem) (UInt256.ofNat 32))) (UInt256.land (UInt256.lnot (UInt256.ofNat 281470681743360)) ((sstoreAccountMap ee.codeOwner σ x8 (UInt256.lor (UInt256.land (UInt256.ofNat 4294901760) (UInt256.shiftLeft (memLoad x1 mem) (UInt256.ofNat 16))) (UInt256.lor (UInt256.land (memLoad x0 mem) (UInt256.ofNat 65535)) (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD x8 (⟨0⟩ : UInt256))) (UInt256.lnot (UInt256.ofNat 4294967295)))))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD x8 (⟨0⟩ : UInt256)))))) x8 (UInt256.lor (UInt256.land (UInt256.ofNat 18446462598732840960) (UInt256.shiftLeft (memLoad x3 mem) (UInt256.ofNat 48))) (UInt256.land (UInt256.lnot (UInt256.ofNat 18446462598732840960)) ((sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner σ x8 (UInt256.lor (UInt256.land (UInt256.ofNat 4294901760) (UInt256.shiftLeft (memLoad x1 mem) (UInt256.ofNat 16))) (UInt256.lor (UInt256.land (memLoad x0 mem) (UInt256.ofNat 65535)) (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD x8 (⟨0⟩ : UInt256))) (UInt256.lnot (UInt256.ofNat 4294967295)))))) x8 (UInt256.lor (UInt256.land (UInt256.ofNat 281470681743360) (UInt256.shiftLeft (memLoad x2 mem) (UInt256.ofNat 32))) (UInt256.land (UInt256.lnot (UInt256.ofNat 281470681743360)) ((sstoreAccountMap ee.codeOwner σ x8 (UInt256.lor (UInt256.land (UInt256.ofNat 4294901760) (UInt256.shiftLeft (memLoad x1 mem) (UInt256.ofNat 16))) (UInt256.lor (UInt256.land (memLoad x0 mem) (UInt256.ofNat 65535)) (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD x8 (⟨0⟩ : UInt256))) (UInt256.lnot (UInt256.ofNat 4294967295)))))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD x8 (⟨0⟩ : UInt256)))))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD x8 (⟨0⟩ : UInt256)))))) k' C' := by
  let r0 := h
  have d0 := Benchmarks.Midnight.Bytecode.decodes_code (t := 21305) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := RD.genMload r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup9 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  obtain ⟨_, _, r4⟩ := RD.sload r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genMload r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push4 (UInt256.ofNat 4294967295) d6.head (by evm_ov)
  have d7 := d6.next 5 rfl
  have r8 := r7.not d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.swap1 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap3 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.and d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push2 (UInt256.ofNat 65535) d11.head (by evm_ov)
  have d12 := d11.next 3 rfl
  have r13 := r12.swap1 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.swap2 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.and d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.or d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push1 (UInt256.ofNat 16) d16.head (by evm_ov)
  have d17 := d16.next 2 rfl
  have r18 := r17.swap2 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.swap1 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.swap2 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.shl d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.push4 (UInt256.ofNat 4294901760) d21.head (by evm_ov)
  have d22 := d21.next 5 rfl
  have r23 := r22.and d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.or d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.dup8 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  obtain ⟨_, _, r26⟩ := RD.sstore r25 hperm d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := RD.genMload r26 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.dup7 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  obtain ⟨_, _, r29⟩ := RD.sload r28 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.pushConst (UInt256.ofNat 281470681743360) (width := 6) (op := .PUSH6) (by decide) d29.head (by evm_ov)
  have d30 := d29.next (Nat.succ 6) rfl
  have r31 := r30.not d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.and d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.push1 (UInt256.ofNat 32) d32.head (by evm_ov)
  have d33 := d32.next 2 rfl
  have r34 := r33.swap2 d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.swap1 d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.swap2 d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.shl d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.pushConst (UInt256.ofNat 281470681743360) (width := 6) (op := .PUSH6) (by decide) d37.head (by evm_ov)
  have d38 := d37.next (Nat.succ 6) rfl
  have r39 := r38.and d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.or d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.dup7 d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  obtain ⟨_, _, r42⟩ := RD.sstore r41 hperm d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := RD.genMload r42 d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.dup6 d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  obtain ⟨_, _, r45⟩ := RD.sload r44 d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := r45.pushConst (UInt256.ofNat 18446462598732840960) (width := 8) (op := .PUSH8) (by decide) d45.head (by evm_ov)
  have d46 := d45.next (Nat.succ 8) rfl
  have r47 := r46.not d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := r47.and d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  have r49 := r48.push1 (UInt256.ofNat 48) d48.head (by evm_ov)
  have d49 := d48.next 2 rfl
  have r50 := r49.swap2 d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := r50.swap1 d50.head (by evm_ov)
  have d51 := d50.next 1 rfl
  have r52 := r51.swap2 d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := r52.shl d52.head (by evm_ov)
  have d53 := d52.next 1 rfl
  have r54 := r53.pushConst (UInt256.ofNat 18446462598732840960) (width := 8) (op := .PUSH8) (by decide) d53.head (by evm_ov)
  have d54 := d53.next (Nat.succ 8) rfl
  have r55 := r54.and d54.head (by evm_ov)
  have d55 := d54.next 1 rfl
  have r56 := r55.or d55.head (by evm_ov)
  have d56 := d55.next 1 rfl
  have r57 := r56.dup6 d56.head (by evm_ov)
  have d57 := d56.next 1 rfl
  obtain ⟨_, _, r58⟩ := RD.sstore r57 hperm d57.head (by evm_ov)
  have d58 := d57.next 1 rfl
  have r59 := RD.genMload r58 d58.head (by evm_ov)
  have d59 := d58.next 1 rfl
  have r60 := r59.dup5 d59.head (by evm_ov)
  have d60 := d59.next 1 rfl
  obtain ⟨_, _, r61⟩ := RD.sload r60 d60.head (by evm_ov)
  have d61 := d60.next 1 rfl
  have r62 := r61.pushConst (UInt256.ofNat 1208907372870555465154560) (width := 10) (op := .PUSH10) (by decide) d61.head (by evm_ov)
  have d62 := d61.next (Nat.succ 10) rfl
  have r63 := r62.not d62.head (by evm_ov)
  have d63 := d62.next 1 rfl
  have r64 := r63.and d63.head (by evm_ov)
  exact ⟨_, _, r64⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_21305_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : UInt256} {R : List UInt256}
    (hstack : R.length + 11 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 21305) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 21420) (midnight_block_21305_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (R := R)) mem aw' rdata (sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner σ x8 (UInt256.lor (UInt256.land (UInt256.ofNat 4294901760) (UInt256.shiftLeft (memLoad x1 mem) (UInt256.ofNat 16))) (UInt256.lor (UInt256.land (memLoad x0 mem) (UInt256.ofNat 65535)) (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD x8 (⟨0⟩ : UInt256))) (UInt256.lnot (UInt256.ofNat 4294967295)))))) x8 (UInt256.lor (UInt256.land (UInt256.ofNat 281470681743360) (UInt256.shiftLeft (memLoad x2 mem) (UInt256.ofNat 32))) (UInt256.land (UInt256.lnot (UInt256.ofNat 281470681743360)) ((sstoreAccountMap ee.codeOwner σ x8 (UInt256.lor (UInt256.land (UInt256.ofNat 4294901760) (UInt256.shiftLeft (memLoad x1 mem) (UInt256.ofNat 16))) (UInt256.lor (UInt256.land (memLoad x0 mem) (UInt256.ofNat 65535)) (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD x8 (⟨0⟩ : UInt256))) (UInt256.lnot (UInt256.ofNat 4294967295)))))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD x8 (⟨0⟩ : UInt256)))))) x8 (UInt256.lor (UInt256.land (UInt256.ofNat 18446462598732840960) (UInt256.shiftLeft (memLoad x3 mem) (UInt256.ofNat 48))) (UInt256.land (UInt256.lnot (UInt256.ofNat 18446462598732840960)) ((sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner σ x8 (UInt256.lor (UInt256.land (UInt256.ofNat 4294901760) (UInt256.shiftLeft (memLoad x1 mem) (UInt256.ofNat 16))) (UInt256.lor (UInt256.land (memLoad x0 mem) (UInt256.ofNat 65535)) (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD x8 (⟨0⟩ : UInt256))) (UInt256.lnot (UInt256.ofNat 4294967295)))))) x8 (UInt256.lor (UInt256.land (UInt256.ofNat 281470681743360) (UInt256.shiftLeft (memLoad x2 mem) (UInt256.ofNat 32))) (UInt256.land (UInt256.lnot (UInt256.ofNat 281470681743360)) ((sstoreAccountMap ee.codeOwner σ x8 (UInt256.lor (UInt256.land (UInt256.ofNat 4294901760) (UInt256.shiftLeft (memLoad x1 mem) (UInt256.ofNat 16))) (UInt256.lor (UInt256.land (memLoad x0 mem) (UInt256.ofNat 65535)) (UInt256.land (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD x8 (⟨0⟩ : UInt256))) (UInt256.lnot (UInt256.ofNat 4294967295)))))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD x8 (⟨0⟩ : UInt256)))))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD x8 (⟨0⟩ : UInt256)))))) k' C' := by
  obtain ⟨k0, C0, h0⟩ := midnight_block_21305 hstack hperm h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_21420`. -/
def midnight_block_21420_stack {x5 : UInt256} {R : List UInt256} : List UInt256 :=
  ((⟨0⟩ : UInt256) :: x5 :: R)

/-- Final memory for bytecode block summary `midnight_block_21420`. -/
def midnight_block_21420_memory {mem : ByteArray} {x4 : UInt256} : ByteArray :=
  ((UInt256.ofNat 5).toByteArray.write 0 ((UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) (memLoad x4 mem)).toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 21420. -/
theorem midnight_block_21420 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 21420) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 21514) (midnight_block_21420_stack (x5 := x5) (R := R)) (midnight_block_21420_memory (mem := mem) (x4 := x4)) (M (M (M (M (M aw x2 (⟨32⟩ : UInt256)) x3 (⟨32⟩ : UInt256)) x4 (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) rdata (sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner σ x5 (UInt256.lor (UInt256.land (UInt256.ofNat 1208907372870555465154560) (UInt256.shiftLeft x1 (UInt256.ofNat 64))) x0)) x5 (UInt256.lor (UInt256.land (UInt256.shiftLeft (UInt256.ofNat 65535) (UInt256.ofNat 80)) (UInt256.shiftLeft (memLoad x2 mem) (UInt256.ofNat 80))) (UInt256.land (UInt256.lnot (UInt256.shiftLeft (UInt256.ofNat 65535) (UInt256.ofNat 80))) ((sstoreAccountMap ee.codeOwner σ x5 (UInt256.lor (UInt256.land (UInt256.ofNat 1208907372870555465154560) (UInt256.shiftLeft x1 (UInt256.ofNat 64))) x0)).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD x5 (⟨0⟩ : UInt256)))))) x5 (UInt256.lor (UInt256.land (UInt256.shiftLeft (UInt256.ofNat 65535) (UInt256.ofNat 96)) (UInt256.shiftLeft (memLoad x3 mem) (UInt256.ofNat 96))) (UInt256.land (UInt256.lnot (UInt256.shiftLeft (UInt256.ofNat 65535) (UInt256.ofNat 96))) ((sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner σ x5 (UInt256.lor (UInt256.land (UInt256.ofNat 1208907372870555465154560) (UInt256.shiftLeft x1 (UInt256.ofNat 64))) x0)) x5 (UInt256.lor (UInt256.land (UInt256.shiftLeft (UInt256.ofNat 65535) (UInt256.ofNat 80)) (UInt256.shiftLeft (memLoad x2 mem) (UInt256.ofNat 80))) (UInt256.land (UInt256.lnot (UInt256.shiftLeft (UInt256.ofNat 65535) (UInt256.ofNat 80))) ((sstoreAccountMap ee.codeOwner σ x5 (UInt256.lor (UInt256.land (UInt256.ofNat 1208907372870555465154560) (UInt256.shiftLeft x1 (UInt256.ofNat 64))) x0)).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD x5 (⟨0⟩ : UInt256)))))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD x5 (⟨0⟩ : UInt256)))))) k' C' := by
  let r0 := h
  have d0 := (Benchmarks.Midnight.Bytecode.decodes_code (t := 21305) rfl).drop 64 21420 rfl
  have r1 := r0.push1 (UInt256.ofNat 64) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.swap2 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.shl d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.pushConst (UInt256.ofNat 1208907372870555465154560) (width := 10) (op := .PUSH10) (by decide) d5.head (by evm_ov)
  have d6 := d5.next (Nat.succ 10) rfl
  have r7 := r6.and d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.or d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup5 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  obtain ⟨_, _, r10⟩ := RD.sstore r9 hperm d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := RD.genMload r10 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.dup4 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  obtain ⟨_, _, r13⟩ := RD.sload r12 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push2 (UInt256.ofNat 65535) d13.head (by evm_ov)
  have d14 := d13.next 3 rfl
  have r15 := r14.push1 (UInt256.ofNat 80) d14.head (by evm_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.shl d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.not d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.and d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.push1 (UInt256.ofNat 80) d18.head (by evm_ov)
  have d19 := d18.next 2 rfl
  have r20 := r19.swap2 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.swap1 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.swap2 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.shl d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.push2 (UInt256.ofNat 65535) d23.head (by evm_ov)
  have d24 := d23.next 3 rfl
  have r25 := r24.push1 (UInt256.ofNat 80) d24.head (by evm_ov)
  have d25 := d24.next 2 rfl
  have r26 := r25.shl d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.and d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.or d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.dup4 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  obtain ⟨_, _, r30⟩ := RD.sstore r29 hperm d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := RD.genMload r30 d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.dup3 d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  obtain ⟨_, _, r33⟩ := RD.sload r32 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.push2 (UInt256.ofNat 65535) d33.head (by evm_ov)
  have d34 := d33.next 3 rfl
  have r35 := r34.push1 (UInt256.ofNat 96) d34.head (by evm_ov)
  have d35 := d34.next 2 rfl
  have r36 := r35.shl d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.not d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.and d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.push1 (UInt256.ofNat 96) d38.head (by evm_ov)
  have d39 := d38.next 2 rfl
  have r40 := r39.swap2 d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.swap1 d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.swap2 d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.shl d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.push2 (UInt256.ofNat 65535) d43.head (by evm_ov)
  have d44 := d43.next 3 rfl
  have r45 := r44.push1 (UInt256.ofNat 96) d44.head (by evm_ov)
  have d45 := d44.next 2 rfl
  have r46 := r45.shl d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.and d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := r47.or d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  have r49 := r48.dup3 d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  obtain ⟨_, _, r50⟩ := RD.sstore r49 hperm d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := RD.genMload r50 d50.head (by evm_ov)
  have d51 := d50.next 1 rfl
  have r52 := r51.push1 (UInt256.ofNat 1) d51.head (by evm_ov)
  have d52 := d51.next 2 rfl
  have r53 := r52.push1 (UInt256.ofNat 1) d52.head (by evm_ov)
  have d53 := d52.next 2 rfl
  have r54 := r53.push1 (UInt256.ofNat 160) d53.head (by evm_ov)
  have d54 := d53.next 2 rfl
  have r55 := r54.shl d54.head (by evm_ov)
  have d55 := d54.next 1 rfl
  have r56 := r55.sub d55.head (by evm_ov)
  have d56 := d55.next 1 rfl
  have r57 := r56.and d56.head (by evm_ov)
  have d57 := d56.next 1 rfl
  have r58 := r57.push0 d57.head (by evm_ov)
  have d58 := d57.next 1 rfl
  have r59 := r58.swap1 d58.head (by evm_ov)
  have d59 := d58.next 1 rfl
  have r60 := r59.dup2 d59.head (by evm_ov)
  have d60 := d59.next 1 rfl
  have r61 := RD.genMstore r60 d60.head (by evm_ov)
  have d61 := d60.next 1 rfl
  have r62 := r61.push1 (UInt256.ofNat 5) d61.head (by evm_ov)
  have d62 := d61.next 2 rfl
  have r63 := r62.push1 (UInt256.ofNat 32) d62.head (by evm_ov)
  have d63 := d62.next 2 rfl
  have r64 := RD.genMstore r63 d63.head (by evm_ov)
  exact ⟨_, _, r64⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_21420_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 21420) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 21514) (midnight_block_21420_stack (x5 := x5) (R := R)) (midnight_block_21420_memory (mem := mem) (x4 := x4)) aw' rdata (sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner σ x5 (UInt256.lor (UInt256.land (UInt256.ofNat 1208907372870555465154560) (UInt256.shiftLeft x1 (UInt256.ofNat 64))) x0)) x5 (UInt256.lor (UInt256.land (UInt256.shiftLeft (UInt256.ofNat 65535) (UInt256.ofNat 80)) (UInt256.shiftLeft (memLoad x2 mem) (UInt256.ofNat 80))) (UInt256.land (UInt256.lnot (UInt256.shiftLeft (UInt256.ofNat 65535) (UInt256.ofNat 80))) ((sstoreAccountMap ee.codeOwner σ x5 (UInt256.lor (UInt256.land (UInt256.ofNat 1208907372870555465154560) (UInt256.shiftLeft x1 (UInt256.ofNat 64))) x0)).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD x5 (⟨0⟩ : UInt256)))))) x5 (UInt256.lor (UInt256.land (UInt256.shiftLeft (UInt256.ofNat 65535) (UInt256.ofNat 96)) (UInt256.shiftLeft (memLoad x3 mem) (UInt256.ofNat 96))) (UInt256.land (UInt256.lnot (UInt256.shiftLeft (UInt256.ofNat 65535) (UInt256.ofNat 96))) ((sstoreAccountMap ee.codeOwner (sstoreAccountMap ee.codeOwner σ x5 (UInt256.lor (UInt256.land (UInt256.ofNat 1208907372870555465154560) (UInt256.shiftLeft x1 (UInt256.ofNat 64))) x0)) x5 (UInt256.lor (UInt256.land (UInt256.shiftLeft (UInt256.ofNat 65535) (UInt256.ofNat 80)) (UInt256.shiftLeft (memLoad x2 mem) (UInt256.ofNat 80))) (UInt256.land (UInt256.lnot (UInt256.shiftLeft (UInt256.ofNat 65535) (UInt256.ofNat 80))) ((sstoreAccountMap ee.codeOwner σ x5 (UInt256.lor (UInt256.land (UInt256.ofNat 1208907372870555465154560) (UInt256.shiftLeft x1 (UInt256.ofNat 64))) x0)).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD x5 (⟨0⟩ : UInt256)))))).get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD x5 (⟨0⟩ : UInt256)))))) k' C' := by
  obtain ⟨k0, C0, h0⟩ := midnight_block_21420 hstack hperm h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_21514`. -/
def midnight_block_21514_stack {R : List UInt256} : List UInt256 :=
  ((UInt256.ofNat 21556) :: R)

/-- Automatically generated RD summary for bytecode block at pc 21514. -/
theorem midnight_block_21514 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 21514) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 24347) (midnight_block_21514_stack (R := R)) mem (M aw x0 (UInt256.ofNat 64)) rdata (sstoreAccountMap ee.codeOwner σ x1 (UInt256.lor (UInt256.land (UInt256.shiftLeft (UInt256.ofNat 4294967295) (UInt256.ofNat 112)) (UInt256.shiftLeft (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord x0 (UInt256.ofNat 64) mem) (⟨0⟩ : UInt256))) (UInt256.ofNat 112))) (UInt256.land (UInt256.lnot (UInt256.shiftLeft (UInt256.ofNat 4294967295) (UInt256.ofNat 112))) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD x1 (⟨0⟩ : UInt256)))))) k' C' := by
  let r0 := h
  have d0 := (Benchmarks.Midnight.Bytecode.decodes_code (t := 21305) rfl).drop 128 21514 rfl
  have r1 := r0.push1 (UInt256.ofNat 64) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.swap1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := RD.genKeccak256 r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  obtain ⟨_, _, r4⟩ := RD.sload r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  obtain ⟨_, _, r6⟩ := RD.sload r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push4 (UInt256.ofNat 4294967295) d6.head (by evm_ov)
  have d7 := d6.next 5 rfl
  have r8 := r7.push1 (UInt256.ofNat 112) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.shl d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.not d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.and d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 112) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.swap2 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.swap1 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.swap2 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.shl d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push4 (UInt256.ofNat 4294967295) d16.head (by evm_ov)
  have d17 := d16.next 5 rfl
  have r18 := r17.push1 (UInt256.ofNat 112) d17.head (by evm_ov)
  have d18 := d17.next 2 rfl
  have r19 := r18.shl d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.and d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.or d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.swap1 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  obtain ⟨_, _, r23⟩ := RD.sstore r22 hperm d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.push2 (UInt256.ofNat 21556) d23.head (by evm_ov)
  have d24 := d23.next 3 rfl
  have r25 := r24.push2 (UInt256.ofNat 24347) d24.head (by evm_ov)
  have d25 := d24.next 3 rfl
  have r26 := r25.jump d25.head (Benchmarks.Midnight.Bytecode.jumpdest_code (t := 24347) rfl rfl) (by evm_ov)
  exact ⟨_, _, r26⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_21514_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 21514) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 24347) (midnight_block_21514_stack (R := R)) mem aw' rdata (sstoreAccountMap ee.codeOwner σ x1 (UInt256.lor (UInt256.land (UInt256.shiftLeft (UInt256.ofNat 4294967295) (UInt256.ofNat 112)) (UInt256.shiftLeft (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD (keccakWord x0 (UInt256.ofNat 64) mem) (⟨0⟩ : UInt256))) (UInt256.ofNat 112))) (UInt256.land (UInt256.lnot (UInt256.shiftLeft (UInt256.ofNat 4294967295) (UInt256.ofNat 112))) (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD x1 (⟨0⟩ : UInt256)))))) k' C' := by
  obtain ⟨k0, C0, h0⟩ := midnight_block_21514 hstack hperm h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_21556`. -/
def midnight_block_21556_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  (x1 :: ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 64)) :: (UInt256.ofNat 21583) :: (memLoad (UInt256.ofNat 64) mem) :: (memLoad (UInt256.ofNat 64) mem) :: ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 32)) :: x0 :: x1 :: R)

/-- Final memory for bytecode block summary `midnight_block_21556`. -/
def midnight_block_21556_memory {mem : ByteArray} : ByteArray :=
  ((UInt256.ofNat 32).toByteArray.write 0 mem ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 32)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 21556. -/
theorem midnight_block_21556 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 21556) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 19181) (midnight_block_21556_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (midnight_block_21556_memory (mem := mem)) (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) rdata σ (k + 19) (C + ((60) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.Midnight.Bytecode.decodes_code (t := 21556) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 32) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.dup2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.add d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.swap1 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push1 (UInt256.ofNat 32) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.dup3 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := RD.genMstore r9 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.dup1 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 64) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.dup2 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.add d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 21583) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.swap1 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.dup7 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.push2 (UInt256.ofNat 19181) d17.head (by evm_ov)
  have d18 := d17.next 3 rfl
  have r19 := r18.jump d18.head (Benchmarks.Midnight.Bytecode.jumpdest_code (t := 19181) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r19 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_21556_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 21556) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 19181) (midnight_block_21556_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (midnight_block_21556_memory (mem := mem)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_21556 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_21583`. -/
def midnight_block_21583_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  (x2 :: (UInt256.sub x0 x1) :: (UInt256.ofNat 21601) :: x2 :: R)

/-- Final memory for bytecode block summary `midnight_block_21583`. -/
def midnight_block_21583_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} : ByteArray :=
  (((UInt256.sub x0 x1) + (UInt256.lnot (UInt256.ofNat 31))).toByteArray.write 0 mem x2.toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 21583. -/
theorem midnight_block_21583 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 21583) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 18444) (midnight_block_21583_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (midnight_block_21583_memory (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2)) (M aw x2 (⟨32⟩ : UInt256)) rdata σ (k + 13) (C + ((42) + (memExpansionCost aw x2 (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.Midnight.Bytecode.decodes_code (t := 21583) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.sub d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 31) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.not d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.add d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup3 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := RD.genMstore r7 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (UInt256.ofNat 21601) d8.head (by evm_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.swap1 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.dup3 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push2 (UInt256.ofNat 18444) d11.head (by evm_ov)
  have d12 := d11.next 3 rfl
  have r13 := r12.jump d12.head (Benchmarks.Midnight.Bytecode.jumpdest_code (t := 18444) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r13 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_21583_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 21583) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 18444) (midnight_block_21583_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) (midnight_block_21583_memory (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_21583 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_21601`. -/
def midnight_block_21601_stack {mem : ByteArray} {x0 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  ((memLoad (UInt256.ofNat 64) mem) :: (UInt256.sub ((UInt256.ofNat 32) + (((memLoad (UInt256.ofNat 64) mem) + (memLoad x2 mem)) + (memLoad x0 ((⟨0⟩ : UInt256).toByteArray.write 0 (mem.write (x2 + (UInt256.ofNat 32)).toNat mem ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 32)).toNat (memLoad x2 mem).toNat) (((memLoad (UInt256.ofNat 64) mem) + (memLoad x2 mem)) + (UInt256.ofNat 32)).toNat 32)))) (memLoad (UInt256.ofNat 64) mem)) :: (UInt256.ofNat 21662) :: (memLoad (UInt256.ofNat 64) mem) :: ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 32)) :: R)

/-- Final memory for bytecode block summary `midnight_block_21601`. -/
def midnight_block_21601_memory {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} : ByteArray :=
  (((UInt256.sub ((UInt256.ofNat 32) + (((memLoad (UInt256.ofNat 64) mem) + (memLoad x2 mem)) + (memLoad x0 ((⟨0⟩ : UInt256).toByteArray.write 0 (mem.write (x2 + (UInt256.ofNat 32)).toNat mem ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 32)).toNat (memLoad x2 mem).toNat) (((memLoad (UInt256.ofNat 64) mem) + (memLoad x2 mem)) + (UInt256.ofNat 32)).toNat 32)))) (memLoad (UInt256.ofNat 64) mem)) + (UInt256.lnot (UInt256.ofNat 31))).toByteArray.write 0 ((⟨0⟩ : UInt256).toByteArray.write 0 (((⟨0⟩ : UInt256).toByteArray.write 0 (mem.write (x2 + (UInt256.ofNat 32)).toNat mem ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 32)).toNat (memLoad x2 mem).toNat) (((memLoad (UInt256.ofNat 64) mem) + (memLoad x2 mem)) + (UInt256.ofNat 32)).toNat 32).write x1.toNat ((⟨0⟩ : UInt256).toByteArray.write 0 (mem.write (x2 + (UInt256.ofNat 32)).toNat mem ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 32)).toNat (memLoad x2 mem).toNat) (((memLoad (UInt256.ofNat 64) mem) + (memLoad x2 mem)) + (UInt256.ofNat 32)).toNat 32) (((memLoad (UInt256.ofNat 64) mem) + (memLoad x2 mem)) + (UInt256.ofNat 32)).toNat (memLoad x0 ((⟨0⟩ : UInt256).toByteArray.write 0 (mem.write (x2 + (UInt256.ofNat 32)).toNat mem ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 32)).toNat (memLoad x2 mem).toNat) (((memLoad (UInt256.ofNat 64) mem) + (memLoad x2 mem)) + (UInt256.ofNat 32)).toNat 32)).toNat) ((UInt256.ofNat 32) + (((memLoad (UInt256.ofNat 64) mem) + (memLoad x2 mem)) + (memLoad x0 ((⟨0⟩ : UInt256).toByteArray.write 0 (mem.write (x2 + (UInt256.ofNat 32)).toNat mem ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 32)).toNat (memLoad x2 mem).toNat) (((memLoad (UInt256.ofNat 64) mem) + (memLoad x2 mem)) + (UInt256.ofNat 32)).toNat 32)))).toNat 32) (memLoad (UInt256.ofNat 64) mem).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 21601. -/
theorem midnight_block_21601 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 21601) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 18444) (midnight_block_21601_stack (mem := mem) (x0 := x0) (x2 := x2) (R := R)) (midnight_block_21601_memory (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2)) (M (M (Mmcopy (M (M (Mmcopy (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 32)) (x2 + (UInt256.ofNat 32)) (memLoad x2 mem)) (((memLoad (UInt256.ofNat 64) mem) + (memLoad x2 mem)) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) x0 (⟨32⟩ : UInt256)) (((memLoad (UInt256.ofNat 64) mem) + (memLoad x2 mem)) + (UInt256.ofNat 32)) x1 (memLoad x0 ((⟨0⟩ : UInt256).toByteArray.write 0 (mem.write (x2 + (UInt256.ofNat 32)).toNat mem ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 32)).toNat (memLoad x2 mem).toNat) (((memLoad (UInt256.ofNat 64) mem) + (memLoad x2 mem)) + (UInt256.ofNat 32)).toNat 32))) ((UInt256.ofNat 32) + (((memLoad (UInt256.ofNat 64) mem) + (memLoad x2 mem)) + (memLoad x0 ((⟨0⟩ : UInt256).toByteArray.write 0 (mem.write (x2 + (UInt256.ofNat 32)).toNat mem ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 32)).toNat (memLoad x2 mem).toNat) (((memLoad (UInt256.ofNat 64) mem) + (memLoad x2 mem)) + (UInt256.ofNat 32)).toNat 32)))) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) rdata σ (k + 51) (C + ((148) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) + (mcopyExpansionCost (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 32)) (x2 + (UInt256.ofNat 32)) (memLoad x2 mem)) + (3 + 3 * (((memLoad x2 mem).toNat + 31) / 32)) + (memExpansionCost (Mmcopy (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 32)) (x2 + (UInt256.ofNat 32)) (memLoad x2 mem)) (((memLoad (UInt256.ofNat 64) mem) + (memLoad x2 mem)) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (Mmcopy (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 32)) (x2 + (UInt256.ofNat 32)) (memLoad x2 mem)) (((memLoad (UInt256.ofNat 64) mem) + (memLoad x2 mem)) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) x0 (⟨32⟩ : UInt256)) + (mcopyExpansionCost (M (M (Mmcopy (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 32)) (x2 + (UInt256.ofNat 32)) (memLoad x2 mem)) (((memLoad (UInt256.ofNat 64) mem) + (memLoad x2 mem)) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) x0 (⟨32⟩ : UInt256)) (((memLoad (UInt256.ofNat 64) mem) + (memLoad x2 mem)) + (UInt256.ofNat 32)) x1 (memLoad x0 ((⟨0⟩ : UInt256).toByteArray.write 0 (mem.write (x2 + (UInt256.ofNat 32)).toNat mem ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 32)).toNat (memLoad x2 mem).toNat) (((memLoad (UInt256.ofNat 64) mem) + (memLoad x2 mem)) + (UInt256.ofNat 32)).toNat 32))) + (3 + 3 * (((memLoad x0 ((⟨0⟩ : UInt256).toByteArray.write 0 (mem.write (x2 + (UInt256.ofNat 32)).toNat mem ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 32)).toNat (memLoad x2 mem).toNat) (((memLoad (UInt256.ofNat 64) mem) + (memLoad x2 mem)) + (UInt256.ofNat 32)).toNat 32)).toNat + 31) / 32)) + (memExpansionCost (Mmcopy (M (M (Mmcopy (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 32)) (x2 + (UInt256.ofNat 32)) (memLoad x2 mem)) (((memLoad (UInt256.ofNat 64) mem) + (memLoad x2 mem)) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) x0 (⟨32⟩ : UInt256)) (((memLoad (UInt256.ofNat 64) mem) + (memLoad x2 mem)) + (UInt256.ofNat 32)) x1 (memLoad x0 ((⟨0⟩ : UInt256).toByteArray.write 0 (mem.write (x2 + (UInt256.ofNat 32)).toNat mem ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 32)).toNat (memLoad x2 mem).toNat) (((memLoad (UInt256.ofNat 64) mem) + (memLoad x2 mem)) + (UInt256.ofNat 32)).toNat 32))) ((UInt256.ofNat 32) + (((memLoad (UInt256.ofNat 64) mem) + (memLoad x2 mem)) + (memLoad x0 ((⟨0⟩ : UInt256).toByteArray.write 0 (mem.write (x2 + (UInt256.ofNat 32)).toNat mem ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 32)).toNat (memLoad x2 mem).toNat) (((memLoad (UInt256.ofNat 64) mem) + (memLoad x2 mem)) + (UInt256.ofNat 32)).toNat 32)))) (⟨32⟩ : UInt256)) + (memExpansionCost (M (Mmcopy (M (M (Mmcopy (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) x2 (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 32)) (x2 + (UInt256.ofNat 32)) (memLoad x2 mem)) (((memLoad (UInt256.ofNat 64) mem) + (memLoad x2 mem)) + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) x0 (⟨32⟩ : UInt256)) (((memLoad (UInt256.ofNat 64) mem) + (memLoad x2 mem)) + (UInt256.ofNat 32)) x1 (memLoad x0 ((⟨0⟩ : UInt256).toByteArray.write 0 (mem.write (x2 + (UInt256.ofNat 32)).toNat mem ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 32)).toNat (memLoad x2 mem).toNat) (((memLoad (UInt256.ofNat 64) mem) + (memLoad x2 mem)) + (UInt256.ofNat 32)).toNat 32))) ((UInt256.ofNat 32) + (((memLoad (UInt256.ofNat 64) mem) + (memLoad x2 mem)) + (memLoad x0 ((⟨0⟩ : UInt256).toByteArray.write 0 (mem.write (x2 + (UInt256.ofNat 32)).toNat mem ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 32)).toNat (memLoad x2 mem).toNat) (((memLoad (UInt256.ofNat 64) mem) + (memLoad x2 mem)) + (UInt256.ofNat 32)).toNat 32)))) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.Midnight.Bytecode.decodes_code (t := 21601) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 64) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := RD.genMload r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup3 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap2 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 32) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.dup4 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.add d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap5 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.dup1 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := RD.genMload r11 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 32) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.dup2 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.swap3 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.add d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.dup8 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := RD.genMcopy r17 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.dup4 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.add d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.swap1 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.push1 (UInt256.ofNat 32) d21.head (by evm_ov)
  have d22 := d21.next 2 rfl
  have r23 := r22.dup3 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.add d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.swap1 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.push0 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.dup3 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := RD.genMstore r27 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := RD.genMload r28 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.swap3 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.dup4 d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.swap2 d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := RD.genMcopy r32 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.add d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.push1 (UInt256.ofNat 32) d34.head (by evm_ov)
  have d35 := d34.next 2 rfl
  have r36 := r35.add d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.push0 d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.dup2 d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := RD.genMstore r38 d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := r39.sub d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.push1 (UInt256.ofNat 31) d40.head (by evm_ov)
  have d41 := d40.next 2 rfl
  have r42 := r41.not d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.dup2 d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.add d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.dup3 d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := RD.genMstore r45 d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.push2 (UInt256.ofNat 21662) d46.head (by evm_ov)
  have d47 := d46.next 3 rfl
  have r48 := r47.swap1 d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  have r49 := r48.dup3 d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := r49.push2 (UInt256.ofNat 18444) d49.head (by evm_ov)
  have d50 := d49.next 3 rfl
  have r51 := r50.jump d50.head (Benchmarks.Midnight.Bytecode.jumpdest_code (t := 18444) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r51 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_21601_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 21601) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 18444) (midnight_block_21601_stack (mem := mem) (x0 := x0) (x2 := x2) (R := R)) (midnight_block_21601_memory (mem := mem) (x0 := x0) (x1 := x1) (x2 := x2)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_21601 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_21662`. -/
def midnight_block_21662_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((⟨0⟩ : UInt256) :: x1 :: (memLoad x0 mem) :: (⟨0⟩ : UInt256) :: R)

/-- Automatically generated RD summary for bytecode block at pc 21662. -/
theorem midnight_block_21662 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 21662) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 21667) (midnight_block_21662_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) mem (M aw x0 (⟨32⟩ : UInt256)) rdata σ (k + 5) (C + ((12) + (memExpansionCost aw x0 (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.Midnight.Bytecode.decodes_code (t := 21662) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := RD.genMload r1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup3 d4.head (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_21662_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 21662) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 21667) (midnight_block_21662_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_21662 hstack h)
  exact ⟨_, k', C', h'⟩

/- Unsupported instruction boundary at pc 21667: unsupported_f5 (0xf5). No RD transition is asserted. Summaries resume at pc 21668 from a fresh symbolic RD state. -/

/-- Final stack for bytecode block summary `midnight_block_21668_taken`. -/
def midnight_block_21668_taken_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 21668. -/
theorem midnight_block_21668_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) x0)) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 21668) (x0 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 21745) (midnight_block_21668_taken_stack (R := R)) mem aw rdata σ (k + 9) (C + ((34))) := by
  let r0 := h
  have d0 := (Benchmarks.Midnight.Bytecode.decodes_code (t := 21662) rfl).drop 6 21668 rfl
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
  have r7 := r6.iszero d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (UInt256.ofNat 21745) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiT d8.head hcond (Benchmarks.Midnight.Bytecode.jumpdest_code (t := 21745) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_21668_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) x0)) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 21668) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 21745) (midnight_block_21668_taken_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_21668_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_21668_fallthrough`. -/
def midnight_block_21668_fallthrough_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 21668. -/
theorem midnight_block_21668_fallthrough {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) x0)) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 21668) (x0 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 21682) (midnight_block_21668_fallthrough_stack (R := R)) mem aw rdata σ (k + 9) (C + ((34))) := by
  let r0 := h
  have d0 := (Benchmarks.Midnight.Bytecode.decodes_code (t := 21662) rfl).drop 6 21668 rfl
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
  have r7 := r6.iszero d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (UInt256.ofNat 21745) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiNT d8.head hcond (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_21668_fallthrough_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.land (UInt256.sub (UInt256.shiftLeft (UInt256.ofNat 1) (UInt256.ofNat 160)) (UInt256.ofNat 1)) x0)) = (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 21668) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 21682) (midnight_block_21668_fallthrough_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_21668_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_21682`. -/
def midnight_block_21682_stack {mem : ByteArray} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 32)) :: (UInt256.ofNat 21739) :: (memLoad (UInt256.ofNat 64) mem) :: (memLoad (UInt256.ofNat 64) mem) :: (UInt256.ofNat 99487468213410583139926924791468019831590502284864472083849477060402558571634) :: x1 :: x1 :: R)

/-- Final memory for bytecode block summary `midnight_block_21682`. -/
def midnight_block_21682_memory {mem : ByteArray} : ByteArray :=
  ((UInt256.ofNat 32).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 21682. -/
theorem midnight_block_21682 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 21682) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 19181) (midnight_block_21682_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (midnight_block_21682_memory (mem := mem)) (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) rdata σ (k + 18) (C + ((59) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Benchmarks.Midnight.Bytecode.decodes_code (t := 21662) rfl).drop 15 21682 rfl
  have r1 := r0.pushConst (UInt256.ofNat 99487468213410583139926924791468019831590502284864472083849477060402558571634) (width := 32) (op := .PUSH32) (by decide) d0.head (by evm_ov)
  have d1 := d0.next (Nat.succ 32) rfl
  have r2 := r1.push2 (UInt256.ofNat 21739) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup4 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 64) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMload r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.swap2 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup3 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.swap2 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push1 (UInt256.ofNat 32) d9.head (by evm_ov)
  have d10 := d9.next 2 rfl
  have r11 := r10.dup4 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := RD.genMstore r11 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 32) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.dup4 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.add d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.swap1 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push2 (UInt256.ofNat 19181) d16.head (by evm_ov)
  have d17 := d16.next 3 rfl
  have r18 := r17.jump d17.head (Benchmarks.Midnight.Bytecode.jumpdest_code (t := 19181) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r18 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_21682_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 21682) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 19181) (midnight_block_21682_stack (mem := mem) (x0 := x0) (x1 := x1) (R := R)) (midnight_block_21682_memory (mem := mem)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_21682 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `midnight_block_21739`. -/
def midnight_block_21739_stack {x5 : UInt256} {R : List UInt256} : List UInt256 :=
  (x5 :: R)

/-- Automatically generated RD summary for bytecode block at pc 21739. -/
theorem midnight_block_21739 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hperm : ee.perm = true)
    (hvalid : (D_J Benchmarks.Midnight.midnightBytecode 0).contains x6 = true)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 21739) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 x6 (midnight_block_21739_stack (x5 := x5) (R := R)) mem (M aw x2 (UInt256.sub x0 x1)) rdata σ (k + 6) (C + ((18) + (memExpansionCost aw x2 (UInt256.sub x0 x1)) + (375 + 8 * (UInt256.sub x0 x1).toNat + 2 * 375))) := by
  let r0 := h
  have d0 := Benchmarks.Midnight.Bytecode.decodes_code (t := 21739) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.sub d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := RD.genLog2 r3 d3.head hperm (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.jump d5.head hvalid (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_21739_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (hperm : ee.perm = true)
    (hvalid : (D_J Benchmarks.Midnight.midnightBytecode 0).contains x6 = true)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 21739) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 x6 (midnight_block_21739_stack (x5 := x5) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (midnight_block_21739 hstack hperm hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 21745. -/
theorem midnight_block_21745 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 21745) R mem aw rdata σ k C)
    : RDrev fork Benchmarks.Midnight.midnightBytecode g s0 := by
  let r0 := h
  have d0 := Benchmarks.Midnight.Bytecode.decodes_code (t := 21745) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 1102236863) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.push1 (UInt256.ofNat 225) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.shl d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push0 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 4) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push0 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  exact RD.genRev r8 d8.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 21760. -/
theorem midnight_block_21760 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 21760) R mem aw rdata σ k C)
    : RDrev fork Benchmarks.Midnight.midnightBytecode g s0 := by
  let r0 := h
  have d0 := Benchmarks.Midnight.Bytecode.decodes_code (t := 21760) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 1947410177) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.push1 (UInt256.ofNat 225) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.shl d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push0 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 4) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push0 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  exact RD.genRev r8 d8.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 21775. -/
theorem midnight_block_21775 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 21775) R mem aw rdata σ k C)
    : RDrev fork Benchmarks.Midnight.midnightBytecode g s0 := by
  let r0 := h
  have d0 := Benchmarks.Midnight.Bytecode.decodes_code (t := 21775) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 1275069255) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.push1 (UInt256.ofNat 224) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.shl d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push0 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 4) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push0 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  exact RD.genRev r8 d8.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 21790. -/
theorem midnight_block_21790 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 21790) R mem aw rdata σ k C)
    : RDrev fork Benchmarks.Midnight.midnightBytecode g s0 := by
  let r0 := h
  have d0 := Benchmarks.Midnight.Bytecode.decodes_code (t := 21790) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 601664115) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.push1 (UInt256.ofNat 224) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.shl d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push0 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 4) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push0 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  exact RD.genRev r8 d8.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 21805. -/
theorem midnight_block_21805 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 21805) R mem aw rdata σ k C)
    : RDrev fork Benchmarks.Midnight.midnightBytecode g s0 := by
  let r0 := h
  have d0 := Benchmarks.Midnight.Bytecode.decodes_code (t := 21805) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 115498757) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.push1 (UInt256.ofNat 228) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.shl d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push0 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 4) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push0 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  exact RD.genRev r8 d8.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 21820. -/
theorem midnight_block_21820 {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 21820) R mem aw rdata σ k C)
    : RDrev fork Benchmarks.Midnight.midnightBytecode g s0 := by
  let r0 := h
  have d0 := Benchmarks.Midnight.Bytecode.decodes_code (t := 21820) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 1025762513) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  have r3 := r2.push1 (UInt256.ofNat 225) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.shl d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push0 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 4) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push0 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  exact RD.genRev r8 d8.head (by evm_ov)

/-- Final stack for bytecode block summary `midnight_block_21835_taken`. -/
def midnight_block_21835_taken_stack {ee : ExecutionEnv} {mem : ByteArray} {σ : AccountMap} {x0 : UInt256} {R : List UInt256} : List UInt256 :=
  ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 (x0.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32)) + (UInt256.ofNat 2)) (⟨0⟩ : UInt256))) :: R)

/-- Final memory for bytecode block summary `midnight_block_21835_taken`. -/
def midnight_block_21835_taken_memory {mem : ByteArray} {x0 : UInt256} : ByteArray :=
  ((UInt256.ofNat 1).toByteArray.write 0 (x0.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 21835. -/
theorem midnight_block_21835_taken {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.land (UInt256.shiftRight (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 (x0.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32)) + (UInt256.ofNat 2)) (⟨0⟩ : UInt256))) (UInt256.ofNat 144)) (UInt256.ofNat 255))) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 21835) (x0 :: R) mem aw rdata σ k C)
    : ∃ (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 16904) (midnight_block_21835_taken_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (R := R)) (midnight_block_21835_taken_memory (mem := mem) (x0 := x0)) (M (M (M aw (⟨0⟩ : UInt256) (⟨32⟩ : UInt256)) (UInt256.ofNat 32) (⟨32⟩ : UInt256)) (⟨0⟩ : UInt256) (UInt256.ofNat 64)) rdata σ k' C' := by
  let r0 := h
  have d0 := Benchmarks.Midnight.Bytecode.decodes_code (t := 21835) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := RD.genMstore r2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 1) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.push1 (UInt256.ofNat 32) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := RD.genMstore r5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 2) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.push1 (UInt256.ofNat 64) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := r8.push0 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := RD.genKeccak256 r9 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.add d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  obtain ⟨_, _, r12⟩ := RD.sload r11 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 255) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.dup2 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push1 (UInt256.ofNat 144) d14.head (by evm_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.shr d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.and d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.iszero d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.push2 (UInt256.ofNat 16904) d18.head (by evm_ov)
  have d19 := d18.next 3 rfl
  have r20 := r19.jumpiT d19.head hcond (Benchmarks.Midnight.Bytecode.jumpdest_code (t := 16904) rfl rfl) (by evm_ov)
  exact ⟨_, _, r20⟩

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem midnight_block_21835_taken_packed {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.land (UInt256.shiftRight (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.storage.getD ((keccakWord (⟨0⟩ : UInt256) (UInt256.ofNat 64) ((UInt256.ofNat 1).toByteArray.write 0 (x0.toByteArray.write 0 mem (⟨0⟩ : UInt256).toNat 32) (UInt256.ofNat 32).toNat 32)) + (UInt256.ofNat 2)) (⟨0⟩ : UInt256))) (UInt256.ofNat 144)) (UInt256.ofNat 255))) ≠ (UInt256.ofNat 0))
    (h : RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 21835) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork Benchmarks.Midnight.midnightBytecode ee g s0 (UInt256.ofNat 16904) (midnight_block_21835_taken_stack (ee := ee) (mem := mem) (σ := σ) (x0 := x0) (R := R)) (midnight_block_21835_taken_memory (mem := mem) (x0 := x0)) aw' rdata σ k' C' := by
  obtain ⟨k0, C0, h0⟩ := midnight_block_21835_taken hstack hcond h
  obtain ⟨k', C', h'⟩ := RD.pack h0
  exact ⟨_, k', C', h'⟩

end midnightBlocks
