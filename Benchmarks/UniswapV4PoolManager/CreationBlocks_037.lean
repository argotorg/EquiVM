import Reasoning.Reach
import Reasoning.Initcode
import Benchmarks.UniswapV4PoolManager.CreationBytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace poolManagerCreationBlocks

set_option maxRecDepth 10000

private abbrev j := Reasoning.Theory.D_J_contains_append_left Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode

/-- Final stack for bytecode block summary `poolManagerCreation_block_12767`. -/
def poolManagerCreation_block_12767_stack {ee : ExecutionEnv} {σ : AccountMap} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.tstorage.getD x0 (⟨0⟩ : UInt256))) :: x1 :: (UInt256.ofNat 12594) :: x0 :: (σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.tstorage.getD x0 (⟨0⟩ : UInt256))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 12767. -/
theorem poolManagerCreation_block_12767 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains (UInt256.ofNat 15145) = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 12767) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 15145) (poolManagerCreation_block_12767_stack (ee := ee) (σ := σ) (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 8) (C + ((24) + (Ctload))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.CreationBytecode.decodes_code tail (t := 12767) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 12594) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.tload d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap3 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup4 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push2 (UInt256.ofNat 15145) d6.head (by evm_ov)
  have d7 := d6.next 3 rfl
  have r8 := r7.jump d7.head (j tail (UInt256.ofNat 15145) hvalid) (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManagerCreation_block_12767_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains (UInt256.ofNat 15145) = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 12767) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 15145) (poolManagerCreation_block_12767_stack (ee := ee) (σ := σ) (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManagerCreation_block_12767 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManagerCreation_block_12779_taken`. -/
def poolManagerCreation_block_12779_taken_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 12779. -/
theorem poolManagerCreation_block_12779_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hperm : ee.perm = true)
    (hcond : x0 ≠ (UInt256.ofNat 0))
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains (UInt256.ofNat 12707) = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 12779) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 12707) (poolManagerCreation_block_12779_taken_stack (R := R)) mem aw rdata (tstoreAccountMap ee.codeOwner σ x1 x0) (k + 6) (C + ((20) + (Ctstore))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.CreationBytecode.decodes_code tail (t := 12779) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.tstore hperm d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 12707) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiT d5.head hcond (j tail (UInt256.ofNat 12707) hvalid) (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManagerCreation_block_12779_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hperm : ee.perm = true)
    (hcond : x0 ≠ (UInt256.ofNat 0))
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains (UInt256.ofNat 12707) = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 12779) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 12707) (poolManagerCreation_block_12779_taken_stack (R := R)) mem aw' rdata (tstoreAccountMap ee.codeOwner σ x1 x0) k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManagerCreation_block_12779_taken hstack hperm hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManagerCreation_block_12779_fallthrough`. -/
def poolManagerCreation_block_12779_fallthrough_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 12779. -/
theorem poolManagerCreation_block_12779_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hperm : ee.perm = true)
    (hcond : x0 = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 12779) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 12787) (poolManagerCreation_block_12779_fallthrough_stack (R := R)) mem aw rdata (tstoreAccountMap ee.codeOwner σ x1 x0) (k + 6) (C + ((20) + (Ctstore))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.CreationBytecode.decodes_code tail (t := 12779) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.tstore hperm d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push2 (UInt256.ofNat 12707) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.jumpiNT d5.head hcond (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManagerCreation_block_12779_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hperm : ee.perm = true)
    (hcond : x0 = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 12779) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 12787) (poolManagerCreation_block_12779_fallthrough_stack (R := R)) mem aw' rdata (tstoreAccountMap ee.codeOwner σ x1 x0) k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManagerCreation_block_12779_fallthrough hstack hperm hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManagerCreation_block_12787`. -/
def poolManagerCreation_block_12787_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 12787. -/
theorem poolManagerCreation_block_12787 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 12787) (x0 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 12890) (poolManagerCreation_block_12787_stack (R := R)) mem aw rdata (tstoreAccountMap ee.codeOwner σ (UInt256.ofNat 56671960505278111519104690822132496699113179860588238901689140059013086026251) ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.tstorage.getD (UInt256.ofNat 56671960505278111519104690822132496699113179860588238901689140059013086026251) (⟨0⟩ : UInt256))) + (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935))) (k + 7) (C + ((14) + (Ctload) + (Ctstore))) := by
  let r0 := h
  have d0 := (Benchmarks.UniswapV4PoolManager.CreationBytecode.decodes_code tail (t := 12779) rfl).drop 6 12787 rfl
  have r1 := r0.pop d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pushConst (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935) (width := 32) (op := .PUSH32) (by decide) d1.head (by evm_ov)
  have d2 := d1.next (Nat.succ 32) rfl
  have r3 := r2.pushConst (UInt256.ofNat 56671960505278111519104690822132496699113179860588238901689140059013086026251) (width := 32) (op := .PUSH32) (by decide) d2.head (by evm_ov)
  have d3 := d2.next (Nat.succ 32) rfl
  have r4 := r3.tload d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.add d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.pushConst (UInt256.ofNat 56671960505278111519104690822132496699113179860588238901689140059013086026251) (width := 32) (op := .PUSH32) (by decide) d5.head (by evm_ov)
  have d6 := d5.next (Nat.succ 32) rfl
  have r7 := r6.tstore hperm d6.head (by evm_ov)
  exact RD.normalizeCounters r7 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManagerCreation_block_12787_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hperm : ee.perm = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 12787) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 12890) (poolManagerCreation_block_12787_stack (R := R)) mem aw' rdata (tstoreAccountMap ee.codeOwner σ (UInt256.ofNat 56671960505278111519104690822132496699113179860588238901689140059013086026251) ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.tstorage.getD (UInt256.ofNat 56671960505278111519104690822132496699113179860588238901689140059013086026251) (⟨0⟩ : UInt256))) + (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639935))) k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManagerCreation_block_12787 hstack hperm h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManagerCreation_block_12890`. -/
def poolManagerCreation_block_12890_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 12890. -/
theorem poolManagerCreation_block_12890 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains x0 = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 12890) (x0 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 x0 (poolManagerCreation_block_12890_stack (R := R)) mem aw rdata σ (k + 2) (C + ((9))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.CreationBytecode.decodes_code tail (t := 12890) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.jump d1.head (j tail x0 hvalid) (by evm_ov)
  exact RD.normalizeCounters r2 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManagerCreation_block_12890_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains x0 = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 12890) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 x0 (poolManagerCreation_block_12890_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManagerCreation_block_12890 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManagerCreation_block_12892_taken`. -/
def poolManagerCreation_block_12892_taken_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 12892. -/
theorem poolManagerCreation_block_12892_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.isZero x0) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains (UInt256.ofNat 12714) = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 12892) (x0 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 12714) (poolManagerCreation_block_12892_taken_stack (R := R)) mem aw rdata σ (k + 4) (C + ((17))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.CreationBytecode.decodes_code tail (t := 12892) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.iszero d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 12714) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.jumpiT d3.head hcond (j tail (UInt256.ofNat 12714) hvalid) (by evm_ov)
  exact RD.normalizeCounters r4 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManagerCreation_block_12892_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.isZero x0) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains (UInt256.ofNat 12714) = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 12892) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 12714) (poolManagerCreation_block_12892_taken_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManagerCreation_block_12892_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManagerCreation_block_12892_fallthrough`. -/
def poolManagerCreation_block_12892_fallthrough_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 12892. -/
theorem poolManagerCreation_block_12892_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.isZero x0) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 12892) (x0 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 12898) (poolManagerCreation_block_12892_fallthrough_stack (R := R)) mem aw rdata σ (k + 4) (C + ((17))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.CreationBytecode.decodes_code tail (t := 12892) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.iszero d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 12714) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.jumpiNT d3.head hcond (by evm_ov)
  exact RD.normalizeCounters r4 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManagerCreation_block_12892_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.isZero x0) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 12892) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 12898) (poolManagerCreation_block_12892_fallthrough_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManagerCreation_block_12892_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManagerCreation_block_12898`. -/
def poolManagerCreation_block_12898_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 12898. -/
theorem poolManagerCreation_block_12898 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains x0 = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 12898) (x0 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 x0 (poolManagerCreation_block_12898_stack (R := R)) mem aw rdata σ (k + 1) (C + ((8))) := by
  let r0 := h
  have d0 := (Benchmarks.UniswapV4PoolManager.CreationBytecode.decodes_code tail (t := 12892) rfl).drop 4 12898 rfl
  have r1 := r0.jump d0.head (j tail x0 hvalid) (by evm_ov)
  exact RD.normalizeCounters r1 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManagerCreation_block_12898_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains x0 = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 12898) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 x0 (poolManagerCreation_block_12898_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManagerCreation_block_12898 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManagerCreation_block_12899`. -/
def poolManagerCreation_block_12899_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 12899. -/
theorem poolManagerCreation_block_12899 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hperm : ee.perm = true)
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains x0 = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 12899) (x0 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 x0 (poolManagerCreation_block_12899_stack (R := R)) mem aw rdata (tstoreAccountMap ee.codeOwner σ (UInt256.ofNat 56671960505278111519104690822132496699113179860588238901689140059013086026251) ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.tstorage.getD (UInt256.ofNat 56671960505278111519104690822132496699113179860588238901689140059013086026251) (⟨0⟩ : UInt256))) + (UInt256.ofNat 1))) (k + 8) (C + ((21) + (Ctload) + (Ctstore))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.CreationBytecode.decodes_code tail (t := 12899) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 1) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.pushConst (UInt256.ofNat 56671960505278111519104690822132496699113179860588238901689140059013086026251) (width := 32) (op := .PUSH32) (by decide) d2.head (by evm_ov)
  have d3 := d2.next (Nat.succ 32) rfl
  have r4 := r3.tload d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.add d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.pushConst (UInt256.ofNat 56671960505278111519104690822132496699113179860588238901689140059013086026251) (width := 32) (op := .PUSH32) (by decide) d5.head (by evm_ov)
  have d6 := d5.next (Nat.succ 32) rfl
  have r7 := r6.tstore hperm d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.jump d7.head (j tail x0 hvalid) (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManagerCreation_block_12899_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (hperm : ee.perm = true)
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains x0 = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 12899) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 x0 (poolManagerCreation_block_12899_stack (R := R)) mem aw' rdata (tstoreAccountMap ee.codeOwner σ (UInt256.ofNat 56671960505278111519104690822132496699113179860588238901689140059013086026251) ((σ.get? ee.codeOwner |>.option (⟨0⟩ : UInt256) (fun ac => ac.tstorage.getD (UInt256.ofNat 56671960505278111519104690822132496699113179860588238901689140059013086026251) (⟨0⟩ : UInt256))) + (UInt256.ofNat 1))) k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManagerCreation_block_12899 hstack hperm hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManagerCreation_block_12972`. -/
def poolManagerCreation_block_12972_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 12972. -/
theorem poolManagerCreation_block_12972 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains x3 = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 12972) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 x3 (poolManagerCreation_block_12972_stack (R := R)) mem aw rdata σ (k + 5) (C + ((15))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.CreationBytecode.decodes_code tail (t := 12972) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.pop d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.jump d4.head (j tail x3 hvalid) (by evm_ov)
  exact RD.normalizeCounters r5 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManagerCreation_block_12972_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 4 ≤ 1024)
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains x3 = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 12972) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 x3 (poolManagerCreation_block_12972_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManagerCreation_block_12972 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManagerCreation_block_12977_taken`. -/
def poolManagerCreation_block_12977_taken_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: (UInt256.land x0 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) :: x2 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 12977. -/
theorem poolManagerCreation_block_12977_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.land x0 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains (UInt256.ofNat 13034) = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 12977) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 13034) (poolManagerCreation_block_12977_taken_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw rdata σ (k + 11) (C + ((38))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.CreationBytecode.decodes_code tail (t := 12977) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d4.head (by evm_ov)
  have d5 := d4.next 21 rfl
  have r6 := r5.dup2 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.and d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap1 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup2 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (UInt256.ofNat 13034) d9.head (by evm_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jumpiT d10.head hcond (j tail (UInt256.ofNat 13034) hvalid) (by evm_ov)
  exact RD.normalizeCounters r11 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManagerCreation_block_12977_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.land x0 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains (UInt256.ofNat 13034) = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 12977) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 13034) (poolManagerCreation_block_12977_taken_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManagerCreation_block_12977_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManagerCreation_block_12977_fallthrough`. -/
def poolManagerCreation_block_12977_fallthrough_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  (x0 :: (UInt256.land x0 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) :: x2 :: x1 :: R)

/-- Automatically generated RD summary for bytecode block at pc 12977. -/
theorem poolManagerCreation_block_12977_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.land x0 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 12977) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 13010) (poolManagerCreation_block_12977_fallthrough_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw rdata σ (k + 11) (C + ((38))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.CreationBytecode.decodes_code tail (t := 12977) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d4.head (by evm_ov)
  have d5 := d4.next 21 rfl
  have r6 := r5.dup2 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.and d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap1 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.dup2 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (UInt256.ofNat 13034) d9.head (by evm_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jumpiNT d10.head hcond (by evm_ov)
  exact RD.normalizeCounters r11 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManagerCreation_block_12977_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.land x0 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 12977) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 13010) (poolManagerCreation_block_12977_fallthrough_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManagerCreation_block_12977_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManagerCreation_block_13010`. -/
def poolManagerCreation_block_13010_stack {g : Sat256} {C : ℕ} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  (((g.subNat (C + ((21)) + 2)).toUInt256) :: x3 :: x2 :: (⟨0⟩ : UInt256) :: (⟨0⟩ : UInt256) :: (⟨0⟩ : UInt256) :: (⟨0⟩ : UInt256) :: x3 :: R)

/-- Automatically generated RD summary for bytecode block at pc 13010. -/
theorem poolManagerCreation_block_13010 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 13010) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 13019) (poolManagerCreation_block_13010_stack (g := g) (C := C) (x2 := x2) (x3 := x3) (R := R)) mem aw rdata σ (k + 9) (C + ((23))) := by
  let r0 := h
  have d0 := (Benchmarks.UniswapV4PoolManager.CreationBytecode.decodes_code tail (t := 12977) rfl).drop 11 13010 rfl
  have r1 := r0.pop d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push0 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup1 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.swap4 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup6 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := RD.genGas (RD.normalizeCounters (k' := k + 8) (C' := C + ((21))) r8 (by omega) (by omega)) d8.head (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManagerCreation_block_13010_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 13010) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 13019) (poolManagerCreation_block_13010_stack (g := g) (C := C) (x2 := x2) (x3 := x3) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManagerCreation_block_13010 hstack h)
  exact ⟨_, k', C', h'⟩

/- Unsupported instruction boundary at pc 13019: call (0xf1). No RD transition is asserted. Summaries resume at pc 13020 from a fresh symbolic RD state. -/

/-- Final stack for bytecode block summary `poolManagerCreation_block_13020_taken`. -/
def poolManagerCreation_block_13020_taken_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 13020. -/
theorem poolManagerCreation_block_13020_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.isZero x0) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains (UInt256.ofNat 12842) = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 13020) (x0 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 12842) (poolManagerCreation_block_13020_taken_stack (R := R)) mem aw rdata σ (k + 3) (C + ((16))) := by
  let r0 := h
  have d0 := (Benchmarks.UniswapV4PoolManager.CreationBytecode.decodes_code tail (t := 12977) rfl).drop 21 13020 rfl
  have r1 := r0.iszero d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 12842) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiT d2.head hcond (j tail (UInt256.ofNat 12842) hvalid) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManagerCreation_block_13020_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.isZero x0) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains (UInt256.ofNat 12842) = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 13020) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 12842) (poolManagerCreation_block_13020_taken_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManagerCreation_block_13020_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManagerCreation_block_13020_fallthrough`. -/
def poolManagerCreation_block_13020_fallthrough_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 13020. -/
theorem poolManagerCreation_block_13020_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.isZero x0) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 13020) (x0 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 13025) (poolManagerCreation_block_13020_fallthrough_stack (R := R)) mem aw rdata σ (k + 3) (C + ((16))) := by
  let r0 := h
  have d0 := (Benchmarks.UniswapV4PoolManager.CreationBytecode.decodes_code tail (t := 12977) rfl).drop 21 13020 rfl
  have r1 := r0.iszero d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 12842) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jumpiNT d2.head hcond (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManagerCreation_block_13020_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hcond : (UInt256.isZero x0) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 13020) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 13025) (poolManagerCreation_block_13020_fallthrough_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManagerCreation_block_13020_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManagerCreation_block_13025`. -/
def poolManagerCreation_block_13025_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 13025. -/
theorem poolManagerCreation_block_13025 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains x1 = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 13025) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 x1 (poolManagerCreation_block_13025_stack (R := R)) mem aw rdata σ (k + 2) (C + ((10))) := by
  let r0 := h
  have d0 := (Benchmarks.UniswapV4PoolManager.CreationBytecode.decodes_code tail (t := 12977) rfl).drop 24 13025 rfl
  have r1 := r0.pop d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.jump d1.head (j tail x1 hvalid) (by evm_ov)
  exact RD.normalizeCounters r2 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManagerCreation_block_13025_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains x1 = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 13025) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 x1 (poolManagerCreation_block_13025_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManagerCreation_block_13025 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 13027. -/
theorem poolManagerCreation_block_13027 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hguard0 : (⟨0⟩ : UInt256).toNat + (UInt256.ofNat rdata.size).toNat ≤ rdata.size)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 13027) (x0 :: R) mem aw rdata σ k C)
    : RDrev fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) g s0 := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.CreationBytecode.decodes_code tail (t := 13027) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pushConst (UInt256.ofNat 115792089237316195423570985008687907853269984665640564039457584007913129639904) (width := 32) (op := .PUSH32) (by decide) d1.head (by evm_ov)
  have d2 := d1.next (Nat.succ 32) rfl
  have r3 := r2.push1 (UInt256.ofNat 31) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.returndatasize d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.add d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.and d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d6.head (by evm_ov)
  have d7 := d6.next 21 rfl
  have r8 := r7.push1 (UInt256.ofNat 64) d7.head (by evm_ov)
  have d8 := d7.next 2 rfl
  have r9 := RD.genMload r8 d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap3 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.pushConst (UInt256.ofNat 65471790629645454178660596146476028365653364840128526520920088284819840040960) (width := 32) (op := .PUSH32) (by decide) d10.head (by evm_ov)
  have d11 := d10.next (Nat.succ 32) rfl
  have r12 := r11.dup5 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := RD.genMstore r12 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.and d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push1 (UInt256.ofNat 4) d14.head (by evm_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.dup4 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.add d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := RD.genMstore r17 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.push0 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.push1 (UInt256.ofNat 36) d19.head (by evm_ov)
  have d20 := d19.next 2 rfl
  have r21 := r20.dup4 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.add d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := RD.genMstore r22 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.push1 (UInt256.ofNat 128) d23.head (by evm_ov)
  have d24 := d23.next 2 rfl
  have r25 := r24.push1 (UInt256.ofNat 68) d24.head (by evm_ov)
  have d25 := d24.next 2 rfl
  have r26 := r25.dup4 d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.add d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := RD.genMstore r27 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.dup1 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.push1 (UInt256.ofNat 160) d29.head (by evm_ov)
  have d30 := d29.next 2 rfl
  have r31 := r30.add d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.push1 (UInt256.ofNat 100) d31.head (by evm_ov)
  have d32 := d31.next 2 rfl
  have r33 := r32.dup4 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.add d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := RD.genMstore r34 d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.returndatasize d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.push1 (UInt256.ofNat 132) d36.head (by evm_ov)
  have d37 := d36.next 2 rfl
  have r38 := r37.dup4 d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.add d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := RD.genMstore r39 d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.returndatasize d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.push0 d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.push1 (UInt256.ofNat 164) d42.head (by evm_ov)
  have d43 := d42.next 2 rfl
  have r44 := r43.dup5 d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.add d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := RD.genReturndatacopy r45 d45.head hguard0 (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.pushConst (UInt256.ofNat 110681827356485684912197162688225103980176724242050623989659667481839919955968) (width := 32) (op := .PUSH32) (by decide) d46.head (by evm_ov)
  have d47 := d46.next (Nat.succ 32) rfl
  have r48 := r47.push1 (UInt256.ofNat 196) d47.head (by evm_ov)
  have d48 := d47.next 2 rfl
  have r49 := r48.dup3 d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := r49.dup5 d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := r50.add d50.head (by evm_ov)
  have d51 := d50.next 1 rfl
  have r52 := r51.push1 (UInt256.ofNat 4) d51.head (by evm_ov)
  have d52 := d51.next 2 rfl
  have r53 := r52.push1 (UInt256.ofNat 164) d52.head (by evm_ov)
  have d53 := d52.next 2 rfl
  have r54 := r53.dup3 d53.head (by evm_ov)
  have d54 := d53.next 1 rfl
  have r55 := r54.add d54.head (by evm_ov)
  have d55 := d54.next 1 rfl
  have r56 := RD.genMstore r55 d55.head (by evm_ov)
  have d56 := d55.next 1 rfl
  have r57 := r56.add d56.head (by evm_ov)
  have d57 := d56.next 1 rfl
  have r58 := RD.genMstore r57 d57.head (by evm_ov)
  have d58 := d57.next 1 rfl
  have r59 := r58.push1 (UInt256.ofNat 228) d58.head (by evm_ov)
  have d59 := d58.next 2 rfl
  have r60 := r59.add d59.head (by evm_ov)
  have d60 := d59.next 1 rfl
  have r61 := r60.swap1 d60.head (by evm_ov)
  have d61 := d60.next 1 rfl
  exact RD.genRev r61 d61.head (by evm_ov)

/-- Final stack for bytecode block summary `poolManagerCreation_block_13219`. -/
def poolManagerCreation_block_13219_stack {g : Sat256} {mem : ByteArray} {aw : UInt256} {C : ℕ} {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  (((g.subNat (C + ((84) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 36)) (⟨32⟩ : UInt256))) + 2)).toUInt256) :: x0 :: (⟨0⟩ : UInt256) :: (memLoad (UInt256.ofNat 64) mem) :: (UInt256.ofNat 68) :: (⟨0⟩ : UInt256) :: (UInt256.ofNat 32) :: (UInt256.ofNat 64) :: (⟨0⟩ : UInt256) :: (memLoad (UInt256.ofNat 64) mem) :: x1 :: R)

/-- Final memory for bytecode block summary `poolManagerCreation_block_13219`. -/
def poolManagerCreation_block_13219_memory {mem : ByteArray} {x2 : UInt256} {x3 : UInt256} : ByteArray :=
  (x2.toByteArray.write 0 ((UInt256.land x3 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)).toByteArray.write 0 ((UInt256.ofNat 76450787359836037641860180984291677749980919077056822294353438043884394381312).toByteArray.write 0 mem (memLoad (UInt256.ofNat 64) mem).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)).toNat 32) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 36)).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 13219. -/
theorem poolManagerCreation_block_13219 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 15 ≤ 1024)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 13219) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 13306) (poolManagerCreation_block_13219_stack (g := g) (mem := mem) (aw := aw) (C := C) (x0 := x0) (x1 := x1) (R := R)) (poolManagerCreation_block_13219_memory (mem := mem) (x2 := x2) (x3 := x3)) (M (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 36)) (⟨32⟩ : UInt256)) rdata σ (k + 30) (C + ((86) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 36)) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.CreationBytecode.decodes_code tail (t := 13219) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 32) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push0 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push1 (UInt256.ofNat 68) d3.head (by evm_ov)
  have d4 := d3.next 2 rfl
  have r5 := r4.dup2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.swap5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.swap7 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup3 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push1 (UInt256.ofNat 64) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := r9.swap6 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d10.head (by evm_ov)
  have d11 := d10.next 21 rfl
  have r12 := r11.swap9 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.dup8 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := RD.genMload r13 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.swap10 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.dup11 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.swap5 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.pushConst (UInt256.ofNat 76450787359836037641860180984291677749980919077056822294353438043884394381312) (width := 32) (op := .PUSH32) (by decide) d17.head (by evm_ov)
  have d18 := d17.next (Nat.succ 32) rfl
  have r19 := r18.dup7 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := RD.genMstore r19 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.and d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.push1 (UInt256.ofNat 4) d21.head (by evm_ov)
  have d22 := d21.next 2 rfl
  have r23 := r22.dup6 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.add d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := RD.genMstore r24 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.push1 (UInt256.ofNat 36) d25.head (by evm_ov)
  have d26 := d25.next 2 rfl
  have r27 := r26.dup5 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.add d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := RD.genMstore r28 d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := RD.genGas (RD.normalizeCounters (k' := k + 29) (C' := C + ((84) + (memExpansionCost aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) + (memExpansionCost (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw (UInt256.ofNat 64) (⟨32⟩ : UInt256)) (memLoad (UInt256.ofNat 64) mem) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 4)) (⟨32⟩ : UInt256)) ((memLoad (UInt256.ofNat 64) mem) + (UInt256.ofNat 36)) (⟨32⟩ : UInt256)))) r29 (by omega) (by omega)) d29.head (by evm_ov)
  exact RD.normalizeCounters r30 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManagerCreation_block_13219_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 15 ≤ 1024)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 13219) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 13306) (poolManagerCreation_block_13219_stack (g := g) (mem := mem) (aw := aw) (C := C) (x0 := x0) (x1 := x1) (R := R)) (poolManagerCreation_block_13219_memory (mem := mem) (x2 := x2) (x3 := x3)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManagerCreation_block_13219 hstack h)
  exact ⟨_, k', C', h'⟩

/- Unsupported instruction boundary at pc 13306: call (0xf1). No RD transition is asserted. Summaries resume at pc 13307 from a fresh symbolic RD state. -/

/-- Final stack for bytecode block summary `poolManagerCreation_block_13307_taken`. -/
def poolManagerCreation_block_13307_taken_stack {R : List UInt256} : List UInt256 :=
  R

/-- Final memory for bytecode block summary `poolManagerCreation_block_13307_taken`. -/
def poolManagerCreation_block_13307_taken_memory {mem : ByteArray} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} : ByteArray :=
  (x2.toByteArray.write 0 (x2.toByteArray.write 0 (x2.toByteArray.write 0 mem x3.toNat 32) (x3 + (UInt256.ofNat 32)).toNat 32) (x3 + x1).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 13307. -/
theorem poolManagerCreation_block_13307_taken {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.land (UInt256.lor (UInt256.land (UInt256.eq (memLoad x2 mem) (UInt256.ofNat 1)) (UInt256.gt (UInt256.ofNat rdata.size) (UInt256.ofNat 31))) (UInt256.isZero (UInt256.ofNat rdata.size))) x0)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains (UInt256.ofNat 13155) = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 13307) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 13155) (poolManagerCreation_block_13307_taken_stack (R := R)) (poolManagerCreation_block_13307_taken_memory (mem := mem) (x1 := x1) (x2 := x2) (x3 := x3)) (M (M (M (M aw x2 (⟨32⟩ : UInt256)) x3 (⟨32⟩ : UInt256)) (x3 + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (x3 + x1) (⟨32⟩ : UInt256)) rdata σ (k + 26) (C + ((83) + (memExpansionCost aw x2 (⟨32⟩ : UInt256)) + (memExpansionCost (M aw x2 (⟨32⟩ : UInt256)) x3 (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw x2 (⟨32⟩ : UInt256)) x3 (⟨32⟩ : UInt256)) (x3 + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw x2 (⟨32⟩ : UInt256)) x3 (⟨32⟩ : UInt256)) (x3 + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (x3 + x1) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Benchmarks.UniswapV4PoolManager.CreationBytecode.decodes_code tail (t := 13219) rfl).drop 31 13307 rfl
  have r1 := r0.returndatasize d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.iszero d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 31) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.returndatasize d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.gt d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 1) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.dup6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := RD.genMload r7 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.eq d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.and d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.or d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.and d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.swap3 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup3 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup2 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := RD.genMstore r15 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.dup3 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.push1 (UInt256.ofNat 32) d17.head (by evm_ov)
  have d18 := d17.next 2 rfl
  have r19 := r18.dup3 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.add d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := RD.genMstore r20 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.add d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := RD.genMstore r22 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.iszero d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.push2 (UInt256.ofNat 13155) d24.head (by evm_ov)
  have d25 := d24.next 3 rfl
  have r26 := r25.jumpiT d25.head hcond (j tail (UInt256.ofNat 13155) hvalid) (by evm_ov)
  exact RD.normalizeCounters r26 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManagerCreation_block_13307_taken_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.land (UInt256.lor (UInt256.land (UInt256.eq (memLoad x2 mem) (UInt256.ofNat 1)) (UInt256.gt (UInt256.ofNat rdata.size) (UInt256.ofNat 31))) (UInt256.isZero (UInt256.ofNat rdata.size))) x0)) ≠ (UInt256.ofNat 0))
    (hvalid : (D_J Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode 0).contains (UInt256.ofNat 13155) = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 13307) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 13155) (poolManagerCreation_block_13307_taken_stack (R := R)) (poolManagerCreation_block_13307_taken_memory (mem := mem) (x1 := x1) (x2 := x2) (x3 := x3)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManagerCreation_block_13307_taken hstack hcond hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManagerCreation_block_13307_fallthrough`. -/
def poolManagerCreation_block_13307_fallthrough_stack {R : List UInt256} : List UInt256 :=
  R

/-- Final memory for bytecode block summary `poolManagerCreation_block_13307_fallthrough`. -/
def poolManagerCreation_block_13307_fallthrough_memory {mem : ByteArray} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} : ByteArray :=
  (x2.toByteArray.write 0 (x2.toByteArray.write 0 (x2.toByteArray.write 0 mem x3.toNat 32) (x3 + (UInt256.ofNat 32)).toNat 32) (x3 + x1).toNat 32)

/-- Automatically generated RD summary for bytecode block at pc 13307. -/
theorem poolManagerCreation_block_13307_fallthrough {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.land (UInt256.lor (UInt256.land (UInt256.eq (memLoad x2 mem) (UInt256.ofNat 1)) (UInt256.gt (UInt256.ofNat rdata.size) (UInt256.ofNat 31))) (UInt256.isZero (UInt256.ofNat rdata.size))) x0)) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 13307) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 13338) (poolManagerCreation_block_13307_fallthrough_stack (R := R)) (poolManagerCreation_block_13307_fallthrough_memory (mem := mem) (x1 := x1) (x2 := x2) (x3 := x3)) (M (M (M (M aw x2 (⟨32⟩ : UInt256)) x3 (⟨32⟩ : UInt256)) (x3 + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (x3 + x1) (⟨32⟩ : UInt256)) rdata σ (k + 26) (C + ((83) + (memExpansionCost aw x2 (⟨32⟩ : UInt256)) + (memExpansionCost (M aw x2 (⟨32⟩ : UInt256)) x3 (⟨32⟩ : UInt256)) + (memExpansionCost (M (M aw x2 (⟨32⟩ : UInt256)) x3 (⟨32⟩ : UInt256)) (x3 + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) + (memExpansionCost (M (M (M aw x2 (⟨32⟩ : UInt256)) x3 (⟨32⟩ : UInt256)) (x3 + (UInt256.ofNat 32)) (⟨32⟩ : UInt256)) (x3 + x1) (⟨32⟩ : UInt256)))) := by
  let r0 := h
  have d0 := (Benchmarks.UniswapV4PoolManager.CreationBytecode.decodes_code tail (t := 13219) rfl).drop 31 13307 rfl
  have r1 := r0.returndatasize d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.iszero d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 31) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := r3.returndatasize d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.gt d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push1 (UInt256.ofNat 1) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := r6.dup6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := RD.genMload r7 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.eq d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.and d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.or d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.and d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.swap3 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.dup3 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.dup2 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := RD.genMstore r15 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.dup3 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.push1 (UInt256.ofNat 32) d17.head (by evm_ov)
  have d18 := d17.next 2 rfl
  have r19 := r18.dup3 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.add d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := RD.genMstore r20 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.add d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := RD.genMstore r22 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.iszero d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.push2 (UInt256.ofNat 13155) d24.head (by evm_ov)
  have d25 := d24.next 3 rfl
  have r26 := r25.jumpiNT d25.head hcond (by evm_ov)
  exact RD.normalizeCounters r26 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManagerCreation_block_13307_fallthrough_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.land (UInt256.lor (UInt256.land (UInt256.eq (memLoad x2 mem) (UInt256.ofNat 1)) (UInt256.gt (UInt256.ofNat rdata.size) (UInt256.ofNat 31))) (UInt256.isZero (UInt256.ofNat rdata.size))) x0)) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 13307) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.poolManagerCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 13338) (poolManagerCreation_block_13307_fallthrough_stack (R := R)) (poolManagerCreation_block_13307_fallthrough_memory (mem := mem) (x1 := x1) (x2 := x2) (x3 := x3)) aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManagerCreation_block_13307_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

end poolManagerCreationBlocks
