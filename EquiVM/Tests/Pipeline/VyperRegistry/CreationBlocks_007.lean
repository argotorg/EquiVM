import Reasoning.Reach
import Reasoning.Initcode
import EquiVM.Tests.Pipeline.VyperRegistry.CreationBytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace registryCreationBlocks

set_option maxRecDepth 10000

private abbrev j := Reasoning.Theory.D_J_contains_append_left EquiVM.Tests.Pipeline.VyperRegistry.registryCreationBytecode

/-- Automatically generated RD summary for bytecode block at pc 1591. -/
theorem registryCreation_block_1591 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.VyperRegistry.registryCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1591) R mem aw rdata σ k C)
    : RDrev fork (EquiVM.Tests.Pipeline.VyperRegistry.registryCreationBytecode ++ tail) g s0 := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.VyperRegistry.CreationBytecode.decodes_code tail (t := 1581) rfl).drop 8 1591 rfl
  have r1 := r0.push1 (UInt256.ofNat 32) d0.head (by evm_ov)
  have d1 := d0.next 2 rfl
  have r2 := r1.dup1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push1 (UInt256.ofNat 160) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := RD.genMstore r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 9) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push1 (UInt256.ofNat 64) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  have r7 := RD.genMstore r6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.pushConst (UInt256.ofNat 49951334845383019971626788737275015727498476547903358252245993671974541328384) (width := 32) (op := .PUSH32) (by decide) d7.head (by evm_ov)
  have d8 := d7.next (Nat.succ 32) rfl
  have r9 := r8.push1 (UInt256.ofNat 96) d8.head (by evm_ov)
  have d9 := d8.next 2 rfl
  have r10 := RD.genMstore r9 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.push1 (UInt256.ofNat 64) d10.head (by evm_ov)
  have d11 := d10.next 2 rfl
  have r12 := r11.dup2 d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 160) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.add d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push1 (UInt256.ofNat 41) d14.head (by evm_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.dup3 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.dup3 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := RD.genMcopy r17 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.dup1 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := RD.genMload r19 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.dup1 d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.push1 (UInt256.ofNat 32) d21.head (by evm_ov)
  have d22 := d21.next 2 rfl
  have r23 := r22.dup4 d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.add d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.add d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.push1 (UInt256.ofNat 31) d25.head (by evm_ov)
  have d26 := d25.next 2 rfl
  have r27 := r26.dup3 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  have r28 := r27.push0 d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.sub d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.and d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.calldatasize d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.dup3 d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := RD.genCalldatacopy r32 d32.head (by evm_ov)
  have d33 := d32.next 1 rfl
  have r34 := r33.pop d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.pop d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.push1 (UInt256.ofNat 31) d35.head (by evm_ov)
  have d36 := d35.next 2 rfl
  have r37 := r36.not d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.push1 (UInt256.ofNat 31) d37.head (by evm_ov)
  have d38 := d37.next 2 rfl
  have r39 := r38.dup3 d38.head (by evm_ov)
  have d39 := d38.next 1 rfl
  have r40 := RD.genMload r39 d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.push1 (UInt256.ofNat 32) d40.head (by evm_ov)
  have d41 := d40.next 2 rfl
  have r42 := r41.add d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.add d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.and d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.swap1 d44.head (by evm_ov)
  have d45 := d44.next 1 rfl
  have r46 := r45.pop d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.swap1 d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := r47.pop d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  have r49 := r48.dup2 d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := r49.add d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := r50.swap1 d50.head (by evm_ov)
  have d51 := d50.next 1 rfl
  have r52 := r51.pop d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := r52.push4 (UInt256.ofNat 147028384) d52.head (by evm_ov)
  have d53 := d52.next 5 rfl
  have r54 := r53.push1 (UInt256.ofNat 128) d53.head (by evm_ov)
  have d54 := d53.next 2 rfl
  have r55 := RD.genMstore r54 d54.head (by evm_ov)
  have d55 := d54.next 1 rfl
  have r56 := r55.dup1 d55.head (by evm_ov)
  have d56 := d55.next 1 rfl
  have r57 := r56.push1 (UInt256.ofNat 4) d56.head (by evm_ov)
  have d57 := d56.next 2 rfl
  have r58 := r57.add d57.head (by evm_ov)
  have d58 := d57.next 1 rfl
  have r59 := r58.push1 (UInt256.ofNat 156) d58.head (by evm_ov)
  have d59 := d58.next 2 rfl
  exact RD.genRev r59 d59.head (by evm_ov)

/-- Final stack for bytecode block summary `registryCreation_block_1703`. -/
def registryCreation_block_1703_stack {R : List UInt256} : List UInt256 :=
  R

/-- Automatically generated RD summary for bytecode block at pc 1703. -/
theorem registryCreation_block_1703 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (hvalid : (D_J EquiVM.Tests.Pipeline.VyperRegistry.registryCreationBytecode 0).contains x0 = true)
    (h : RD fork (EquiVM.Tests.Pipeline.VyperRegistry.registryCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1703) (x0 :: R) mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.VyperRegistry.registryCreationBytecode ++ tail) ee g s0 x0 (registryCreation_block_1703_stack (R := R)) mem aw rdata σ (k + 2) (C + ((9))) := by
  let r0 := h
  have d0 := EquiVM.Tests.Pipeline.VyperRegistry.CreationBytecode.decodes_code tail (t := 1703) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.jump d1.head (j tail x0 hvalid) (by evm_ov)
  exact RD.normalizeCounters r2 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem registryCreation_block_1703_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 : UInt256} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (hvalid : (D_J EquiVM.Tests.Pipeline.VyperRegistry.registryCreationBytecode 0).contains x0 = true)
    (h : RD fork (EquiVM.Tests.Pipeline.VyperRegistry.registryCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1703) (x0 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.VyperRegistry.registryCreationBytecode ++ tail) ee g s0 x0 (registryCreation_block_1703_stack (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (registryCreation_block_1703 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 1705. -/
theorem registryCreation_block_1705 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.VyperRegistry.registryCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1705) R mem aw rdata σ k C)
    : RDrev fork (EquiVM.Tests.Pipeline.VyperRegistry.registryCreationBytecode ++ tail) g s0 := by
  let r0 := h
  have d0 := EquiVM.Tests.Pipeline.VyperRegistry.CreationBytecode.decodes_code tail (t := 1705) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push0 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  exact RD.genRev r3 d3.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 1709. -/
theorem registryCreation_block_1709 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.VyperRegistry.registryCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1709) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RDrev fork (EquiVM.Tests.Pipeline.VyperRegistry.registryCreationBytecode ++ tail) g s0 := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.VyperRegistry.CreationBytecode.decodes_code tail (t := 1705) rfl).drop 4 1709 rfl
  have r1 := r0.sdiv d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  exact RD.genRev r1 d1.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 1711. -/
theorem registryCreation_block_1711 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.VyperRegistry.registryCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1711) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RDret fork (EquiVM.Tests.Pipeline.VyperRegistry.registryCreationBytecode ++ tail) g s0 σ ByteArray.empty := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.VyperRegistry.CreationBytecode.decodes_code tail (t := 1705) rfl).drop 6 1711 rfl
  have r1 := r0.div d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push4 (UInt256.ofNat 46138711) d1.head (by evm_ov)
  have d2 := d1.next 5 rfl
  exact r2.stop d2.head (by evm_ov)

/-- Final stack for bytecode block summary `registryCreation_block_1718`. -/
def registryCreation_block_1718_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {x8 : UInt256} {x9 : UInt256} {x10 : UInt256} {x11 : UInt256} {x12 : UInt256} {x13 : UInt256} {x14 : UInt256} {x15 : UInt256} {x16 : UInt256} {x17 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.mul x17 (UInt256.sdiv x9 ((UInt256.xor x0 x1) + x2))) :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: x14 :: x15 :: x16 :: x17 :: R)

/-- Automatically generated RD summary for bytecode block at pc 1718. -/
theorem registryCreation_block_1718 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 : UInt256} {R : List UInt256}
    (hstack : R.length + 18 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.VyperRegistry.registryCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1718) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: x14 :: x15 :: x16 :: x17 :: R) mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.VyperRegistry.registryCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1724) (registryCreation_block_1718_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (x11 := x11) (x12 := x12) (x13 := x13) (x14 := x14) (x15 := x15) (x16 := x16) (x17 := x17) (R := R)) mem aw rdata σ (k + 6) (C + ((22))) := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.VyperRegistry.CreationBytecode.decodes_code tail (t := 1705) rfl).drop 9 1718 rfl
  have r1 := r0.xor d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.add d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup8 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.sdiv d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup16 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.mul d5.head (by evm_ov)
  exact RD.normalizeCounters r6 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem registryCreation_block_1718_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 : UInt256} {R : List UInt256}
    (hstack : R.length + 18 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.VyperRegistry.registryCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1718) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: x14 :: x15 :: x16 :: x17 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.VyperRegistry.registryCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1724) (registryCreation_block_1718_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) (x9 := x9) (x10 := x10) (x11 := x11) (x12 := x12) (x13 := x13) (x14 := x14) (x15 := x15) (x16 := x16) (x17 := x17) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (registryCreation_block_1718 hstack h)
  exact ⟨_, k', C', h'⟩

/- Unsupported instruction boundary at pc 1724: unsupported_fc (0xfc). No RD transition is asserted. Summaries resume at pc 1725 from a fresh symbolic RD state. -/

/-- Final stack for bytecode block summary `registryCreation_block_1725`. -/
def registryCreation_block_1725_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.sdiv x0 x1) :: R)

/-- Automatically generated RD summary for bytecode block at pc 1725. -/
theorem registryCreation_block_1725 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.VyperRegistry.registryCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1725) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (EquiVM.Tests.Pipeline.VyperRegistry.registryCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1726) (registryCreation_block_1725_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 1) (C + ((5))) := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.VyperRegistry.CreationBytecode.decodes_code tail (t := 1705) rfl).drop 16 1725 rfl
  have r1 := r0.sdiv d0.head (by evm_ov)
  exact RD.normalizeCounters r1 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem registryCreation_block_1725_packed {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.VyperRegistry.registryCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1725) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (EquiVM.Tests.Pipeline.VyperRegistry.registryCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1726) (registryCreation_block_1725_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (registryCreation_block_1725 hstack h)
  exact ⟨_, k', C', h'⟩

/- Unsupported instruction boundary at pc 1726: unsupported_ce (0xce). No RD transition is asserted. Summaries resume at pc 1727 from a fresh symbolic RD state. -/

/-- Automatically generated RD summary for bytecode block at pc 1727. -/
theorem registryCreation_block_1727 {tail : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (EquiVM.Tests.Pipeline.VyperRegistry.registryCreationBytecode ++ tail) ee g s0 (UInt256.ofNat 1727) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RDrev fork (EquiVM.Tests.Pipeline.VyperRegistry.registryCreationBytecode ++ tail) g s0 := by
  let r0 := h
  have d0 := (EquiVM.Tests.Pipeline.VyperRegistry.CreationBytecode.decodes_code tail (t := 1705) rfl).drop 18 1727 rfl
  have r1 := r0.sdiv d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  exact RD.genRev r1 d1.head (by evm_ov)

end registryCreationBlocks
