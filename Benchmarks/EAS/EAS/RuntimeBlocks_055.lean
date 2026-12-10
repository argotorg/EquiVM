import Reasoning.Reach
import Reasoning.Immutables
import Benchmarks.EAS.EAS.ImmutableCode
import Benchmarks.EAS.EAS.Bytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace easBlocks

open Reasoning.Immutables
set_option maxRecDepth 10000

/-- Automatically generated RD summary for bytecode block at pc 17016. -/
theorem eas_block_17016 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (h : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 17016) R mem aw rdata σ k C)
    : RDrev fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) g s0 := by
  let r0 := h
  have d0 := Benchmarks.EAS.EAS.Bytecode.decodes_code immWords (t := 17016) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push1 (UInt256.ofNat 132) d1.head (by evm_ov)
  have d2 := d1.next 2 rfl
  have r3 := r2.push1 (UInt256.ofNat 64) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := RD.genMload r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.pushConst (UInt256.ofNat 3963877391197344453575983046348115674221700746820753546331534351508065746944) (width := 32) (op := .PUSH32) (by decide) d4.head (by evm_ov)
  have d5 := d4.next (Nat.succ 32) rfl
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
  have r13 := r12.push1 (UInt256.ofNat 34) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.push1 (UInt256.ofNat 36) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.dup3 d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.add d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := RD.genMstore r16 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.pushConst (UInt256.ofNat 31328436868881898538041100389690153948709681386377410647826978248703857811820) (width := 32) (op := .PUSH32) (by decide) d17.head (by evm_ov)
  have d18 := d17.next (Nat.succ 32) rfl
  have r19 := r18.push1 (UInt256.ofNat 68) d18.head (by evm_ov)
  have d19 := d18.next 2 rfl
  have r20 := r19.dup3 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.add d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := RD.genMstore r21 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.pushConst (UInt256.ofNat 53099054837784784256966839789826930156163373552802976548428631167447102128128) (width := 32) (op := .PUSH32) (by decide) d22.head (by evm_ov)
  have d23 := d22.next (Nat.succ 32) rfl
  have r24 := r23.push1 (UInt256.ofNat 100) d23.head (by evm_ov)
  have d24 := d23.next 2 rfl
  have r25 := r24.dup3 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.add d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := RD.genMstore r26 d26.head (by evm_ov)
  have d27 := d26.next 1 rfl
  exact RD.genRev r27 d27.head (by evm_ov)

/-- Automatically generated RD summary for bytecode block at pc 17148. -/
theorem eas_block_17148 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 17148) R mem aw rdata σ k C)
    : RDrev fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) g s0 := by
  let r0 := h
  have d0 := Benchmarks.EAS.EAS.Bytecode.decodes_code immWords (t := 17148) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pushConst (UInt256.ofNat 35408467139433450592217433187231851964531694900788300625387963629091585785856) (width := 32) (op := .PUSH32) (by decide) d1.head (by evm_ov)
  have d2 := d1.next (Nat.succ 32) rfl
  have r3 := r2.push1 (UInt256.ofNat 0) d2.head (by evm_ov)
  have d3 := d2.next 2 rfl
  have r4 := RD.genMstore r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 33) d4.head (by evm_ov)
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

/-- Automatically generated RD summary for bytecode block at pc 17195. -/
theorem eas_block_17195 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (h : RD fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) ee g s0 (UInt256.ofNat 17195) R mem aw rdata σ k C)
    : RDinvalid fork (Benchmarks.EAS.EAS.immutableLayout.runtime Benchmarks.EAS.EAS.easBytecode immWords) g s0 := by
  let r0 := h
  have d0 := (Benchmarks.EAS.EAS.Bytecode.decodes_code immWords (t := 17148) rfl).drop 10 17195 rfl
  exact RD.invalid r0 d0.head

end easBlocks
