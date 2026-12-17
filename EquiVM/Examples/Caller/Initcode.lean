import EquiVM.Examples.Caller.Spec
import Stele.Semantics
import Ethereum.Semantics
import EquiVM.Examples.Caller.Bytecode

/-! The hand-assembled initcode and its facts. -/

open Stele Ethereum Ethereum.EVM

/-- Minimal empty-constructor initcode that copies and returns `callerBytecode`. -/
def callerInitcode : ByteArray :=
  ⟨#[0x61, 0x02, 0x37, 0x60, 0x0c, 0x5f, 0x39, 0x61, 0x02, 0x37, 0x5f, 0xf3]⟩
    ++ callerBytecode
