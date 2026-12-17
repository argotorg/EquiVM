import EquiVM.Examples.Pow.Spec
import Stele.Semantics
import Ethereum.Semantics
import EquiVM.Examples.Pow.Bytecode

/-! The hand-assembled initcode and its facts. -/

open Stele Ethereum Ethereum.EVM

/-- Minimal empty-constructor initcode that copies and returns `powBytecode`. -/
def powInitcode : ByteArray :=
  ⟨#[0x61, 0x01, 0x22, 0x60, 0x0c, 0x5f, 0x39, 0x61, 0x01, 0x22, 0x5f, 0xf3]⟩
    ++ powBytecode
