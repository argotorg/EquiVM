import EquiVM.Examples.Reuse.Spec
import Stele.Semantics
import EquiVM.Examples.Reuse.Bytecode

/-! The hand-assembled initcode and its facts. -/

open Stele Ethereum Ethereum.EVM

/-- Minimal empty-constructor initcode that copies and returns `cBytecode`. -/
def cInitcode : ByteArray :=
  ⟨#[0x61, 0x01, 0x0f, 0x60, 0x0c, 0x5f, 0x39, 0x61, 0x01, 0x0f, 0x5f, 0xf3]⟩
    ++ cBytecode
