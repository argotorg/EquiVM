import EquiVM.Examples.StringStoreLite.Spec
import Stele.Semantics
import Ethereum.Semantics
import Reasoning.Initcode
import EquiVM.Examples.StringStoreLite.Bytecode

/-! The hand-assembled initcode and its facts. -/

open Stele Ethereum Ethereum.EVM

/-- Minimal pure creation/initcode for `StringStoreLite`.

It returns the runtime bytes appended after this 10-byte prefix:
`PUSH2 1611; DUP1; PUSH1 10; PUSH0; CODECOPY; PUSH0; RETURN`.
-/
def stringStoreLiteInitcodePrefix : ByteArray :=
  ⟨#[0x61, 0x06, 0x4b, 0x80, 0x60, 0x0a, 0x5f, 0x39, 0x5f, 0xf3]⟩

/-- Creation bytecode for `StringStoreLite`, without constructor ABI arguments. -/
def stringStoreLiteInitcode : ByteArray :=
  stringStoreLiteInitcodePrefix ++ stringStoreLiteBytecode

theorem stringStoreLiteDecode0 :
    decode stringStoreLiteInitcode ⟨0⟩ = some (.Push .PUSH2, some (⟨1611⟩, 2)) := by
  native_decide

theorem stringStoreLiteDecode3 :
    decode stringStoreLiteInitcode ⟨3⟩ = some (.DUP1, .none) := by
  native_decide

theorem stringStoreLiteDecode4 :
    decode stringStoreLiteInitcode ⟨4⟩ = some (.Push .PUSH1, some (⟨10⟩, 1)) := by
  native_decide

theorem stringStoreLiteDecode6 :
    decode stringStoreLiteInitcode ⟨6⟩ = some (.PUSH0, .none) := by
  native_decide

theorem stringStoreLiteDecode7 :
    decode stringStoreLiteInitcode ⟨7⟩ = some (.CODECOPY, .none) := by
  native_decide

theorem stringStoreLiteDecode8 :
    decode stringStoreLiteInitcode ⟨8⟩ = some (.PUSH0, .none) := by
  native_decide

theorem stringStoreLiteDecode9 :
    decode stringStoreLiteInitcode ⟨9⟩ = some (.RETURN, .none) := by
  native_decide
