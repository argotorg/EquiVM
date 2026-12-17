import EquiVM.Examples.VyperERC20.Spec
import EquiVM.Examples.ERC20.Bytecode
import Stele.Semantics
import Ethereum.Semantics
import EquiVM.Examples.VyperERC20.Bytecode

/-! The hand-assembled initcode and its facts. -/

open Stele Ethereum Ethereum.EVM

/--
`vyper --no-bytecode-metadata -f bytecode EquiVM/Examples/VyperERC20/ERC20.vy`
constructor prefix without the deployed runtime and without appended constructor ABI arguments.
-/
def vyperERC20CtorPrefix : ByteArray :=
  ⟨#[
    52, 97, 0, 103, 87, 96, 32, 97, 3, 158, 95, 57, 95, 81, 95, 51, 96, 32, 82, 95, 82, 96, 64, 95, 32,
    85, 96, 32, 97, 3, 158, 95, 57, 95, 81, 96, 2, 85, 51, 95, 127, 221, 242, 82, 173, 27, 226, 200, 155, 105,
    194, 176, 104, 252, 55, 141, 170, 149, 43, 167, 241, 99, 196, 161, 22, 40, 245, 90, 77, 245, 35, 179, 239, 96, 32,
    97, 3, 158, 96, 64, 57, 96, 32, 96, 64, 163, 97, 3, 51, 97, 0, 107, 97, 0, 0, 57, 97, 3, 51, 97,
    0, 0, 243, 91, 95, 128, 253
  ]⟩

/--
`vyper --no-bytecode-metadata -f bytecode EquiVM/Examples/VyperERC20/ERC20.vy`
without appended constructor ABI arguments.
-/
def vyperERC20Initcode : ByteArray :=
  vyperERC20CtorPrefix ++ vyperERC20Bytecode
