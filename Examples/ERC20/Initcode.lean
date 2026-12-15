import Examples.ERC20.Spec
import Stele.Semantics
import Ethereum.Semantics
import Examples.ERC20.Bytecode

/-! The hand-assembled initcode and its facts. -/

open Stele Ethereum Ethereum.EVM

/-! ## Constructor/initcode bytecode

For constructor-equivalence we use compact straight-line initcode, following `CtorStore` and
`SimpleAuction`: it enforces the nonpayable constructor guard, copies the appended ABI
`initialSupply` word, writes `balanceOf[msg.sender]`, writes `totalSupply`, emits
`Transfer(address(0), msg.sender, initialSupply)`, and returns the deployed runtime above.
-/

/-- Constructor prefix; the deployed runtime starts at byte offset 95. -/
def erc20CtorPrefix : ByteArray :=
  ⟨#[
    0x34,             -- CALLVALUE
    0x80,             -- DUP1
    0x15,             -- ISZERO
    0x60, 0x09,       -- PUSH1 0x09       ; nonpayable-ok target
    0x57,             -- JUMPI
    0x5f,             -- PUSH0
    0x5f,             -- PUSH0
    0xfd,             -- REVERT
    0x5b,             -- JUMPDEST
    0x50,             -- POP
    0x60, 0x80,       -- PUSH1 0x80
    0x60, 0x40,       -- PUSH1 0x40
    0x52,             -- MSTORE           ; free-memory pointer word
    0x60, 0x20,       -- PUSH1 0x20       ; one ABI word
    0x61, 0x0a, 0xf3, -- PUSH2 0x0af3     ; initialSupply ABI word
    0x60, 0x40,       -- PUSH1 0x40       ; memory dst
    0x39,             -- CODECOPY
    0x60, 0x40,       -- PUSH1 0x40
    0x51,             -- MLOAD            ; initialSupply
    0x80,             -- DUP1             ; keep a copy for totalSupply
    0x33,             -- CALLER
    0x5f,             -- PUSH0
    0x52,             -- MSTORE           ; mapping key
    0x5f,             -- PUSH0            ; mapping base slot 0
    0x60, 0x20,       -- PUSH1 0x20
    0x52,             -- MSTORE
    0x60, 0x40,       -- PUSH1 0x40
    0x5f,             -- PUSH0
    0x20,             -- KECCAK256        ; balanceOf[msg.sender] slot
    0x55,             -- SSTORE
    0x60, 0x02,       -- PUSH1 0x02       ; totalSupply slot
    0x55,             -- SSTORE
    0x33,             -- CALLER           ; topic `to`
    0x5f,             -- PUSH0            ; topic `from`: address(0)
    0x7f,             -- PUSH32 keccak256("Transfer(address,address,uint256)")
    0xdd, 0xf2, 0x52, 0xad, 0x1b, 0xe2, 0xc8, 0x9b, 0x69, 0xc2, 0xb0, 0x68, 0xfc, 0x37, 0x8d, 0xaa,
    0x95, 0x2b, 0xa7, 0xf1, 0x63, 0xc4, 0xa1, 0x16, 0x28, 0xf5, 0x5a, 0x4d, 0xf5, 0x23, 0xb3, 0xef,
    0x60, 0x20,       -- PUSH1 0x20       ; data: one word
    0x60, 0x40,       -- PUSH1 0x40       ; initialSupply, still at 0x40
    0xa3,             -- LOG3
    0x61, 0x0a, 0x94, -- PUSH2 0x0a94     ; runtime length
    0x60, 0x5f,       -- PUSH1 0x5f       ; runtime offset
    0x5f,             -- PUSH0
    0x39,             -- CODECOPY
    0x61, 0x0a, 0x94, -- PUSH2 0x0a94
    0x5f,             -- PUSH0
    0xf3              -- RETURN
  ]⟩

/-- Pure creation/initcode for `ERC20`, without appended constructor ABI arguments. -/
def erc20Initcode : ByteArray := erc20CtorPrefix ++ erc20Bytecode
