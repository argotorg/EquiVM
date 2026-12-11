import Reasoning.Disassembly.Facts

/-! `CtorTruth`'s runtime bytecode and its disassembly, see `Reasoning/Disassembly/Facts.lean`.
The bytes are those of `runtime.hex`.

Notes from the previous, hand-written `Bytecode.lean`:

## Creation and runtime bytecode

Generated with:

```bash
solc --bin --bin-runtime --evm-version shanghai --no-cbor-metadata CtorTruth.sol
``` -/

set_option maxRecDepth 100000 in
/-- The runtime bytecode. -/
def ctorTruthRuntimeBytecode : ByteArray := ⟨#[
  0x60, 0x80, 0x60, 0x40, 0x52, 0x34, 0x80, 0x15, 0x60, 0x0e, 0x57, 0x5f, 0x5f, 0xfd, 0x5b, 0x50,
  0x60, 0x04, 0x36, 0x10, 0x60, 0x26, 0x57, 0x5f, 0x35, 0x60, 0xe0, 0x1c, 0x80, 0x63, 0x9e, 0x9f,
  0x51, 0xd2, 0x14, 0x60, 0x2a, 0x57, 0x5b, 0x5f, 0x5f, 0xfd, 0x5b, 0x60, 0x30, 0x60, 0x44, 0x56,
  0x5b, 0x60, 0x40, 0x51, 0x60, 0x3b, 0x91, 0x90, 0x60, 0x64, 0x56, 0x5b, 0x60, 0x40, 0x51, 0x80,
  0x91, 0x03, 0x90, 0xf3, 0x5b, 0x5f, 0x60, 0x01, 0x90, 0x50, 0x90, 0x56, 0x5b, 0x5f, 0x81, 0x15,
  0x15, 0x90, 0x50, 0x91, 0x90, 0x50, 0x56, 0x5b, 0x60, 0x5e, 0x81, 0x60, 0x4c, 0x56, 0x5b, 0x82,
  0x52, 0x50, 0x50, 0x56, 0x5b, 0x5f, 0x60, 0x20, 0x82, 0x01, 0x90, 0x50, 0x60, 0x75, 0x5f, 0x83,
  0x01, 0x84, 0x60, 0x57, 0x56, 0x5b, 0x92, 0x91, 0x50, 0x50, 0x56]⟩

namespace Examples.CtorTruth.Bytecode

open Ethereum Ethereum.EVM EVM.Disassembly Reasoning.Disassembly Reasoning.Immutables

/-- The sections as a search tree, computed when this file is elaborated. -/
noncomputable def tree : EVM.Disassembly.Tree :=
  eval% EVM.Disassembly.Tree.ofSections (sectionsOf ctorTruthRuntimeBytecode [])

def bytes : List UInt8 := ctorTruthRuntimeBytecode.data.toList

/-- The sections with their offsets. -/
noncomputable def sections : List (Nat × List Instr) := tree.flat []

-- Since Lean 4.36 the kernel bounds its recursion by `maxRecDepth`; it recurses once per byte.
set_option maxRecDepth 1000000 in
/-- The sections are the disassembly of the bytes. -/
theorem check : Checked bytes sections := by decide +kernel

/-- Membership in `D_J` as a lookup in `tree`, for the `jump_dest` tactic. -/
@[valid_jumps] theorem _root_.ctorTruthRuntimeValidJumps (t : UInt256) :
    (D_J ctorTruthRuntimeBytecode 0).contains t =
      ((tree.get? t.toNat).map startsJD).getD false :=
  contains_eq_tree check t

/-- The bytecode has no immutables to fill in. -/
theorem code_eq : ctorTruthRuntimeBytecode = filled bytes (fun _ => ⟨0⟩) sections :=
  eq_filled (by decide +kernel) _

/-- A section found in the tree decodes at its offset. -/
theorem decodes_code {t : Nat} {s : List Instr} (h : tree.get? t = some s) :
    Decodes ctorTruthRuntimeBytecode (fun _ => ⟨0⟩) (UInt256.ofNat t) s :=
  decodes_tree check code_eq h

/-- The offset of a section that starts with a `JUMPDEST` is a valid jump destination. -/
theorem jumpdest_code {t : Nat} {s : List Instr} (h : tree.get? t = some s)
    (hjd : startsJD s = true) (ht : t < 2 ^ 256 := by decide) :
    (D_J ctorTruthRuntimeBytecode 0).contains (UInt256.ofNat t) = true :=
  jumpdest_tree check code_eq h hjd ht

end Examples.CtorTruth.Bytecode
