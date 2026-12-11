import Reasoning.Disassembly.Facts

/-! `CtorStore`'s runtime bytecode and its disassembly, see `Reasoning/Disassembly/Facts.lean`.
The bytes are those of `runtime.hex`.

Notes from the previous, hand-written `Bytecode.lean`:

## Creation and runtime bytecode

This example uses intentionally minimal straight-line creation bytecode rather than solc's full ABI
decoder.  The pure initcode copies the one appended ABI word, stores it in slot 0, copies the runtime
from its embedded suffix, and returns it. -/

set_option maxRecDepth 100000 in
/-- The runtime bytecode. -/
def ctorStoreRuntimeBytecode : ByteArray := ⟨#[
  0x60, 0x80, 0x60, 0x40, 0x52, 0x5f, 0x5f, 0xfd]⟩

namespace Examples.CtorStore.Bytecode

open Ethereum Ethereum.EVM EVM.Disassembly Reasoning.Disassembly Reasoning.Immutables

/-- The sections as a search tree, computed when this file is elaborated. -/
noncomputable def tree : EVM.Disassembly.Tree :=
  eval% EVM.Disassembly.Tree.ofSections (sectionsOf ctorStoreRuntimeBytecode [])

def bytes : List UInt8 := ctorStoreRuntimeBytecode.data.toList

/-- The sections with their offsets. -/
noncomputable def sections : List (Nat × List Instr) := tree.flat []

-- Since Lean 4.36 the kernel bounds its recursion by `maxRecDepth`; it recurses once per byte.
set_option maxRecDepth 1000000 in
/-- The sections are the disassembly of the bytes. -/
theorem check : Checked bytes sections := by decide +kernel

/-- Membership in `D_J` as a lookup in `tree`, for the `jump_dest` tactic. -/
@[valid_jumps] theorem _root_.ctorStoreRuntimeValidJumps (t : UInt256) :
    (D_J ctorStoreRuntimeBytecode 0).contains t =
      ((tree.get? t.toNat).map startsJD).getD false :=
  contains_eq_tree check t

/-- The bytecode has no immutables to fill in. -/
theorem code_eq : ctorStoreRuntimeBytecode = filled bytes (fun _ => ⟨0⟩) sections :=
  eq_filled (by decide +kernel) _

/-- A section found in the tree decodes at its offset. -/
theorem decodes_code {t : Nat} {s : List Instr} (h : tree.get? t = some s) :
    Decodes ctorStoreRuntimeBytecode (fun _ => ⟨0⟩) (UInt256.ofNat t) s :=
  decodes_tree check code_eq h

/-- The offset of a section that starts with a `JUMPDEST` is a valid jump destination. -/
theorem jumpdest_code {t : Nat} {s : List Instr} (h : tree.get? t = some s)
    (hjd : startsJD s = true) (ht : t < 2 ^ 256 := by decide) :
    (D_J ctorStoreRuntimeBytecode 0).contains (UInt256.ofNat t) = true :=
  jumpdest_tree check code_eq h hjd ht

end Examples.CtorStore.Bytecode
