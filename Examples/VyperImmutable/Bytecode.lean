import Reasoning.Disassembly.Facts

/-! `Immutable`'s runtime bytecode and its disassembly, see `Reasoning/Disassembly/Facts.lean`.
The bytes are those of `runtime.hex`. The theorems hold for the code followed by any `suffix`,
i.e. its immutables. -/

set_option maxRecDepth 100000 in
/-- The runtime bytecode. -/
def Examples.VyperImmutable.immutableBytecode : ByteArray := ⟨#[
  0x5f, 0x35, 0x60, 0xe0, 0x1c, 0x60, 0x02, 0x60, 0x03, 0x82, 0x16, 0x60, 0x01, 0x1b, 0x61, 0x00,
  0x87, 0x01, 0x60, 0x1e, 0x39, 0x5f, 0x51, 0x56, 0x5b, 0x63, 0x57, 0xde, 0x26, 0xa4, 0x81, 0x18,
  0x61, 0x00, 0x7f, 0x57, 0x34, 0x61, 0x00, 0x83, 0x57, 0x60, 0x60, 0x61, 0x00, 0x8f, 0x60, 0x40,
  0x39, 0x60, 0x60, 0x60, 0x40, 0xf3, 0x5b, 0x63, 0x8d, 0xa5, 0xcb, 0x5b, 0x81, 0x18, 0x61, 0x00,
  0x7f, 0x57, 0x34, 0x61, 0x00, 0x83, 0x57, 0x60, 0x20, 0x61, 0x00, 0x8f, 0x60, 0x40, 0x39, 0x60,
  0x20, 0x60, 0x40, 0xf3, 0x5b, 0x63, 0x5f, 0x33, 0x64, 0xc9, 0x81, 0x18, 0x61, 0x00, 0x7f, 0x57,
  0x60, 0x24, 0x36, 0x10, 0x34, 0x17, 0x61, 0x00, 0x83, 0x57, 0x60, 0x20, 0x61, 0x00, 0xaf, 0x5f,
  0x39, 0x5f, 0x51, 0x60, 0x04, 0x35, 0x14, 0x60, 0x40, 0x52, 0x60, 0x20, 0x60, 0x40, 0xf3, 0x5b,
  0x5f, 0x5f, 0xfd, 0x5b, 0x5f, 0x80, 0xfd, 0x00, 0x18, 0x00, 0x54, 0x00, 0x7f, 0x00, 0x36]⟩

namespace Examples.VyperImmutable.Bytecode

open Ethereum Ethereum.EVM EVM.Disassembly Reasoning.Disassembly Reasoning.Immutables

/-- The sections as a search tree, computed when this file is elaborated. -/
noncomputable def tree : EVM.Disassembly.Tree :=
  eval% EVM.Disassembly.Tree.ofSections (sectionsOf immutableBytecode [])

def bytes : List UInt8 := immutableBytecode.data.toList

/-- The sections with their offsets. -/
noncomputable def sections : List (Nat × List Instr) := tree.flat []

-- Since Lean 4.36 the kernel bounds its recursion by `maxRecDepth`; it recurses once per byte.
set_option maxRecDepth 1000000 in
/-- The sections are the disassembly of the bytes. -/
theorem check : Checked bytes sections := by decide +kernel

/-- The bytecode has no immutables to fill in. -/
theorem code_eq : immutableBytecode = filled bytes (fun _ => ⟨0⟩) sections :=
  eq_filled (by decide +kernel) _

/-- Sections before this offset end inside the code. -/
def lim : Nat := eval% limOf (sectionsOf immutableBytecode []) immutableBytecode.size

theorem inside : tailCheck sections bytes.length lim = true := by decide +kernel

/-- A section found in the tree decodes in the code followed by any `suffix`. -/
theorem decodes_code (suffix : ByteArray) {t : Nat} {s : List Instr} (h : tree.get? t = some s)
    (ht : t < lim := by decide) :
    Decodes (immutableBytecode ++ suffix) (fun _ => ⟨0⟩) (UInt256.ofNat t) s :=
  decodes_appended_tree check code_eq inside suffix h ht

/-- The offset of a section that starts with a `JUMPDEST` is a valid jump destination of the
code followed by any `suffix`. -/
theorem jumpdest_code (suffix : ByteArray) {t : Nat} {s : List Instr} (h : tree.get? t = some s)
    (hjd : startsJD s = true) (ht : t < 2 ^ 256 := by decide) :
    (D_J (immutableBytecode ++ suffix) 0).contains (UInt256.ofNat t) = true :=
  jumpdest_appended_tree check code_eq suffix h hjd ht

/-- The section at `lim` ends in a truncated push. The instructions before it decode in the
code followed by any `suffix`. -/
theorem decodes_last (suffix : ByteArray) :
    Decodes (immutableBytecode ++ suffix) (fun _ => ⟨0⟩) (UInt256.ofNat lim)
      (((tree.get? lim).getD []).take (eval% lastCount (sectionsOf immutableBytecode []) lim)) :=
  decodes_last_tree check code_eq inside (by decide +kernel) suffix

end Examples.VyperImmutable.Bytecode
