import Reasoning.MemCascade

namespace Tests.Reasoning.MemoryObservations

open Ethereum Ethereum.EVM

private def head : UInt256 :=
  ⟨0x0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f20⟩

private def tail : UInt256 :=
  ⟨0xa1a2a3a4a5a6a7a8a9aaabacadaeafb0b1b2b3b4b5b6b7b8b9babbbcbdbebfc0⟩

-- Frozen bytes, independent of both word encoders and word decoders.
private def headBytes : ByteArray :=
  ⟨#[0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08,
     0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f, 0x10,
     0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18,
     0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x1f, 0x20]⟩

private def tailBytes : ByteArray :=
  ⟨#[0xa1, 0xa2, 0xa3, 0xa4, 0xa5, 0xa6, 0xa7, 0xa8,
     0xa9, 0xaa, 0xab, 0xac, 0xad, 0xae, 0xaf, 0xb0,
     0xb1, 0xb2, 0xb3, 0xb4, 0xb5, 0xb6, 0xb7, 0xb8,
     0xb9, 0xba, 0xbb, 0xbc, 0xbd, 0xbe, 0xbf, 0xc0]⟩

private def emptyMem : MachineState := { (default : MachineState) with memory := ByteArray.empty }

private def tailFirst : MachineState := (emptyMem.mstore ⟨32⟩ tail).mstore ⟨0⟩ head

-- This executable prefix also works with only `import Ethereum.Semantics` for mutation checks.
#guard (tailFirst.memory.readWithPadding 0 64).data == (headBytes ++ tailBytes).data
#guard ((({ emptyMem with memory := headBytes } : MachineState).mload ⟨0⟩).1 == head)
#guard ((tailFirst.mload ⟨0⟩).1 == head)
#guard ((((emptyMem.mstore ⟨0⟩ head).mstore ⟨31⟩ tail).mload ⟨0⟩).1 ==
  ⟨0x0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1fa1⟩)

private def copyInput : ByteArray := ⟨#[0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88]⟩
private def copyRight : ByteArray := ⟨#[0x11, 0x22, 0x11, 0x22, 0x33, 0x44, 0x77, 0x88]⟩
private def copyLeft : ByteArray := ⟨#[0x33, 0x44, 0x55, 0x66, 0x55, 0x66, 0x77, 0x88]⟩
private def copyEnd : ByteArray := ⟨#[0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0, 0]⟩

private def copyMachine : MachineState :=
  { (default : MachineState) with
    memory := copyInput
    pc := ⟨0⟩
    gasAvailable := .ofUInt256 ⟨100⟩
    activeWords := ⟨1⟩ }

-- Single Cancun MCOPY, with a supplied stack in EVM order and one already active word.
private def runMcopy (dest src len : UInt256) : Option (Array UInt8 × Nat × Nat) :=
  let s : State := { (default : State) with
    executionEnv.code := ⟨#[0x5e]⟩
    machineState := { copyMachine with stack := [dest, src, len] } }
  match Xstep .cancun #[] s with
  | .ok (next, none) =>
    let μ := next.machineState
    some (μ.memory.data, μ.gasAvailable.toNat, μ.activeWords.toNat)
  | _ => none

#guard runMcopy ⟨2⟩ ⟨0⟩ ⟨4⟩ == some (copyRight.data, 94, 1)
#guard runMcopy ⟨0⟩ ⟨2⟩ ⟨4⟩ == some (copyLeft.data, 94, 1)
#guard runMcopy ⟨100⟩ ⟨100⟩ ⟨0⟩ == some (copyInput.data, 97, 1)
#guard runMcopy ⟨6⟩ ⟨8⟩ ⟨4⟩ == some (copyEnd.data, 94, 1)

section Proofs

open Reasoning.Theory

private theorem decodeHeadBytes : UInt256.ofNat (fromByteArrayBigEndian headBytes) = head := by
  rw [fromByteArrayBigEndian, byteArray_toList_eq]
  rfl

private theorem decodeTailBytes : UInt256.ofNat (fromByteArrayBigEndian tailBytes) = tail := by
  rw [fromByteArrayBigEndian, byteArray_toList_eq]
  rfl

private theorem encodeHead : head.toByteArray = headBytes :=
  decodeHeadBytes ▸ toByteArray_ofNat_fromByteArrayBigEndian_of_size rfl

private theorem encodeTail : tail.toByteArray = tailBytes :=
  decodeTailBytes ▸ toByteArray_ofNat_fromByteArrayBigEndian_of_size rfl

theorem sparseReadBack : ((emptyMem.mstore ⟨64⟩ head).mload ⟨64⟩).1 = head :=
  memoryWordLoad_writeWord ByteArray.empty ⟨64⟩ head

theorem sparsePaddingAtZero : ((emptyMem.mstore ⟨64⟩ head).mload ⟨0⟩).1 = ⟨0⟩ := by
  change memoryWordLoad (writeWord ByteArray.empty 64 head) ⟨0⟩ = ⟨0⟩
  rw [memoryWordLoad_writeWord_disjoint _ _ _ _ (Or.inl (by decide))]
  rfl

#guard (let written := emptyMem.mstore ⟨64⟩ head
  (written.mload ⟨64⟩).1 == head && (written.mload ⟨0⟩).1 == ⟨0⟩)

theorem sparseDisjointPadding : ((emptyMem.mstore ⟨64⟩ head).mload ⟨32⟩).1 = ⟨0⟩ := by
  change memoryWordLoad (writeCascade ByteArray.empty [(64, head)]) ⟨32⟩ = ⟨0⟩
  rw [memoryWordLoad_writeCascade_disjoint]
  · rfl
  · intro w hw
    simp only [List.mem_singleton] at hw
    subst w
    exact Or.inl (by decide)

theorem sparseAbovePadding : ((emptyMem.mstore ⟨64⟩ head).mload ⟨96⟩).1 = ⟨0⟩ := by
  change memoryWordLoad (writeCascade ByteArray.empty [(64, head)]) ⟨96⟩ = ⟨0⟩
  rw [memoryWordLoad_writeCascade_above]
  · rfl
  · intro w hw
    simp only [List.mem_singleton] at hw
    subst w
    decide

theorem tailFirstByteOrder : tailFirst.memory.readWithPadding 0 64 = headBytes ++ tailBytes := by
  change (wordAt0Mem head (wordAt32Mem tail ByteArray.empty)).readWithPadding 0 64 = _
  rw [wordAt0Mem_wordAt32Mem_read0_64, encodeHead, encodeTail]

theorem distance32PreservesWord :
    (((emptyMem.mstore ⟨0⟩ head).mstore ⟨32⟩ tail).mload ⟨0⟩).1 = head := by
  change memoryWordLoad (writeWord (writeWord ByteArray.empty 0 head) 32 tail) ⟨0⟩ = head
  rw [memoryWordLoad_writeWord_disjoint _ _ _ _ (Or.inl (by decide))]
  exact memoryWordLoad_writeWord ByteArray.empty ⟨0⟩ head

-- At distance 31 the head's last byte (0x20) is replaced by the tail's first byte (0xa1).
theorem distance31ChangesBoundary :
    ((emptyMem.mstore ⟨0⟩ head).mstore ⟨31⟩ tail).memory.readWithPadding 31 1 = ⟨#[0xa1]⟩ := by
  change (writeWord (writeWord ByteArray.empty 0 head) 31 tail).readWithPadding (31 + 0) 1 = _
  rw [writeWord_sparse_read_window _ 31 0 1 tail (by decide) (by decide) (by decide), encodeTail]
  rfl

theorem rightOverlapSnapshot : (copyMachine.mcopy ⟨2⟩ ⟨0⟩ ⟨4⟩).memory = copyRight := by
  change copyInput.write 0 copyInput 2 4 = copyRight
  rw [copyWindow_eq _ _ _ _ _ (by decide) (by decide) (by decide)]
  rfl

theorem leftOverlapSnapshot : (copyMachine.mcopy ⟨0⟩ ⟨2⟩ ⟨4⟩).memory = copyLeft := by
  change copyInput.write 2 copyInput 0 4 = copyLeft
  rw [copyWindow_eq _ _ _ _ _ (by decide) (by decide) (by decide)]
  rfl

theorem emptyCopy : (copyMachine.mcopy ⟨100⟩ ⟨100⟩ ⟨0⟩).memory = copyInput :=
  byteArray_write_len_zero copyInput copyInput 100 100

-- Two zeroes replace existing bytes; two more come from read padding beyond physical memory.
theorem exactEndPadding :
    (copyMachine.mcopy ⟨6⟩ ⟨8⟩ ⟨4⟩).memory.readWithPadding 6 4 = ⟨#[0, 0, 0, 0]⟩ := by
  change (copyInput.write copyInput.size copyInput 6 4).readWithPadding 6 4 = _
  rw [readWithPadding_writePastEnd copyInput copyInput (dest := 6) (len := 4) (off := 6)
    (width := 4) (by decide) (by decide) (by decide)]
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [byteArray_zeroes_toList]
  rfl

private def outputBase : ByteArray := tailBytes ++ tailBytes

private def shortOutput : ByteArray := callOutputMem outputBase headBytes ⟨0⟩ ⟨64⟩

-- The output window is 64 bytes; the child supplies only its first 32 bytes.
theorem shortOutputPreservesTail : shortOutput = headBytes ++ tailBytes := by
  change headBytes.write 0 outputBase 0 32 = _
  rw [copyWindow_eq _ _ _ _ _ (by decide) (by decide) (by decide)]
  rfl

theorem shortOutputWordObservations :
    memoryWordLoad shortOutput ⟨0⟩ = head ∧ memoryWordLoad shortOutput ⟨32⟩ = tail := by
  change memoryWordLoad (headBytes.write 0 outputBase 0 32) ⟨0⟩ = head ∧
    memoryWordLoad (headBytes.write 0 outputBase 0 32) ⟨32⟩ = tail
  constructor
  · rw [memoryWordLoad_copyWindow headBytes outputBase (srcOff := 0) (dest := 0)
      (len := 32) (off := 0) (srcWord := ⟨0⟩) (destWord := ⟨0⟩)
      rfl rfl (by decide) (by decide) (by decide), memoryWordLoad_eq_readWithPadding]
    change UInt256.ofNat (fromByteArrayBigEndian (headBytes.readWithPadding 0 32)) = head
    rw [readWithPadding_eq_extract _ _ (by decide),
      show headBytes.extract 0 (0 + 32) = headBytes from byteArray_extract_self headBytes,
      decodeHeadBytes]
  · rw [memoryWordLoad_copyWindow_preserved headBytes outputBase (srcOff := 0) (dest := 0)
      (len := 32) (word := ⟨32⟩) (by decide) (by decide) (by decide) (by decide)
      (Or.inr (by decide)), memoryWordLoad_eq_readWithPadding]
    change UInt256.ofNat (fromByteArrayBigEndian (outputBase.readWithPadding 32 32)) = tail
    rw [readWithPadding_eq_extract _ _ (by decide),
      show outputBase.extract 32 64 = tailBytes from extract_append_right tailBytes tailBytes,
      decodeTailBytes]

end Proofs
end Tests.Reasoning.MemoryObservations
