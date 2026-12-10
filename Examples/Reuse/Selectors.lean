import Examples.Reuse.Spec
import Stele.Semantics

/-! Selector facts (keccak of each function signature). -/

open Stele Ethereum Ethereum.EVM

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- `keccak("f(uint256)")[0:4] = 0xb3de648b`. -/
theorem cFSelectorBytes :
    (KEC (String.toByteArray (Stele.transitionSigStr Reuse.fTransition))).extract 0 4
      = ⟨#[0xb3, 0xde, 0x64, 0x8b]⟩ := by
  have hsig : Stele.transitionSigStr Reuse.fTransition = "f(uint256)" := by
    simp [Stele.transitionSigStr, ABI.printSignature, transitionSignature,
      Reuse.fTransition, Reuse.uint256, Reuse.uint256Int, ABI.abiToSigStr,
      ABI.elemToSigStr, ABI.intTypeToSigStr,
      show Nat.repr 256 = "256" by decide +kernel]
    decide +kernel
  rw [hsig]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- `keccak("g(uint256)")[0:4] = 0xe420264a`. -/
theorem cGSelectorBytes :
    (KEC (String.toByteArray (Stele.transitionSigStr Reuse.gTransition))).extract 0 4
      = ⟨#[0xe4, 0x20, 0x26, 0x4a]⟩ := by
  have hsig : Stele.transitionSigStr Reuse.gTransition = "g(uint256)" := by
    simp [Stele.transitionSigStr, ABI.printSignature, transitionSignature,
      Reuse.gTransition, Reuse.uint256, Reuse.uint256Int, ABI.abiToSigStr,
      ABI.elemToSigStr, ABI.intTypeToSigStr,
      show Nat.repr 256 = "256" by decide +kernel]
    decide +kernel
  rw [hsig]
  decide +kernel
