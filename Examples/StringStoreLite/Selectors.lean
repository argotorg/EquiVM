import Examples.StringStoreLite.Spec
import Stele.Semantics
import Ethereum.Semantics
import Reasoning.Initcode

/-! Selector facts (keccak of each function signature). -/

open Stele Ethereum Ethereum.EVM

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- `keccak("set(string)")[0:4]`. -/
theorem setSelectorBytes :
    (KEC (String.toByteArray (Stele.transitionSigStr StringStoreLite.setTransition))).extract 0 4
      = ⟨#[0x4e, 0xd3, 0x88, 0x5e]⟩ := by
  have hsig : Stele.transitionSigStr StringStoreLite.setTransition = "set(string)" := by
    simp [Stele.transitionSigStr, ABI.printSignature, transitionSignature,
      StringStoreLite.setTransition, StringStoreLite.stringTy,
      ABI.abiToSigStr]
    decide +kernel
  rw [hsig]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- `keccak("clearCurrent()")[0:4]`. -/
theorem clearCurrentSelectorBytes :
    (KEC (String.toByteArray (Stele.transitionSigStr StringStoreLite.clearCurrentTransition))).extract 0 4
      = ⟨#[0xa6, 0xdf, 0xa2, 0x62]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- `keccak("currentLength()")[0:4]`. -/
theorem currentLengthSelectorBytes :
    (KEC (String.toByteArray (Stele.transitionSigStr StringStoreLite.currentLengthGetter))).extract 0 4
      = ⟨#[0xa3, 0xd3, 0x5f, 0x36]⟩ := by
  decide +kernel
