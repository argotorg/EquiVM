import Examples.Caller.Spec
import Stele.Semantics
import Ethereum.Semantics

/-! Selector facts (keccak of each function signature). -/

open Stele Ethereum Ethereum.EVM

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- `keccak("run(address,uint256)")[0:4] = 0x381fd190`. -/
theorem callerSelectorBytes :
    (KEC (String.toByteArray (Stele.transitionSigStr Caller.runTransition))).extract 0 4
      = ⟨#[0x38, 0x1f, 0xd1, 0x90]⟩ := by
  have hsig : Stele.transitionSigStr Caller.runTransition = "run(address,uint256)" := by
    simp [Stele.transitionSigStr, ABI.printSignature, transitionSignature,
      Caller.runTransition, Caller.addr, Caller.uint256, ABI.abiToSigStr,
      ABI.elemToSigStr, ABI.intTypeToSigStr,
      show Nat.repr 256 = "256" by decide +kernel]
    decide +kernel
  rw [hsig]
  decide +kernel
