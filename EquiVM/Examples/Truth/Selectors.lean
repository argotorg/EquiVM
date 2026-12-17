import EquiVM.Examples.Truth.Spec
import Stele.Semantics
import Ethereum.Semantics

/-! Selector facts (keccak of each function signature). -/

open Stele Ethereum Ethereum.EVM

/-! ## Selector and jump-destination facts -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- The 4-byte function selector of `truth()` is `0x9e9f51d2` (keccak of `"truth()"`). -/
theorem truthSelectorBytes :
    (KEC (String.toByteArray (Stele.transitionSigStr truthTransition))).extract 0 4
      = ⟨#[0x9e, 0x9f, 0x51, 0xd2]⟩ := by
  decide +kernel
