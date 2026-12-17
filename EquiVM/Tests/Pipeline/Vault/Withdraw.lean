import EquiVM.Tests.Pipeline.Vault.Dispatch

variable {fork : Ethereum.Fork}

/-!
# Vault `withdraw(uint256)`

Per-function proof: calldata decode facts, the EVM trace from the dispatcher arm through the
body, the Stele body evaluation, and the `…Body` theorem `Correct.lean` consumes.
Dispatcher arm entry: pc 293; reach lemma `vaultReachWithdrawBody`.
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
open Reasoning.Immutables
open EquiVM.Tests.Pipeline.Vault.Immutables

namespace EquiVM.Tests.Pipeline.Vault

set_option maxRecDepth 2000000

/-- `withdraw(uint256)`: the theorem `Correct.lean` routes selector 5 to. -/
theorem vaultWithdrawBody {σ A I} {g : UInt256} (v : VaultImmutables)
    (hcode : I.code = deployedRuntime v) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I (vaultSelBytes 5)) :
    runtimeRefinementFor fork config contract σ g A I (immStore v) := by
  have hsz : 4 ≤ I.calldata.size := calldata_size_ge_of_selIs I (vaultSelBytes 5) rfl hsel
  sorry

end EquiVM.Tests.Pipeline.Vault
