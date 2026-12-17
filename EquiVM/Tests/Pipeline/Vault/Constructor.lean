import EquiVM.Tests.Pipeline.Vault.Common

/-!
# Vault constructor correctness

Creation-code equivalence: the constructor's EVM trace (argument decode, stores, runtime-code
return) against the Stele constructor body, composed from the creation summaries.
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
open Reasoning.Immutables
open EquiVM.Tests.Pipeline.Vault.Immutables

namespace EquiVM.Tests.Pipeline.Vault

theorem vaultConstructorCorrect :
    typedConstructorRefinement config vaultCreationBytecode contract (immutableLayout.deployed vaultBytecode) := by
  sorry

end EquiVM.Tests.Pipeline.Vault
