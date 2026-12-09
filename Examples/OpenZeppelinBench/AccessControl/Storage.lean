import Reasoning.ABIViews
import Examples.OpenZeppelinBench.AccessControl.Common
import Reasoning.Storage

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace OpenZeppelinBench.AccessControl

/-!
# AccessControl benchmark storage helpers

Helpers for the `_roles` nested mapping layout and full-slot/low-byte storage load-store facts.
-/


theorem accessControlStorageLocLoad_bytes32 (evm : EVM.State) (slot : UInt256) :
    storageLocLoad evm.storage (bytes32Loc slot)
      = .fixedBytes ⟨31, by decide⟩
          (EVM.Word.toBytesBE (evm.storage.load slot)) := by
  exact storageLocLoad_bytes32 evm.storage slot

theorem initState_executionEnv_eq (σ σ₀ : AccountMap) (g : Sat256) (A : Substate)
    (I : ExecutionEnv) : (initState σ σ₀ g A I).executionEnv = I := rfl

end OpenZeppelinBench.AccessControl
