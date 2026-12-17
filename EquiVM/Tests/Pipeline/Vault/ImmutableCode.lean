import EquiVM.Tests.Pipeline.Vault.Immutables
import Reasoning.Immutables

/-!
The patch sites of the deployed runtime template, keyed by Stele immutable name.  Generated
summaries quantify the words written at these sites; `Reasoning.Immutables.wordsOf` supplies them
from a Stele immutables store.
-/

open Reasoning.Immutables
open EquiVM.Tests.Pipeline.Vault.Immutables

namespace EquiVM.Tests.Pipeline.Vault

/-- Patch sites in the deployed runtime template. -/
def immutableLayout : Layout :=
  ⟨immutableReferences.flatMap (fun (name, sites) =>
    sites.map (fun offset => (offset, 32, name)))⟩

end EquiVM.Tests.Pipeline.Vault
