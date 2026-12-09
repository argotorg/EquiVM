import Benchmarks.Safe.V3_77901a5.Bytecode
import Benchmarks.Safe.V3_77901a5.ConstructorTrace
import Stele.Refine

/-!
# Safe constructor correctness stub

The optimized creation bytecode, deployed runtime bytecode, and Stele constructor specification are
present. The constructor-equivalence proof is intentionally left as the benchmark target.
-/

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace Benchmarks.Safe.V3_77901a5

theorem safeConstructorBodyCore :
    typedConstructorRefinement config safeCreationBytecode contract (fun _ ↦ safeBytecode) := by
  intro σ σ₀ g A I args deployedInitcode hdeploy hcode _hcalldata hperm _hacc
  have hlen := emptyCtorDeployment_args_length (cfg := config) (contract := contract)
    rfl rfl hdeploy
  have hdeployed := emptyCtorDeployment_eq_initcode (cfg := config) (contract := contract)
    rfl rfl hdeploy
  have hargs : args = [] := List.eq_nil_of_length_eq_zero hlen
  subst args
  rw [hdeployed] at hcode
  by_cases hv : I.weiValue = ⟨0⟩
  · have hr := safeConstructorTrace (σ := σ) (σ₀ := σ₀) (A := A)
      (g := Sat256.ofUInt256 g) hcode hv hperm
    exact hr.constructorRefinementEmptyParams hcode rfl
      (safeConstructorSource (hperm := by assumption) _ hv) (setStorage_storage_store_accountMap
        (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨4⟩ ⟨1⟩).symm
  · have hr := safeConstructorTraceRevert (σ := σ) (σ₀ := σ₀) (A := A)
      (g := Sat256.ofUInt256 g) hcode hv
    exact hr.constructorRefinementEmptyParams hcode rfl (safeConstructorSourceRevert _ hv)

theorem safeConstructorCorrect :
    typedConstructorRefinement config safeCreationBytecode contract (fun _ ↦ safeBytecode) :=
  safeConstructorBodyCore

end Benchmarks.Safe.V3_77901a5
