import Benchmarks.Dss.Dog.ConstructorSource
import Benchmarks.Dss.Dog.ConstructorTrace
import Stele.Refine
import Reasoning.Immutables

/-!
# MakerDAO/Sky DSS Dog constructor correctness stub

The optimized creation bytecode, deployed runtime bytecode, and Stele constructor specification are
present. The constructor-equivalence proof is intentionally left as the benchmark target.
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
open Benchmarks.Dss.Dog.Immutables
open Reasoning.Immutables (wordsOf wordsOf_of_get Layout.deployed)

namespace Benchmarks.Dss.Dog

set_option maxRecDepth 2000000

/-- Every patch site is a declared immutable. -/
theorem immutableLayout_keys :
    ∀ site ∈ immutableLayout.sites, site.2.2 ∈ contract.immutables.map (·.name) := by
  decide

/-- The runtime deployed for immutables holding `vat` is the constructor's patched template. -/
theorem dogDeployed_eq {imms : Store} {vat : AccountAddress}
    (h : imms.get? "vat" = some (.address vat)) :
    immutableLayout.deployed dogBytecode imms = dogCtorPatchedRuntime vat := by
  simp only [Layout.deployed, Reasoning.Immutables.Layout.runtime,
    Reasoning.Immutables.Layout.writes, immutableLayout, offsets, List.flatMap_cons,
    List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil,
    wordsOf_of_get h rfl, dogCtorPatchedRuntime, dogRuntimeWrites]
  rfl

theorem dogCtorFinalImms_fit (vat : AccountAddress) :
    immutablesFit contract (dogCtorFinalImms vat) := by
  intro d hd
  simp only [contract, List.mem_cons, List.not_mem_nil, or_false] at hd
  subst hd
  exact ⟨.address vat, by simp [dogCtorFinalImms], rfl⟩

set_option maxHeartbeats 1000000 in
theorem dogConstructorCorrect :
    typedConstructorRefinement config dogCreationBytecode contract
      (immutableLayout.deployed dogBytecode) := by
  intro σ σ₀ g A I args deployedInitcode hdeploy hcode _hcalldata hperm hexists
  obtain ⟨acc, hown⟩ := Option.ne_none_iff_exists'.1 hexists
  rcases dogCtorDeployment_shape hdeploy with ⟨vat, hargs, hdeployed⟩
  subst args
  have hcodeCtor : I.code = dogCtorCode vat := by
    rw [hcode, hdeployed]
  by_cases hwv : I.weiValue = ⟨0⟩
  · have hrd := dogInitcodeSuccess
      (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
      (g := Sat256.ofUInt256 g) vat hcodeCtor hperm hwv
    rcases RDretXiResultAccountMap hcodeCtor hrd with hOOG | ⟨g', A', hsuccess⟩
    · exact .outOfGas (by simpa [Sat256.ofUInt256] using hOOG)
    · let σLive := sstoreAccountMap I.codeOwner σ ⟨3⟩ ⟨1⟩
      let σWards := sstoreAccountMap I.codeOwner σLive (dogCtorCallerWardsSlot I) ⟨1⟩
      have hslot : wardsSlot (.address I.source) = dogCtorCallerWardsSlot I := by
        simpa [dogCtorCallerWardsSlot] using dogCtorCallerWardsSlot_eq I
      have hMapLive :
          σLive = σ.insert I.codeOwner { acc with storage := dogCtorLiveSlots acc.storage } := by
        dsimp only [σLive]
        rw [sstoreAccountMap_of_get? hown]
        rfl
      have hMapWards :
          ((initState σ σ₀ (Sat256.ofUInt256 g) A I).setStorage
            (dogCtorSlots acc.storage I)).accountMap = σWards := by
        rw [setStorage_initState_accountMap hown]
        dsimp only [σWards]
        rw [hMapLive, sstoreAccountMap_insert_storage, dogCtorSlots, hslot]
      refine .execution
        (by simpa [Sat256.ofUInt256, σLive, σWards] using hsuccess)
        (dogSteleCtorExecSuccess (hperm := hperm)
          (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g) hown vat hwv)
        ?_ ?_
      · refine ctorResultEquiv.success rfl rfl ?_ ?_
        · exact hMapWards.symm
        · exact (dogDeployed_eq (by simp [dogCtorFinalImms])).symm
      · exact dogCtorFinalImms_fit vat
  · have hrd := dogInitcodeNonpayableRevert
      (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
      (g := Sat256.ofUInt256 g) vat hcodeCtor hwv
    rcases hrd.xiResult hcodeCtor with hOOG | ⟨g', o, hrev⟩
    · exact .outOfGas (by simpa [Sat256.ofUInt256] using hOOG)
    · exact .execution
        (by simpa [Sat256.ofUInt256] using hrev)
        (dogSteleCtorExecReverts_nonpayable
          (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g) vat hwv)
        (ctorResultEquiv.revert rfl rfl) trivial

end Benchmarks.Dss.Dog
