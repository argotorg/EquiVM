import Benchmarks.Dss.Spot.ConstructorSource
import Benchmarks.Dss.Spot.ConstructorTrace
import Stele.Refine

/-!
# MakerDAO/Sky DSS Spotter constructor correctness

The optimized creation bytecode, deployed runtime bytecode, and Stele constructor specification are
connected by the constructor-equivalence proof.
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace Benchmarks.Dss.Spot

set_option maxRecDepth 2000000

set_option maxHeartbeats 1000000 in
theorem spotConstructorCorrect :
    typedConstructorRefinement config spotCreationBytecode contract (fun _ => spotBytecode) := by
  intro σ σ₀ g A I args deployedInitcode
    hdeploy hcode _hcalldata hperm hexists
  obtain ⟨acc, hown⟩ := Option.ne_none_iff_exists'.1 hexists
  rcases spotCtorDeployment_shape hdeploy with ⟨vat, hargs, hdeployed⟩
  subst args
  have hcodeCtor : I.code = spotCtorCode vat := by
    rw [hcode, hdeployed]
  by_cases hwv : I.weiValue = ⟨0⟩
  · have hrd := spotInitcodeSuccess
      (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
      (g := Sat256.ofUInt256 g) vat hcodeCtor hperm hwv
    rcases hrd with hOOG | ⟨s, hX, hacc⟩
    · exact typedConstructorRefinementFor.outOfGas
        (Xi_error_of_X (g := g) (by
          rw [← hcodeCtor] at hOOG
          simpa [Sat256.ofUInt256] using hOOG))
    · let σWards := sstoreAccountMap I.codeOwner σ (spotCtorCallerWardsSlot I) ⟨1⟩
      let σVat := sstoreAccountMap I.codeOwner σWards ⟨2⟩ (spotCtorVatStored σWards I vat)
      let σPar := sstoreAccountMap I.codeOwner σVat ⟨3⟩ spotCtorOneWord
      let σLive := sstoreAccountMap I.codeOwner σPar ⟨4⟩ ⟨1⟩
      have hsuccess := Xi_success_of_X (g := g) (by
        rw [← hcodeCtor] at hX
        simpa [Sat256.ofUInt256] using hX)
      have hσ' : s.accountMap = σLive := by
        simpa [σWards, σVat, σPar, σLive] using hacc
      rw [hσ'] at hsuccess
      have hslot : wardsSlot (.address I.source) = spotCtorCallerWardsSlot I :=
        spotCtorCallerWardsSlot_eq I
      have hMap :
          ((initState σ σ₀ (Sat256.ofUInt256 g) A I).setStorage
            (spotCtorSlots acc.storage I vat)).accountMap = σLive := by
        rw [setStorage_initState_accountMap hown]
        dsimp only [σLive, σPar, σVat, σWards, spotCtorVatStored]
        rw [sstoreAccountMap_of_get? hown, ← hslot]
        rw [solcSlotWord_insert_storage]
        simp only [sstoreAccountMap_insert_storage]
        rfl
      refine typedConstructorRefinementFor.execution hsuccess
        (spotSteleCtorExecSuccess (hperm := hperm) (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
          (g := g) hown vat hwv)
        ?_
      exact ctorResultEquiv.success rfl rfl hMap.symm rfl
  · have hrd := spotInitcodeNonpayableRevert
      (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
      (g := Sat256.ofUInt256 g) vat hcodeCtor hwv
    rcases hrd.xiResult hcodeCtor with hOOG | ⟨g', out, hRev⟩
    · exact typedConstructorRefinementFor.outOfGas (by simpa [Sat256.ofUInt256] using hOOG)
    · refine typedConstructorRefinementFor.execution (by simpa [Sat256.ofUInt256] using hRev)
        (spotSteleCtorExecReverts_nonpayable
          (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
          (g := g) vat hwv)
        ?_
      exact ctorResultEquiv.revert rfl rfl

end Benchmarks.Dss.Spot
