import Benchmarks.Dss.Jug.ConstructorSource
import Benchmarks.Dss.Jug.ConstructorTrace
import Stele.Refine

/-!
# MakerDAO/Sky DSS Jug constructor correctness
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace Benchmarks.Dss.Jug

set_option maxRecDepth 2000000

set_option maxHeartbeats 1000000 in
theorem jugConstructorCorrect :
    typedConstructorRefinement config jugCreationBytecode contract (fun _ => jugBytecode) := by
  intro σ σ₀ g A I args deployedInitcode hdeploy hcode _hcalldata hperm hexists
  obtain ⟨acc, hown⟩ := Option.ne_none_iff_exists'.1 hexists
  rcases jugCtorDeployment_shape hdeploy with ⟨vat, hargs, hdeployed⟩
  subst args
  have hcodeCtor : I.code = jugCtorCode vat := by
    rw [hcode, hdeployed]
  by_cases hwv : I.weiValue = ⟨0⟩
  · have hrd := jugInitcodeSuccess (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
      (g := Sat256.ofUInt256 g) vat hcodeCtor hperm hwv
    rcases hrd with hOOG | ⟨s, hX, hacc⟩
    · exact typedConstructorRefinementFor.outOfGas
        (Xi_error_of_X (g := g) (by
          rw [← hcodeCtor] at hOOG
          simpa [Sat256.ofUInt256] using hOOG))
    · let σWards := sstoreAccountMap I.codeOwner σ (jugCtorCallerWardsSlot I) ⟨1⟩
      let σVat := sstoreAccountMap I.codeOwner σWards ⟨2⟩ (jugCtorVatStored σWards I vat)
      have hsuccess := Xi_success_of_X (g := g) (by
        rw [← hcodeCtor] at hX
        simpa [Sat256.ofUInt256] using hX)
      have hσ' : s.accountMap = σVat := by
        simpa [σWards, σVat] using hacc
      rw [hσ'] at hsuccess
      have hslot : wardsSlot (.address I.source) = jugCtorCallerWardsSlot I :=
        jugCtorCallerWardsSlot_eq I
      have hMapWards :
          σWards = σ.insert I.codeOwner { acc with storage := jugCtorWardsSlots acc.storage I } := by
        dsimp only [σWards]
        rw [sstoreAccountMap_of_get? hown, jugCtorWardsSlots, hslot]
      have hMapVat :
          (Stele.EVM.setStorage (initState σ σ₀ (Sat256.ofUInt256 g) A I)
            (jugCtorSlots acc.storage I vat)).accountMap = σVat := by
        rw [setStorage_initState_accountMap hown]
        dsimp only [σVat, jugCtorVatStored]
        rw [hMapWards, solcSlotWord_insert_storage, sstoreAccountMap_insert_storage]
        rfl
      refine typedConstructorRefinementFor.execution hsuccess
        (jugSteleCtorExecSuccess (hperm := hperm) (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
          (g := g) hown vat hwv)
        ?_
      exact ctorResultEquiv.success rfl rfl hMapVat.symm rfl
  · have hrd := jugInitcodeNonpayableRevert (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
      (g := Sat256.ofUInt256 g) vat hcodeCtor hwv
    rcases hrd.xiResult hcodeCtor with hOOG | ⟨g', out, hRev⟩
    · exact typedConstructorRefinementFor.outOfGas (by simpa [Sat256.ofUInt256] using hOOG)
    · refine typedConstructorRefinementFor.execution (by simpa [Sat256.ofUInt256] using hRev)
        (jugSteleCtorExecReverts_nonpayable (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
          (g := g) vat hwv)
        ?_
      exact ctorResultEquiv.revert rfl rfl

end Benchmarks.Dss.Jug
