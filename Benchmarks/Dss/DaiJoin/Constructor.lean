import Benchmarks.Dss.DaiJoin.ConstructorSource
import Benchmarks.Dss.DaiJoin.ConstructorTraceReturn
import Stele.Refine

/-!
# MakerDAO/Sky DSS DaiJoin constructor correctness

The optimized creation bytecode, deployed runtime bytecode, and Stele constructor specification are
connected by the constructor-equivalence proof.
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace Benchmarks.Dss.DaiJoin

set_option maxRecDepth 2000000

set_option maxHeartbeats 1000000 in
theorem daiJoinConstructorCorrect :
    typedConstructorRefinement config daiJoinCreationBytecode contract (fun _ => daiJoinBytecode) := by
  intro σ σ₀ g A I args deployedInitcode
    hdeploy hcode _hcalldata hperm hexists
  obtain ⟨acc, hown⟩ := Option.ne_none_iff_exists'.1 hexists
  rcases daiJoinCtorDeployment_shape hdeploy with ⟨vat, dai, hargs, hdeployed⟩
  subst args
  have hcodeCtor : I.code = daiJoinCtorCode vat dai := by
    rw [hcode, hdeployed]
  by_cases hwv : I.weiValue = ⟨0⟩
  · have hrd := daiJoinInitcodeSuccess
      (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
      (g := Sat256.ofUInt256 g) vat dai hcodeCtor hperm hwv
    rcases hrd with hOOG | ⟨s, hX, hacc⟩
    · exact typedConstructorRefinementFor.outOfGas
        (Xi_error_of_X (g := g) (by
          rw [← hcodeCtor] at hOOG
          simpa [Sat256.ofUInt256] using hOOG))
    · let σWards := sstoreAccountMap I.codeOwner σ (daiJoinCtorCallerWardsSlot I) ⟨1⟩
      let σLive := sstoreAccountMap I.codeOwner σWards ⟨3⟩ ⟨1⟩
      let σVat := sstoreAccountMap I.codeOwner σLive ⟨1⟩ (daiJoinCtorVatStored σLive I vat)
      let σDai := sstoreAccountMap I.codeOwner σVat ⟨2⟩ (daiJoinCtorDaiStored σVat I dai)
      have hsuccess := Xi_success_of_X (g := g) (by
        rw [← hcodeCtor] at hX
        simpa [Sat256.ofUInt256] using hX)
      have hσ' : s.accountMap = σDai := by
        simpa [σWards, σLive, σVat, σDai] using hacc
      rw [hσ'] at hsuccess
      have hslot : wardsSlot (.address I.source) = daiJoinCtorCallerWardsSlot I :=
        daiJoinCtorCallerWardsSlot_eq I
      have hMapWards :
          σWards = σ.insert I.codeOwner { acc with storage := daiJoinCtorWardsSlots acc.storage I } := by
        dsimp only [σWards]
        rw [sstoreAccountMap_of_get? hown, daiJoinCtorWardsSlots, hslot]
      have hFinalMap :
          ((initState σ σ₀ (Sat256.ofUInt256 g) A I).setStorage
            (daiJoinCtorSlots acc.storage I vat dai)).accountMap = σDai := by
        rw [setStorage_initState_accountMap hown]
        dsimp only [σDai, σVat, σLive, daiJoinCtorVatStored, daiJoinCtorDaiStored]
        rw [hMapWards]
        simp only [sstoreAccountMap_insert_storage, solcSlotWord_insert_storage,
          daiJoinCtorSlots, daiJoinCtorDaiSlots, daiJoinCtorVatSlots, daiJoinCtorLiveSlots]
      refine typedConstructorRefinementFor.execution hsuccess
        (daiJoinSteleCtorExecSuccess (hperm := hperm) (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
          (g := g) hown vat dai hwv)
        ?_
      exact ctorResultEquiv.success rfl rfl hFinalMap.symm rfl
  · have hrd := daiJoinInitcodeNonpayableRevert
      (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
      (g := Sat256.ofUInt256 g) vat dai hcodeCtor hwv
    rcases hrd.xiResult hcodeCtor with hOOG | ⟨g', out, hRev⟩
    · exact typedConstructorRefinementFor.outOfGas (by simpa [Sat256.ofUInt256] using hOOG)
    · refine typedConstructorRefinementFor.execution (by simpa [Sat256.ofUInt256] using hRev)
        (daiJoinSteleCtorExecReverts_nonpayable
          (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
          (g := g) vat dai hwv)
        ?_
      exact ctorResultEquiv.revert rfl rfl

end Benchmarks.Dss.DaiJoin
