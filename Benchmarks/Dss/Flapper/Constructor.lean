import Benchmarks.Dss.Flapper.ConstructorSource
import Benchmarks.Dss.Flapper.ConstructorTrace
import Stele.Refine

/-!
# MakerDAO/Sky DSS Flapper constructor correctness
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace Benchmarks.Dss.Flapper

set_option maxRecDepth 2000000

private theorem flapperCtorDefaultsSlot5Word_eq_source (old : UInt256) :
    flapperCtorDefaultsSlot5Word old =
      setUint48Offset6Word (setUint48Offset0Word old flapperCtorTtlWord)
        flapperCtorTauWord := by
  rw [flapperCtorDefaultsSlot5Word, setUint48Offset0Word, setUint48Offset6Word]
  rw [show UInt256.land flapperCtorTtlWord uint48Mask = flapperCtorTtlWord
    by native_decide]
  rw [show UInt256.land flapperCtorTauWord uint48Mask = flapperCtorTauWord
    by native_decide]
  rw [show UInt256.mul flapperCtorTauWord (UInt256.ofNat (2 ^ 48)) =
      UInt256.shiftLeft flapperCtorTauWord ⟨48⟩ by native_decide]
  rw [show uint48Offset6Mask = UInt256.shiftLeft uint48Mask ⟨48⟩
    by native_decide]
  rw [u256_land_comm (UInt256.lnot (UInt256.shiftLeft uint48Mask ⟨48⟩))
    (UInt256.lor (UInt256.land old (UInt256.lnot uint48Mask)) flapperCtorTtlWord)]
  rw [u256_lor_comm]

private theorem flapperCtorSteleAccountMap
    {σ σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv} {g : Sat256}
    (vat gem : AccountAddress) :
    (flapperCtorAfterLiveState
      (flapperCtorAfterGemState
        (flapperCtorAfterVatState
          (flapperCtorAfterWardsState
            (flapperCtorAfterKicksState
              (flapperCtorAfterTauState
                (flapperCtorAfterTtlState
                  (flapperCtorAfterBegState (initState σ σ₀ g A I))))))
          vat)
        gem)).accountMap =
      flapperCtorFinalMap (flapperCtorAfterKicksMap σ I) I vat gem := by
  let evm0 := initState σ σ₀ g A I
  let evm1 := flapperCtorAfterBegState evm0
  let evm2 := flapperCtorAfterTtlState evm1
  let evm3 := flapperCtorAfterTauState evm2
  let evm4 := flapperCtorAfterKicksState evm3
  let evm5 := flapperCtorAfterWardsState evm4
  let evm6 := flapperCtorAfterVatState evm5 vat
  let evm7 := flapperCtorAfterGemState evm6 gem
  let evm8 := flapperCtorAfterLiveState evm7
  have hE1 : evm1.executionEnv = I := by
    simp [evm1, evm0, flapperCtorAfterBegState, initState]
  have hE2 : evm2.executionEnv = I := by simpa [evm2, flapperCtorAfterTtlState] using hE1
  have hE3 : evm3.executionEnv = I := by simpa [evm3, flapperCtorAfterTauState] using hE2
  have hE4 : evm4.executionEnv = I := by simpa [evm4, flapperCtorAfterKicksState] using hE3
  have hE5 : evm5.executionEnv = I := by simpa [evm5, flapperCtorAfterWardsState] using hE4
  have hE6 : evm6.executionEnv = I := by simpa [evm6, flapperCtorAfterVatState] using hE5
  have hE7 : evm7.executionEnv = I := by simpa [evm7, flapperCtorAfterGemState] using hE6
  have h1 : evm1.accountMap = flapperCtorAfterBegMap σ I := by
    rw [flapperCtorAfterBegState_accountMap]
    rfl
  have hPacked : evm3.accountMap = flapperCtorAfterPackedDefaultsMap σ I := by
    have h2 : evm2.accountMap =
        sstoreAccountMap I.codeOwner (flapperCtorAfterBegMap σ I) ⟨5⟩
          (setUint48Offset0Word (solcSlotWord (flapperCtorAfterBegMap σ I) I ⟨5⟩)
            flapperCtorTtlWord) := by
      rw [flapperCtorAfterTtlState_accountMap, hE1, h1]
    have h3 : evm3.accountMap =
        sstoreAccountMap I.codeOwner evm2.accountMap ⟨5⟩
          (setUint48Offset6Word (solcSlotWord evm2.accountMap I ⟨5⟩) flapperCtorTauWord) := by
      rw [flapperCtorAfterTauState_accountMap, hE2]
    cases hacc : (flapperCtorAfterBegMap σ I).get? I.codeOwner with
    | none =>
        have h2' : evm2.accountMap = flapperCtorAfterBegMap σ I := by
          rw [h2, sstoreAccountMap_absent_same hacc]
        rw [h3, h2', sstoreAccountMap_absent_same hacc]
        simp only [flapperCtorAfterPackedDefaultsMap, sstoreAccountMap_absent_same hacc]
    | some acc =>
        let s1 := SlotMap.store acc.storage ⟨5⟩
          (setUint48Offset0Word (SlotMap.load acc.storage ⟨5⟩) flapperCtorTtlWord)
        have e2 : evm2.accountMap =
            (flapperCtorAfterBegMap σ I).insert I.codeOwner { acc with storage := s1 } := by
          rw [h2, sstoreAccountMap_of_get? hacc, solcSlotWord_of_get? hacc]
        rw [h3, e2, sstoreAccountMap_insert_storage, solcSlotWord_insert_storage,
          SlotMap.load_store_self, SlotMap.store_store_self]
        simp only [flapperCtorAfterPackedDefaultsMap]
        rw [sstoreAccountMap_of_get? hacc, solcSlotWord_of_get? hacc,
          flapperCtorDefaultsSlot5Word_eq_source]
  have h4 : evm4.accountMap = flapperCtorAfterKicksMap σ I := by
    rw [flapperCtorAfterKicksState_accountMap, hE3, hPacked]
  have h5 : evm5.accountMap = flapperCtorAfterWardsMap (flapperCtorAfterKicksMap σ I) I := by
    rw [flapperCtorAfterWardsState_accountMap, hE4, h4]
    simp only [flapperCtorAfterWardsMap, flapperCtorCallerWardsSlot_eq]
  have h6 : evm6.accountMap =
      flapperCtorAfterVatMap (flapperCtorAfterKicksMap σ I) I vat := by
    rw [flapperCtorAfterVatState_accountMap, hE5, h5]
  have h7 : evm7.accountMap =
      flapperCtorAfterGemMap (flapperCtorAfterKicksMap σ I) I vat gem := by
    rw [flapperCtorAfterGemState_accountMap, hE6, h6]
  show evm8.accountMap = _
  rw [flapperCtorAfterLiveState_accountMap, hE7, h7]

set_option maxHeartbeats 2000000 in
theorem flapperConstructorCorrect :
    typedConstructorRefinement config flapperCreationBytecode contract (fun _ => flapperBytecode) := by
  intro σ σ₀ g A I args deployedInitcode
    hdeploy hcode _hcalldata hperm _hacc
  rcases flapperCtorDeployment_shape hdeploy with ⟨vat, gem, hargs, hdeployed⟩
  subst args
  have hcodeCtor : I.code = flapperCtorCode vat gem := by
    rw [hcode, hdeployed]
  by_cases hwv : I.weiValue = ⟨0⟩
  · have hrd := flapperInitcodeSuccess
      (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
      (g := Sat256.ofUInt256 g) vat gem hcodeCtor hperm hwv
    rcases hrd with hOOG | ⟨s, hX, hacc⟩
    · exact typedConstructorRefinementFor.outOfGas
        (Xi_error_of_X (g := g) (by
          rw [← hcodeCtor] at hOOG
          simpa [Sat256.ofUInt256] using hOOG))
    · have hsuccess := Xi_success_of_X (g := g) (by
        rw [← hcodeCtor] at hX
        simpa [Sat256.ofUInt256] using hX)
      have hσ' : s.accountMap =
          flapperCtorFinalMap (flapperCtorAfterKicksMap σ I) I vat gem := hacc
      rw [hσ'] at hsuccess
      let evm0s :=
        initState σ σ₀ (Sat256.ofUInt256 g) A I
      let evm1s := flapperCtorAfterBegState evm0s
      let evm2s := flapperCtorAfterTtlState evm1s
      let evm3s := flapperCtorAfterTauState evm2s
      let evm4s := flapperCtorAfterKicksState evm3s
      let evm5s := flapperCtorAfterWardsState evm4s
      let evm6s := flapperCtorAfterVatState evm5s vat
      let evm7s := flapperCtorAfterGemState evm6s gem
      let evm8s := flapperCtorAfterLiveState evm7s
      have hMapFinal :
          flapperCtorFinalMap (flapperCtorAfterKicksMap σ I) I vat gem =
            evm8s.accountMap :=
        (flapperCtorSteleAccountMap (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
          (g := Sat256.ofUInt256 g) vat gem).symm
      refine typedConstructorRefinementFor.execution hsuccess
        (by
          simpa [evm0s, evm1s, evm2s, evm3s, evm4s, evm5s, evm6s, evm7s, evm8s,
            -setStorage_setStorage] using
            flapperSteleCtorExecSuccess (hperm := hperm)
              (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
              (g := g) vat gem hwv)
        ?_
      exact ctorResultEquiv.success rfl rfl hMapFinal rfl
  · have hrd := flapperInitcodeNonpayableRevert
      (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
      (g := Sat256.ofUInt256 g) vat gem hcodeCtor hperm hwv
    rcases hrd.xiResult hcodeCtor with hOOG | ⟨g', out, hRev⟩
    · exact typedConstructorRefinementFor.outOfGas (by simpa [Sat256.ofUInt256] using hOOG)
    · refine typedConstructorRefinementFor.execution (by simpa [Sat256.ofUInt256] using hRev)
        (flapperSteleCtorExecReverts_nonpayable
          (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
          (g := g) vat gem hwv)
        ?_
      exact ctorResultEquiv.revert rfl rfl

end Benchmarks.Dss.Flapper
