import Benchmarks.Dss.Flopper.ConstructorSource
import Benchmarks.Dss.Flopper.ConstructorTrace
import Stele.Refine

/-!
# MakerDAO/Sky DSS Flopper constructor correctness
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace Benchmarks.Dss.Flopper

set_option maxRecDepth 2000000

private theorem flopperCtorDefaultsSlot6Word_eq_source (old : UInt256) :
    flopperCtorDefaultsSlot6Word old =
      setUint48Offset6Word (setUint48Offset0Word old flopperCtorTtlWord)
        flopperCtorTauWord := by
  rw [flopperCtorDefaultsSlot6Word, setUint48Offset0Word, setUint48Offset6Word]
  rw [show UInt256.land flopperCtorTtlWord uint48Mask = flopperCtorTtlWord
    by native_decide]
  rw [show UInt256.land flopperCtorTauWord uint48Mask = flopperCtorTauWord
    by native_decide]
  rw [show UInt256.mul flopperCtorTauWord (UInt256.ofNat (2 ^ 48)) =
      UInt256.shiftLeft flopperCtorTauWord ⟨48⟩ by native_decide]
  rw [show uint48Offset6Mask = UInt256.shiftLeft uint48Mask ⟨48⟩
    by native_decide]
  rw [u256_land_comm (UInt256.lnot (UInt256.shiftLeft uint48Mask ⟨48⟩))
    (UInt256.lor (UInt256.land old (UInt256.lnot uint48Mask)) flopperCtorTtlWord)]
  rw [u256_lor_comm]

set_option maxHeartbeats 2000000 in
private theorem flopperCtorStateEquiv
    {σ σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv} {g : Sat256}
    (vat gem : AccountAddress) :
    let evm0e := initState σ σ₀ g A I
    let evm0s := initState σ σ₀ g A I
    let evm1e := flopperCtorAfterBegState evm0e
    let evm1s := flopperCtorAfterBegState evm0s
    let evm2e := flopperCtorAfterPadState evm1e
    let evm2s := flopperCtorAfterPadState evm1s
    let evm4e := evm2e.setStorage
      (evm2e.storage.store ⟨6⟩
        (flopperCtorDefaultsSlot6Word (evm2e.storage.load ⟨6⟩)))
    let evm3s := flopperCtorAfterTtlState evm2s
    let evm4s := flopperCtorAfterTauState evm3s
    let evm5e := flopperCtorAfterKicksState evm4e
    let evm5s := flopperCtorAfterKicksState evm4s
    let evm6e := flopperCtorAfterWardsState evm5e
    let evm6s := flopperCtorAfterWardsState evm5s
    let evm7e := flopperCtorAfterVatState evm6e vat
    let evm7s := flopperCtorAfterVatState evm6s vat
    let evm8e := flopperCtorAfterGemState evm7e gem
    let evm8s := flopperCtorAfterGemState evm7s gem
    let evm9e := flopperCtorAfterLiveState evm8e
    let evm9s := flopperCtorAfterLiveState evm8s
    EVMStateEquiv evm9e evm9s := by
  intro evm0e evm0s evm1e evm1s evm2e evm2s evm4e evm3s evm4s evm5e evm5s
    evm6e evm6s evm7e evm7s evm8e evm8s evm9e evm9s
  have h0 : EVMStateEquiv evm0e evm0s := by
    simpa [evm0e, evm0s] using EVMStateEquiv.initState (g := g) rfl
  have h1 : EVMStateEquiv evm1e evm1s := h0.setStorage_slot ⟨4⟩ flopperCtorBegWord
  have h2 : EVMStateEquiv evm2e evm2s := h1.setStorage_slot ⟨5⟩ flopperCtorPadWord
  let packedS :=
    flopperCtorDefaultsSlot6Word (evm2s.storage.load ⟨6⟩)
  let evm4sPacked :=
    evm2s.setStorage (evm2s.storage.store ⟨6⟩ packedS)
  have hPacked : EVMStateEquiv evm4e evm4sPacked :=
    h2.setStorage_slot_of_eq ⟨6⟩ (congrArg flopperCtorDefaultsSlot6Word (h2.slotLoad ⟨6⟩))
  have hPackedActual : evm4s = evm4sPacked := by
    cases hacc : evm2s.accountMap.get? evm2s.executionEnv.codeOwner with
    | none =>
        simp only [evm4s, evm3s, evm4sPacked, flopperCtorAfterTauState,
          flopperCtorAfterTtlState, setStorage_of_get?_none hacc]
    | some acc =>
        have hex : CodeOwnerExists evm2s := by
          show _ ≠ none
          rw [hacc]
          exact Option.some_ne_none _
        simp only [evm4s, evm3s, evm4sPacked, packedS, flopperCtorAfterTauState,
          flopperCtorAfterTtlState, storage_setStorage hex, setStorage_setStorage,
          SlotMap.load_store_self, SlotMap.store_store_self,
          flopperCtorDefaultsSlot6Word_eq_source]
  have h3 : EVMStateEquiv evm4e evm4s := by
    rw [hPackedActual]
    exact hPacked
  have h4 : EVMStateEquiv evm5e evm5s := h3.setStorage_slot ⟨7⟩ ⟨0⟩
  have h5 : EVMStateEquiv evm6e evm6s := by
    have hslot : wardsSlot (.address evm5e.executionEnv.source) =
        wardsSlot (.address evm5s.executionEnv.source) := by
      rw [h4.executionEnv]
    show EVMStateEquiv
      (evm5e.setStorage (evm5e.storage.store
        (wardsSlot (.address evm5e.executionEnv.source)) ⟨1⟩))
      (evm5s.setStorage (evm5s.storage.store
        (wardsSlot (.address evm5s.executionEnv.source)) ⟨1⟩))
    rw [← hslot]
    exact h4.setStorage_slot _ ⟨1⟩
  have h6 : EVMStateEquiv evm7e evm7s :=
    h5.setStorage_slot_of_eq ⟨2⟩
      (congrArg (fun old => setAddressOffset0Word old (EVM.word vat.val)) (h5.slotLoad ⟨2⟩))
  have h7 : EVMStateEquiv evm8e evm8s :=
    h6.setStorage_slot_of_eq ⟨3⟩
      (congrArg (fun old => setAddressOffset0Word old (EVM.word gem.val)) (h6.slotLoad ⟨3⟩))
  have h8 : EVMStateEquiv evm9e evm9s := h7.setStorage_slot ⟨8⟩ ⟨1⟩
  exact h8

set_option maxHeartbeats 2000000 in
theorem flopperConstructorCorrect :
    typedConstructorRefinement config flopperCreationBytecode contract (fun _ => flopperBytecode) := by
  intro σ σ₀ g A I args deployedInitcode
    hdeploy hcode _hcalldata hperm _hacc
  rcases flopperCtorDeployment_shape hdeploy with ⟨vat, gem, hargs, hdeployed⟩
  subst args
  have hcodeCtor : I.code = flopperCtorCode vat gem := by
    rw [hcode, hdeployed]
  by_cases hwv : I.weiValue = ⟨0⟩
  · have hrd := flopperInitcodeSuccess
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
      rw [hacc] at hsuccess
      let evm0s :=
        initState σ σ₀ (Sat256.ofUInt256 g) A I
      let evm1s := flopperCtorAfterBegState evm0s
      let evm2s := flopperCtorAfterPadState evm1s
      let evm3s := flopperCtorAfterTtlState evm2s
      let evm4s := flopperCtorAfterTauState evm3s
      let evm5s := flopperCtorAfterKicksState evm4s
      let evm6s := flopperCtorAfterWardsState evm5s
      let evm7s := flopperCtorAfterVatState evm6s vat
      let evm8s := flopperCtorAfterGemState evm7s gem
      let evm9s := flopperCtorAfterLiveState evm8s
      let evm0e :=
        initState σ σ₀ (Sat256.ofUInt256 g) A I
      let evm1e := flopperCtorAfterBegState evm0e
      let evm2e := flopperCtorAfterPadState evm1e
      let evm4e := evm2e.setStorage
        (evm2e.storage.store ⟨6⟩
          (flopperCtorDefaultsSlot6Word (evm2e.storage.load ⟨6⟩)))
      let evm5e := flopperCtorAfterKicksState evm4e
      let evm6e := flopperCtorAfterWardsState evm5e
      let evm7e := flopperCtorAfterVatState evm6e vat
      let evm8e := flopperCtorAfterGemState evm7e gem
      let evm9e := flopperCtorAfterLiveState evm8e
      have hstate : EVMStateEquiv evm9e evm9s := by
        simpa [evm0e, evm0s, evm1e, evm1s, evm2e, evm2s, evm3s, evm4e, evm4s,
          evm5e, evm5s, evm6e, evm6s, evm7e, evm7s, evm8e, evm8s, evm9e, evm9s]
          using
            flopperCtorStateEquiv
              (σ := σ)  (σ₀ := σ₀)
              (A := A) (I := I) (g := Sat256.ofUInt256 g) vat gem
      have hslot : wardsSlot (.address I.source) = flopperCtorCallerWardsSlot I :=
        flopperCtorCallerWardsSlot_eq I
      have hAccountsFinal :
          flopperCtorFinalMap (flopperCtorAfterKicksMap σ I) I vat gem =
            evm9s.accountMap := by
        rw [← hstate.accountMap]
        simp only [evm9e, evm8e, evm7e, evm6e, evm5e, evm4e, evm2e, evm1e, evm0e,
          flopperCtorFinalMap, flopperCtorAfterGemMap, flopperCtorAfterVatMap,
          flopperCtorAfterWardsMap, flopperCtorAfterKicksMap,
          flopperCtorAfterPackedDefaultsMap, flopperCtorAfterPadMap,
          flopperCtorAfterBegMap, flopperCtorAfterLiveState, flopperCtorAfterGemState,
          flopperCtorAfterVatState, flopperCtorAfterWardsState, flopperCtorAfterKicksState,
          flopperCtorAfterPadState, flopperCtorAfterBegState, initState,
          setStorage_storage_store_accountMap, setStorage_executionEnv,
          storage_load_eq_solcSlotWord, hslot]
      refine typedConstructorRefinementFor.execution hsuccess
        (by
          simpa only [evm0s, evm1s, evm2s, evm3s, evm4s, evm5s, evm6s, evm7s, evm8s,
            evm9s] using
            flopperSteleCtorExecSuccess (hperm := hperm)
              (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
              (g := g) vat gem hwv)
        ?_
      refine ctorResultEquiv.success rfl rfl ?_ rfl
      exact hAccountsFinal
  · have hrd := flopperInitcodeNonpayableRevert
      (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
      (g := Sat256.ofUInt256 g) vat gem hcodeCtor hperm hwv
    rcases hrd.xiResult hcodeCtor with hOOG | ⟨g', out, hRev⟩
    · exact typedConstructorRefinementFor.outOfGas (by simpa [Sat256.ofUInt256] using hOOG)
    · refine typedConstructorRefinementFor.execution (by simpa [Sat256.ofUInt256] using hRev)
        (flopperSteleCtorExecReverts_nonpayable
          (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
          (g := g) vat gem hwv)
        ?_
      exact ctorResultEquiv.revert rfl rfl

end Benchmarks.Dss.Flopper
