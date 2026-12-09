import Benchmarks.Dss.Cat.ConstructorSource
import Benchmarks.Dss.Cat.ConstructorTraceReturn
import Stele.Refine

/-!
# MakerDAO/Sky DSS Cat constructor correctness

The Cat constructor stores three slots — `wards[sender] = 1`, `vat = vat_` (address slot 3),
`live = 1` (scalar slot 2) — matching the optimized creation bytecode's store order.  The EVM trace
lives in `ConstructorTrace*`, the Stele source semantics in `ConstructorSource`, and this file
assembles the two through equal account maps.
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace Benchmarks.Dss.Cat

set_option maxRecDepth 2000000

set_option maxHeartbeats 1000000 in
theorem catConstructorCorrect :
    typedConstructorRefinement config catCreationBytecode contract (fun _ => catBytecode) := by
  intro σ σ₀ g A I args deployedInitcode
    hdeploy hcode _hcalldata hperm hexists
  obtain ⟨acc, hown⟩ := Option.ne_none_iff_exists'.1 hexists
  rcases catCtorDeployment_shape hdeploy with ⟨vat, hargs, hdeployed⟩
  subst args
  have hcodeCtor : I.code = catCtorCode vat := by
    rw [hcode, hdeployed]
  by_cases hwv : I.weiValue = ⟨0⟩
  · have hrd := catInitcodeSuccess
      (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
      (g := Sat256.ofUInt256 g) vat hcodeCtor hperm hwv
    rcases hrd with hOOG | ⟨s, hX, hacc⟩
    · exact typedConstructorRefinementFor.outOfGas
        (Xi_error_of_X (g := g) (by
          rw [← hcodeCtor] at hOOG
          simpa [Sat256.ofUInt256] using hOOG))
    · let σWards := sstoreAccountMap I.codeOwner σ (catCtorCallerWardsSlot I) ⟨1⟩
      let σVat := sstoreAccountMap I.codeOwner σWards ⟨3⟩ (catCtorVatStored σWards I vat)
      let σLive := sstoreAccountMap I.codeOwner σVat ⟨2⟩ ⟨1⟩
      have hsuccess := Xi_success_of_X (g := g) (by
        rw [← hcodeCtor] at hX
        simpa [Sat256.ofUInt256] using hX)
      have hσ' : s.accountMap = σLive := by
        simpa [σWards, σVat, σLive] using hacc
      rw [hσ'] at hsuccess
      have hslot : wardsSlot (.address I.source) = catCtorCallerWardsSlot I :=
        catCtorCallerWardsSlot_eq I
      have hMapWards :
          σWards = σ.insert I.codeOwner { acc with storage := catCtorWardsSlots acc.storage I } := by
        dsimp only [σWards]
        rw [sstoreAccountMap_of_get? hown, catCtorWardsSlots, hslot]
      have hMapVat :
          σVat = σ.insert I.codeOwner { acc with storage := catCtorVatSlots acc.storage I vat } := by
        dsimp only [σVat, catCtorVatStored]
        rw [hMapWards, solcSlotWord_insert_storage, sstoreAccountMap_insert_storage]
        rfl
      have hMapLive :
          ((initState σ σ₀ (Sat256.ofUInt256 g) A I).setStorage
            (catCtorSlots acc.storage I vat)).accountMap = σLive := by
        rw [setStorage_initState_accountMap hown]
        dsimp only [σLive]
        rw [hMapVat, sstoreAccountMap_insert_storage]
        rfl
      refine typedConstructorRefinementFor.execution hsuccess
        (catSteleCtorExecSuccess (hperm := hperm)
          (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g) hown vat hwv)
        ?_
      exact ctorResultEquiv.success rfl rfl hMapLive.symm rfl
  · have hrd := catInitcodeNonpayableRevert
      (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
      (g := Sat256.ofUInt256 g) vat hcodeCtor hwv
    rcases hrd.xiResult hcodeCtor with hOOG | ⟨g', out, hRev⟩
    · exact typedConstructorRefinementFor.outOfGas (by simpa [Sat256.ofUInt256] using hOOG)
    · refine typedConstructorRefinementFor.execution (by simpa [Sat256.ofUInt256] using hRev)
        (catSteleCtorExecReverts_nonpayable
          (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
          (g := g) vat hwv)
        ?_
      exact ctorResultEquiv.revert rfl rfl

end Benchmarks.Dss.Cat
