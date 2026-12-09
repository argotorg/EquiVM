import Benchmarks.Dss.Pot.ConstructorSource
import Benchmarks.Dss.Pot.ConstructorTraceReturn
import Stele.Refine

/-!
# MakerDAO/Sky DSS Pot constructor correctness

The Pot constructor stores six slots — `wards[sender] = 1`, `vat = vat_` (slot 5), `dsr = ONE`,
`chi = ONE`, `rho = now`, `live = 1` — matching the optimized creation bytecode's store order.  The
EVM trace lives in `ConstructorTrace*`, the Stele source semantics in `ConstructorSource`, and this
file assembles the two through the account-map-equivalence chain.
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace Benchmarks.Dss.Pot

set_option maxRecDepth 2000000

set_option maxHeartbeats 1000000 in
theorem potConstructorCorrect :
    typedConstructorRefinement config potCreationBytecode contract (fun _ => potBytecode) := by
  intro σ σ₀ g A I args deployedInitcode
    hdeploy hcode _hcalldata hperm hexists
  obtain ⟨acc, hown⟩ := Option.ne_none_iff_exists'.1 hexists
  rcases potCtorDeployment_shape hdeploy with ⟨vat, hargs, hdeployed⟩
  subst args
  have hcodeCtor : I.code = potCtorCode vat := by
    rw [hcode, hdeployed]
  by_cases hwv : I.weiValue = ⟨0⟩
  · have hrd := potInitcodeSuccess
      (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
      (g := Sat256.ofUInt256 g) vat hcodeCtor hperm hwv
    rcases hrd with hOOG | ⟨s, hX, hacc⟩
    · exact typedConstructorRefinementFor.outOfGas
        (Xi_error_of_X (g := g) (by
          rw [← hcodeCtor] at hOOG
          simpa [Sat256.ofUInt256] using hOOG))
    · let σWards := sstoreAccountMap I.codeOwner σ (potCtorCallerWardsSlot I) ⟨1⟩
      let σVat := sstoreAccountMap I.codeOwner σWards ⟨5⟩ (potCtorVatStored σWards I vat)
      let σDsr := sstoreAccountMap I.codeOwner σVat ⟨3⟩ potCtorOne
      let σChi := sstoreAccountMap I.codeOwner σDsr ⟨4⟩ potCtorOne
      let σRho := sstoreAccountMap I.codeOwner σChi ⟨7⟩ (UInt256.ofNat I.header.timestamp)
      let σLive := sstoreAccountMap I.codeOwner σRho ⟨8⟩ ⟨1⟩
      have hsuccess := Xi_success_of_X (g := g) (by
        rw [← hcodeCtor] at hX
        simpa [Sat256.ofUInt256] using hX)
      have hσ' : s.accountMap = σLive := by
        simpa [σWards, σVat, σDsr, σChi, σRho, σLive] using hacc
      rw [hσ'] at hsuccess
      have hslot : wardsSlot (.address I.source) = potCtorCallerWardsSlot I :=
        potCtorCallerWardsSlot_eq I
      have hMap :
          ((initState σ σ₀ (Sat256.ofUInt256 g) A I).setStorage
            (potCtorSlots acc.storage I vat)).accountMap = σLive := by
        rw [setStorage_initState_accountMap hown]
        dsimp only [σLive, σRho, σChi, σDsr, σVat, σWards, potCtorVatStored]
        rw [sstoreAccountMap_of_get? hown, ← hslot]
        rw [solcSlotWord_insert_storage]
        simp only [sstoreAccountMap_insert_storage]
        rfl
      refine typedConstructorRefinementFor.execution hsuccess
        (potSteleCtorExecSuccess (hperm := hperm) (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
          (g := g) hown vat hwv)
        ?_
      exact ctorResultEquiv.success rfl rfl hMap.symm rfl
  · have hrd := potInitcodeNonpayableRevert
      (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
      (g := Sat256.ofUInt256 g) vat hcodeCtor hwv
    rcases hrd.xiResult hcodeCtor with hOOG | ⟨g', out, hRev⟩
    · exact typedConstructorRefinementFor.outOfGas (by simpa [Sat256.ofUInt256] using hOOG)
    · refine typedConstructorRefinementFor.execution (by simpa [Sat256.ofUInt256] using hRev)
        (potSteleCtorExecReverts_nonpayable
          (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
          (g := g) vat hwv)
        ?_
      exact ctorResultEquiv.revert rfl rfl

end Benchmarks.Dss.Pot
