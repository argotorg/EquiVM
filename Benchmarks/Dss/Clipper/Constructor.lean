import Benchmarks.Dss.Clipper.ConstructorSource
import Benchmarks.Dss.Clipper.ConstructorTrace
import Stele.Refine
import Reasoning.Immutables

/-!
# MakerDAO/Sky DSS Clipper constructor correctness
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
open Benchmarks.Dss.Clipper.Immutables
open Reasoning.Immutables (wordsOf wordsOf_of_get Layout.deployed)

namespace Benchmarks.Dss.Clipper

set_option maxRecDepth 2000000

set_option maxHeartbeats 3000000 in
/-- Every patch site is a declared immutable. -/
theorem immutableLayout_keys :
    ∀ site ∈ immutableLayout.sites, site.2.2 ∈ contract.immutables.map (·.name) := by
  decide

/-- The runtime deployed for immutables holding `vat` and a 32-byte `ilk` is the constructor's
    patched template. -/
theorem clipperDeployed_eq {imms : Store} {vat : AccountAddress} {ilk : List UInt8}
    (hvat : imms.get? "vat" = some (.address vat))
    (hilkv : imms.get? "ilk" = some (.fixedBytes bytes32Width ilk)) (hilk : ilk.length = 32) :
    immutableLayout.deployed clipperBytecode imms = clipperCtorPatchedRuntime vat ilk := by
  have hvatw : wordsOf imms "vat" = EVM.word vat.val := wordsOf_of_get hvat rfl
  have hilkw : wordsOf imms "ilk" = ABI.bytesToWord ilk :=
    wordsOf_of_get hilkv (by
      simp [valueToWord, bytes32Width, hilk, ABI.bytesToWord, fromByteArrayBigEndian,
        byteArray_toList_eq]
      rfl)
  simp only [Layout.deployed, Reasoning.Immutables.Layout.runtime,
    Reasoning.Immutables.Layout.writes, immutableLayout, offsets, List.flatMap_cons,
    List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.append_nil, hvatw, hilkw, clipperCtorPatchedRuntime, clipperCtorRuntimeWrites]

theorem clipperCtorFinalImms_get_vat (vat : AccountAddress) (ilk : List UInt8) :
    (clipperCtorFinalImms vat ilk).get? "vat" = some (.address vat) := by
  simp only [clipperCtorFinalImms, initialImmutables, contract, List.foldl]; grind

theorem clipperCtorFinalImms_get_ilk (vat : AccountAddress) (ilk : List UInt8) :
    (clipperCtorFinalImms vat ilk).get? "ilk" = some (.fixedBytes bytes32Width ilk) := by
  simp [clipperCtorFinalImms]

theorem clipperCtorFinalImms_fit (vat : AccountAddress) (ilk : List UInt8)
    (hilk : ilk.length = 32) : immutablesFit contract (clipperCtorFinalImms vat ilk) := by
  intro d hd
  simp only [contract, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact ⟨_, clipperCtorFinalImms_get_vat vat ilk, rfl⟩
  · exact ⟨_, clipperCtorFinalImms_get_ilk vat ilk, by simp [elemValueFits, bytes32Width, hilk]⟩

theorem clipperConstructorCorrect :
    typedConstructorRefinement config clipperCreationBytecode contract
      (immutableLayout.deployed clipperBytecode) := by
  intro σ σ₀ g A I args deployedInitcode hdeploy hcode _hcalldata hperm hexists
  obtain ⟨acc, hown⟩ := Option.ne_none_iff_exists'.1 hexists
  rcases clipperCtorDeployment_shape hdeploy with
    ⟨vat, spotter, dog, ilk, hilk, hargs, hdeployed⟩
  subst args
  have hcodeCtor : I.code = clipperCtorCode vat spotter dog ilk := by
    rw [hcode, hdeployed]
  by_cases hwv : I.weiValue = ⟨0⟩
  · have hrd := clipperInitcodeSuccess
      (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := Sat256.ofUInt256 g)
      vat spotter dog ilk hilk hcodeCtor hperm hwv
    rcases RDretXiResultAccountMap (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
      (g := Sat256.ofUInt256 g) (code := clipperCtorCode vat spotter dog ilk)
      (o := clipperCtorPatchedRuntime vat ilk) hcodeCtor hrd with hOOG | ⟨g', A', hsuccess⟩
    · exact .outOfGas
        (by simpa [Sat256.ofUInt256] using hOOG)
    · let σFinal := sstoreAccountMap I.codeOwner
        (sstoreAccountMap I.codeOwner
          (sstoreAccountMap I.codeOwner
            (sstoreAccountMap I.codeOwner
              (sstoreAccountMap I.codeOwner σ ⟨14⟩ ⟨0⟩)
              ⟨3⟩
              (setAddressOffset0Word
                (solcSlotWord (sstoreAccountMap I.codeOwner σ ⟨14⟩ ⟨0⟩) I ⟨3⟩)
                (EVM.word spotter.val)))
            ⟨1⟩
            (setAddressOffset0Word
              (solcSlotWord
                (sstoreAccountMap I.codeOwner
                  (sstoreAccountMap I.codeOwner σ ⟨14⟩ ⟨0⟩) ⟨3⟩
                  (setAddressOffset0Word
                    (solcSlotWord (sstoreAccountMap I.codeOwner σ ⟨14⟩ ⟨0⟩) I ⟨3⟩)
                    (EVM.word spotter.val))) I ⟨1⟩)
              (EVM.word dog.val)))
          ⟨5⟩ clipperCtorRayWord)
        (clipperCtorCallerWardsSlot I) ⟨1⟩
      have hMapFinal : σFinal =
          ((initState σ σ₀ (Sat256.ofUInt256 g) A I).setStorage
            (clipperCtorSlots acc.storage I spotter dog)).accountMap := by
        rw [setStorage_initState_accountMap hown]
        simp only [σFinal, sstoreAccountMap_of_get? hown, sstoreAccountMap_insert_storage,
          solcSlotWord_insert_storage, clipperCtorSlots, clipperCtorWardsSlots,
          clipperCtorBufSlots, clipperCtorDogSlots, clipperCtorSpotterSlots,
          clipperCtorStoppedSlots, ← clipperCtorCallerWardsSlot_eq]
      refine .execution
        (by simpa [Sat256.ofUInt256, σFinal] using hsuccess)
        (clipperSteleCtorExecSuccess (hperm := hperm)
          (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g) hown
          vat spotter dog ilk hilk hwv)
        ?_ ?_
      · refine ctorResultEquiv.success rfl rfl hMapFinal ?_
        exact (clipperDeployed_eq (clipperCtorFinalImms_get_vat vat ilk)
          (clipperCtorFinalImms_get_ilk vat ilk) hilk).symm
      · exact clipperCtorFinalImms_fit vat ilk hilk
  · have hrd := clipperInitcodeNonpayableRevert
      (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := Sat256.ofUInt256 g)
      vat spotter dog ilk hcodeCtor hperm hwv
    rcases RDrev.xiResult (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
      (g := Sat256.ofUInt256 g) (code := clipperCtorCode vat spotter dog ilk)
      hcodeCtor hrd with hOOG | ⟨g', out, hrev⟩
    · exact .outOfGas
        (by simpa [Sat256.ofUInt256] using hOOG)
    · exact .execution
        (by simpa [Sat256.ofUInt256] using hrev)
        (clipperSteleCtorExecReverts_nonpayable (hperm := hperm)
          (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g) hown
          vat spotter dog ilk hwv)
        (ctorResultEquiv.revert rfl rfl) trivial

end Benchmarks.Dss.Clipper
