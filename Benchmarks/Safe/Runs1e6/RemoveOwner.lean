import Benchmarks.Safe.Runs1e6.Dispatch
import Benchmarks.Safe.Runs1e6.AddressAddressWordDecoder
import Benchmarks.Safe.Runs1e6.RemoveOwnerTrace
import Benchmarks.Safe.Runs1e6.Blocks.Runtime_006
import Benchmarks.Safe.Runs1e6.Blocks.Runtime_013
import Benchmarks.Safe.Runs1e6.Blocks.Runtime_019
import Benchmarks.Safe.Runs1e6.Blocks.Runtime_028
import Benchmarks.Safe.Runs1e6.Blocks.Runtime_029

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
open Benchmarks.Safe.Runs1e6.RuntimeBlocks

namespace Benchmarks.Safe.Runs1e6

set_option maxRecDepth 100000

variable {σ σ₀ : AccountMap} {g : UInt256} {A : Substate} {I : ExecutionEnv}

theorem safeRemoveownerBodyCore
    (hcode : I.code = safeBytecode)
    (hsize : I.calldata.size < UInt256.size)
    (hdispatch : selectorDispatchMsg contract I.calldata = some removeownerTransition)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor config contract σ σ₀ g A I := by
  obtain ⟨acc, hacc⟩ := Option.ne_none_iff_exists'.1 hexists
  have hex := codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hself := setStorage_initState_self (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  obtain ⟨hlong, hword⟩ := selectorDispatchFacts 0xf8 0xdc 0x5d 0xd9 ⟨0xf8dc5dd9⟩
    hdispatch removeownerSelectorBytes (by decide)
  obtain ⟨k, C, h1657⟩ := safeReachEntry (σ := σ) (σ₀ := σ₀) (A := A)
    (g := Sat256.ofUInt256 g) ⟨0xf8dc5dd9⟩ 2 ⟨1657⟩ hcode hsize hlong hword
    (by native_decide)
  by_cases hvalue : I.weiValue = ⟨0⟩
  · have h1668 := safeRuntime_block_1657_taken (by simp)
      (by rw [hvalue]; decide) (by jump_dest) h1657
    have h11079 := safeRuntime_block_1668 (by simp) (by jump_dest) h1668
    by_cases hbig : I.calldata.size < 2 ^ 255 + 4
    · by_cases hlen : 100 ≤ I.calldata.size
      · have hcheck := solcCalldataStaticLenCheckOk (words := 3) hlen hbig hsize
        by_cases hp : (calldataWord I.calldata 4).toNat < EVM.addressModulus
        · by_cases hc : (calldataWord I.calldata 36).toNat < EVM.addressModulus
          · obtain ⟨_, _, h1683⟩ := safeDecodeAddressAddressWord h11079 (by simp)
              hcheck hp hc (by jump_dest)
            have h6566 := safeRuntime_block_1683 (by simp) (by jump_dest) h1683
            have h6757 := safeRuntime_block_7967 (by simp) (by jump_dest) h6566
            have hdec : config.externalABI.decodeCalldata?
                (removeownerTransition.params.map Param.name)
                (transitionSignature removeownerTransition).paramTypes I.calldata =
                some (removeOwnerArgs (calldataWord I.calldata 4) (calldataWord I.calldata 36)
                  (calldataWord I.calldata 68)) :=
              decodeCalldata_address_address_uint256_ok hlen hbig hp hc
            by_cases hauth : I.source = I.codeOwner
            · obtain ⟨_, _, h6574⟩ := safeAuthorizedTrace h6757 (by simp) hauth (by jump_dest)
              obtain ⟨_, _, h11663⟩ := safeRuntime_block_7975 (by simp) (by jump_dest) h6574
              let evm := initState σ σ₀ (.ofUInt256 g) A I
              let prev := calldataWord I.calldata 4
              let key := calldataWord I.calldata 36
              let threshold := calldataWord I.calldata 68
              have hex' : CodeOwnerExists evm := hex
              have hself' : evm.setStorage acc.storage = evm := hself
              have hmap : ∀ s, (evm.setStorage s).accountMap =
                  σ.insert I.codeOwner { acc with storage := s } :=
                fun s ↦ setStorage_initState_accountMap hacc s
              change RD safeBytecode I (.ofUInt256 g) evm ⟨14571⟩
                [solcSlotWordAt ⟨3⟩ σ I, ⟨7990⟩, ⟨0⟩, ⟨3⟩, threshold, threshold,
                  key, prev, ⟨664⟩, selWord I] _ _ _ σ _ _ at h11663
              have hcount : ownerCount acc.storage = solcSlotWordAt ⟨3⟩ σ I :=
                (solcSlotWord_of_get? hacc ⟨3⟩).symm
              by_cases hz : ownerCount acc.storage = ⟨0⟩
              · have hzero : solcSlotWordAt ⟨3⟩ σ I = ⟨0⟩ := hcount.symm.trans hz
                have hrev := safeDecrementUnderflow (hzero ▸ h11663) (by simp)
                have hbody := safeRemoveOwnerUnderflow evm (storage_initState hacc) prev key threshold hvalue hauth hz
                exact RDrev.reEquivElim hcode hrev fun _ _ hΞ ↦
                  reEquivSelectorExecution hdispatch hdec hbody (.revert hΞ rfl)
              · obtain ⟨_, _, h6589⟩ := safeDecrementTrace h11663 (by simp)
                  (by rwa [hcount] at hz) (by jump_dest)
                cases hperm : I.perm with
                | false =>
                    have hstatic := safeRemoveOwnerCountStatic h6589 (by simp) hperm
                    have hbody := safeRemoveOwnerStatic hex' acc.storage prev key threshold hvalue
                      hauth hz hperm
                    rw [hself'] at hbody
                    exact RDstatic.reEquivElim hcode hstatic fun hΞ ↦
                      reEquivSelectorExecution hdispatch hdec hbody (.staticHalt hΞ rfl)
                | true =>
                    let S₁ := removeOwnerCountSlots acc.storage
                    let σ₁ := removeOwnerCountAccounts σ I
                    have hσ₁ : σ₁ = σ.insert I.codeOwner { acc with storage := S₁ } :=
                      safeRemoveOwnerCountAccounts hacc
                    have hv₁ : validOwner σ₁ I key ↔ validOwner σ I key := by
                      have h := validOwner_setStorage hex' S₁ key
                      rw [setStorage_executionEnv, hmap] at h
                      rw [hσ₁]
                      exact h
                    have hcounted : ownerCount S₁ = UInt256.sub (solcSlotWordAt ⟨3⟩ σ I) ⟨1⟩ := by
                      rw [safeRemoveOwnerCountValue, hcount]
                    by_cases hle : threshold.toNat ≤ (ownerCount S₁).toNat
                    · obtain ⟨_, _, h6617⟩ := safeRemoveOwnerCountReach h6589 (by simp) hperm
                        (by rwa [hcounted] at hle)
                      have h8528 := safeRuntime_block_8042 (by simp) (by jump_dest) h6617
                      by_cases hv : validOwner σ I key
                      · by_cases hl : ownerLink S₁ prev = key
                        · obtain ⟨mem₁, aw₁, k₁, C₁, hm₁, _, h6627⟩ :=
                            safeCanRemoveOwnerTrace h8528 (by simp) hp hc solcFreePtrMem_size
                              solcFreePtrMem_read64 (hv₁.2 hv)
                              (by rw [show removeOwnerCountAccounts σ I = _ from hσ₁,
                                ownerLinkAt_insert_storage]; exact hl) (by jump_dest)
                          obtain ⟨_, _, _, _, _, h6700⟩ := safeRemoveOwnerLinksTrace h6627
                            (by simp) hm₁ hp hc hperm
                          let S₂ := removeOwnerLinks S₁ prev key
                          let σ₂ := removeOwnerLinkAccounts σ₁ I prev key
                          have hσ₂ : σ₂ = σ.insert I.codeOwner { acc with storage := S₂ } := by
                            simp only [σ₂, hσ₁]; exact safeRemoveOwnerLinkAccounts σ I acc S₁ prev key
                          have hlacc : (evm.setStorage S₂).accountMap = σ₂ := by
                            rw [hmap, hσ₂]
                          have hlcount : ownerCount S₂ = solcSlotWordAt ⟨3⟩ σ₂ I := by
                            rw [hσ₂]; exact (solcSlotWord_insert_storage σ I acc S₂ ⟨3⟩).symm
                          have hlthreshold : storedThreshold S₂ = solcSlotWordAt ⟨4⟩ σ₂ I := by
                            rw [hσ₂]; exact (solcSlotWord_insert_storage σ I acc S₂ ⟨4⟩).symm
                          have hb := safeRemoveOwnerLocal₁ prev key threshold "threshold" (by
                            decide)
                          have he := safeRemoveOwnerEvalThreshold₁ (evm.setStorage S₂) prev key threshold
                          by_cases ht : storedThreshold S₂ = threshold
                          · have hret := safeRemoveOwnerThresholdUnchanged h6700 (by simp) hperm
                              (by rwa [hlthreshold] at ht)
                            have hbody := ExecFuncBody.execBlockOK
                              (safeRemoveOwnerPrefix (hperm := hperm) hex' acc.storage prev key threshold hvalue hauth hz
                                (safeRemoveOwnerLinksPrefix (hperm := hperm) hex' S₁ prev key threshold hp hc hle
                                  hv hl
                                  (safeThresholdChangeUnchanged _ (storage_setStorage hex' S₂) _ threshold hb he ht)))
                            rw [hself'] at hbody
                            refine reEquivReturnElim hcode hret fun _ _ hsuccess ↦ ?_
                            exact reEquivSelectorExecution hdispatch hdec hbody
                              (.success hsuccess rfl hlacc.symm
                                (.abi (.fallthrough rfl rfl encodeReturnValues_nil)))
                          · obtain ⟨_, _, _, h3415⟩ := safeRemoveOwnerThresholdChanged h6700
                              (by simp) hperm (by rwa [hlthreshold] at ht)
                            have h6757' := safeRuntime_block_4000 (by simp) (by jump_dest) h3415
                            obtain ⟨_, _, h3423⟩ := safeAuthorizedTrace h6757' (by simp) hauth
                              (by jump_dest)
                            by_cases hle' : threshold.toNat ≤ (ownerCount S₂).toNat
                            · by_cases htz : threshold = ⟨0⟩
                              · have hrev := safeThresholdTraceZero (htz ▸ h3423) (by simp)
                                have hbody := ExecFuncBody.execBlockRevert
                                  (safeRemoveOwnerPrefix (hperm := hperm) hex' acc.storage prev key threshold hvalue hauth hz
                                    (safeRemoveOwnerLinksPrefix (hperm := hperm) hex' S₁ prev key threshold hp hc hle
                                      hv hl (safeThresholdChangeRevert _ (storage_setStorage hex' S₂) _ threshold hb he ht
                                        (htz ▸ safeThresholdSourceZero _ (storage_setStorage hex' S₂)))))
                                rw [hself'] at hbody
                                exact RDrev.reEquivElim hcode hrev fun _ _ hΞ ↦
                                  reEquivSelectorExecution hdispatch hdec hbody (.revert hΞ rfl)
                              · obtain ⟨_, _, h3474⟩ := safeThresholdReach h3423 (by simp)
                                  (by rwa [hlcount] at hle') htz
                                obtain ⟨_, _, _, _, h6752⟩ := safeThresholdTrace h3474 (by simp)
                                  hperm (by jump_dest)
                                have h664 := safeRuntime_block_8214 (by simp) (by jump_dest) h6752
                                have hret := safeRuntime_block_664
                                  (by simp [safeRuntime_block_8214_stack]) h664
                                have hbody := ExecFuncBody.execBlockOK
                                  (safeRemoveOwnerPrefix (hperm := hperm) hex' acc.storage prev key threshold hvalue hauth hz
                                    (safeRemoveOwnerLinksPrefix (hperm := hperm) hex' S₁ prev key threshold hp hc hle
                                      hv hl (safeThresholdChangeChanged (hperm := hperm) hex' S₂ _ threshold hb he ht
                                        hle' htz)))
                                rw [hself'] at hbody
                                refine reEquivReturnElim hcode hret fun _ _ hsuccess ↦ ?_
                                exact reEquivSelectorExecution hdispatch hdec hbody
                                  (.success hsuccess rfl
                                    (by
                                      rw [hmap]
                                      show sstoreAccountMap I.codeOwner σ₂ ⟨4⟩ threshold = _
                                      rw [hσ₂, sstoreAccountMap_insert_storage])
                                    (.abi (.fallthrough rfl rfl encodeReturnValues_nil)))
                            · have hrev := safeThresholdTraceTooLarge h3423 (by simp)
                                (by rwa [hlcount] at hle')
                              have hbody := ExecFuncBody.execBlockRevert
                                (safeRemoveOwnerPrefix (hperm := hperm) hex' acc.storage prev key threshold hvalue hauth hz
                                  (safeRemoveOwnerLinksPrefix (hperm := hperm) hex' S₁ prev key threshold hp hc hle
                                    hv hl (safeThresholdChangeRevert _ (storage_setStorage hex' S₂) _ threshold hb he ht
                                      (safeThresholdSourceTooLarge _ (storage_setStorage hex' S₂) threshold hle'))))
                              rw [hself'] at hbody
                              exact RDrev.reEquivElim hcode hrev fun _ _ hΞ ↦
                                reEquivSelectorExecution hdispatch hdec hbody (.revert hΞ rfl)
                        · have hrev := safeCanRemoveOwnerTraceUnlinked h8528 (by simp) hp hc
                            solcFreePtrMem_size (hv₁.2 hv)
                            (by rw [show removeOwnerCountAccounts σ I = _ from hσ₁,
                              ownerLinkAt_insert_storage]; exact hl)
                          have hbody := ExecFuncBody.execBlockRevert
                            (safeRemoveOwnerPrefix (hperm := hperm) hex' acc.storage prev key threshold hvalue hauth hz
                              (safeRemoveOwnerGuardRevert _ (storage_setStorage hex' S₁) prev key threshold hle
                                (safeCanRemoveOwnerSourceUnlinked _ (storage_setStorage hex' S₁) prev key hp hc
                                  ((validOwner_setStorage hex' S₁ key).2 hv) hl)))
                          rw [hself'] at hbody
                          exact RDrev.reEquivElim hcode hrev fun _ _ hΞ ↦
                            reEquivSelectorExecution hdispatch hdec hbody (.revert hΞ rfl)
                      · have hrev := safeCanRemoveOwnerTraceInvalid h8528 (by simp) hc
                          (by rw [solcFreePtrMem_size]; omega) (fun h ↦ hv (hv₁.1 h))
                        have hbody := ExecFuncBody.execBlockRevert
                          (safeRemoveOwnerPrefix (hperm := hperm) hex' acc.storage prev key threshold hvalue hauth hz
                            (safeRemoveOwnerGuardRevert _ (storage_setStorage hex' S₁) prev key threshold hle
                              (safeCanRemoveOwnerSourceInvalid _ prev key hc
                                fun h ↦ hv ((validOwner_setStorage hex' S₁ key).1 h))))
                        rw [hself'] at hbody
                        exact RDrev.reEquivElim hcode hrev fun _ _ hΞ ↦
                          reEquivSelectorExecution hdispatch hdec hbody (.revert hΞ rfl)
                    · have hrev := safeRemoveOwnerCountRevert h6589 (by simp) hperm
                        (by rwa [hcounted] at hle)
                      have hbody := ExecFuncBody.execBlockRevert
                        (safeRemoveOwnerPrefix (hperm := hperm) hex' acc.storage prev key threshold hvalue hauth hz
                          (safeRemoveOwnerCountTooSmall _ (storage_setStorage hex' S₁) prev key threshold hle))
                      rw [hself'] at hbody
                      exact RDrev.reEquivElim hcode hrev fun _ _ hΞ ↦
                        reEquivSelectorExecution hdispatch hdec hbody (.revert hΞ rfl)
            · have hrev := safeUnauthorizedTrace h6757
                (by simp [safeRuntime_block_7967_stack]) hauth
              exact reEquivSelectorRevert hcode hdispatch hrev fun locals ↦
                safeRemoveOwnerUnauthorized _ locals hvalue hauth
          · have hrev := safeDecodeAddressAddressWordNoncanon1 h11079 (by simp) hcheck hp hc
            exact reEquivSelectorDecodingFailed (cfg := config) hcode hdispatch
              (decodeCalldata_address_address_uint256_none_noncanon1 hlen hbig hp hc) hrev
        · have hrev := safeDecodeAddressAddressWordNoncanon0 h11079 (by simp) hcheck hp
          exact reEquivSelectorDecodingFailed (cfg := config) hcode hdispatch
            (decodeCalldata_address_address_uint256_none_noncanon0 hlen hbig hp) hrev
      · have hrev := safeDecodeAddressAddressWordRevert h11079 (by simp)
          (solcCalldataStaticLenCheckShort (words := 3) hlong (by omega) hsize (by decide))
        exact reEquivSelectorDecodingFailed (cfg := config) hcode hdispatch
          (decodeCalldata_address_address_uint256_none_short hlong (by omega)) hrev
    · have hrev := safeDecodeAddressAddressWordRevert h11079 (by simp)
        (solcCalldataStaticLenCheckHuge (words := 3) (by omega) hsize (by decide))
      exact reEquivSelectorDecodingFailed (cfg := config) hcode hdispatch
        (decodeCalldata_address_address_uint256_none_huge (by omega)) hrev
  · have h1665 := safeRuntime_block_1657_fallthrough (by simp)
      (isZero_eq_zero_of_ne hvalue) h1657
    have hrev := safeRuntime_block_1665 (by simp [safeRuntime_block_1657_fallthrough_stack]) h1665
    exact reEquivSelectorRevert hcode hdispatch hrev fun _ ↦ bodyReverts_nonPayable hvalue

/-- Refinement obligation for `removeOwner` (`removeownerTransition`). -/
theorem safeRemoveownerRefines
    (hcode : I.code = safeBytecode)
    (hsize : I.calldata.size < UInt256.size)
    (hdispatch : selectorDispatchMsg contract I.calldata = some removeownerTransition)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor config contract σ σ₀ g A I := by
  exact safeRemoveownerBodyCore hcode hsize hdispatch hexists

end Benchmarks.Safe.Runs1e6
