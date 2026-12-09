import Benchmarks.Safe.V0_cdb2eb5.Dispatch
import Benchmarks.Safe.V0_cdb2eb5.Decoders
import Benchmarks.Safe.V0_cdb2eb5.AddOwnerTrace
import Benchmarks.Safe.V0_cdb2eb5.Blocks.Runtime_006
import Benchmarks.Safe.V0_cdb2eb5.Blocks.Runtime_013
import Benchmarks.Safe.V0_cdb2eb5.Blocks.Runtime_014
import Benchmarks.Safe.V0_cdb2eb5.Blocks.Runtime_018

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
open Benchmarks.Safe.V0_cdb2eb5.RuntimeBlocks

namespace Benchmarks.Safe.V0_cdb2eb5

set_option maxRecDepth 100000

variable {σ σ₀ : AccountMap} {g : UInt256} {A : Substate} {I : ExecutionEnv}

theorem safeAddownerwiththresholdBodyCore
    (hcode : I.code = safeBytecode)
    (hsize : I.calldata.size < UInt256.size)
    (hdispatch : selectorDispatchMsg contract I.calldata = some addownerwiththresholdTransition)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor config contract σ σ₀ g A I := by
  obtain ⟨acc, hacc⟩ := Option.ne_none_iff_exists'.1 hexists
  have hex := codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hself := setStorage_initState_self (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  obtain ⟨hlong, hword⟩ := selectorDispatchFacts 0x0d 0x58 0x2f 0x13 ⟨0x0d582f13⟩
    hdispatch addownerwiththresholdSelectorBytes (by decide)
  obtain ⟨k, C, h633⟩ := safeReachEntry (σ := σ) (σ₀ := σ₀) (A := A)
    (g := Sat256.ofUInt256 g) ⟨0x0d582f13⟩ 0 ⟨633⟩ hcode hsize hlong hword
    (by native_decide)
  by_cases hvalue : I.weiValue = ⟨0⟩
  · have h644 := safeRuntime_block_633_taken (by simp)
      (by rw [hvalue]; decide) (by jump_dest) h633
    have h9112 := safeRuntime_block_644 (by simp) (by jump_dest) h644
    by_cases hbig : I.calldata.size < 2 ^ 255 + 4
    · by_cases hlen : 68 ≤ I.calldata.size
      · have hcheck := solcDecodeLenCheckOk_4_64 hlen hbig hsize
        by_cases hc : (calldataWord I.calldata 4).toNat < EVM.addressModulus
        · obtain ⟨_, _, h659⟩ := safeDecodeAddressWord h9112 (by simp)
            hcheck hc (by jump_dest)
          have h1736 := safeRuntime_block_659 (by simp) (by jump_dest) h659
          have h6757 := safeRuntime_block_1736 (by simp) (by jump_dest) h1736
          have hdec : config.externalABI.decodeCalldata?
              (addownerwiththresholdTransition.params.map Param.name)
              (transitionSignature addownerwiththresholdTransition).paramTypes I.calldata =
              some (addOwnerArgs (calldataWord I.calldata 4) (calldataWord I.calldata 36)) :=
            decodeCalldata_addr_uint256_ok hlen hbig hc
          by_cases hauth : I.source = I.codeOwner
          · obtain ⟨_, _, h1744⟩ := safeAuthorizedTrace h6757 (by simp) hauth (by jump_dest)
            let evm := initState σ σ₀ (.ofUInt256 g) A I
            let key := calldataWord I.calldata 4
            let threshold := calldataWord I.calldata 36
            have hex' : CodeOwnerExists evm := hex
            have hself' : evm.setStorage acc.storage = evm := hself
            have hmap : ∀ s, (evm.setStorage s).accountMap =
                σ.insert I.codeOwner { acc with storage := s } :=
              fun s ↦ setStorage_initState_accountMap hacc s
            change RD safeBytecode I (.ofUInt256 g) evm ⟨1744⟩
              [threshold, key, ⟨664⟩, selWord I] _ _ _ σ _ _ at h1744
            by_cases hv : validOwner σ I key
            · by_cases he : ownerLinkAt σ I key = ⟨0⟩
              · have he' : ownerLink acc.storage key = ⟨0⟩ := by
                  rw [← ownerLinkAt_of_get? hacc]; exact he
                obtain ⟨mem₁, aw₁, k₁, C₁, hm₁, _, h1753⟩ := safeCanAddOwnerTrace h1744
                  (by simp) hc solcFreePtrMem_size solcFreePtrMem_read64 hv he
                cases hperm : I.perm with
                | false =>
                    have hstatic := safeAddOwnerTraceStatic h1753 (by simp) hperm
                    have hbody := safeAddOwnerSourceStatic hex' acc.storage key threshold hc hvalue
                      hauth hv he' hperm
                    rw [hself'] at hbody
                    exact RDstatic.reEquivElim hcode hstatic fun hΞ ↦
                      reEquivSelectorExecution hdispatch hdec hbody (.staticHalt hΞ rfl)
                | true =>
                    let S₁ := addOwnerLinks acc.storage key
                    let S₂ := addOwnerCountSlots S₁
                    let σ₁ := addOwnerLinkAccounts σ I key
                    let σ₂ := addOwnerCountAccounts σ₁ I
                    have hσ₁ : σ₁ = σ.insert I.codeOwner { acc with storage := S₁ } :=
                      safeAddOwnerLinkAccounts hacc key
                    have hσ₂ : σ₂ = σ.insert I.codeOwner { acc with storage := S₂ } := by
                      simp only [σ₂, hσ₁]; exact safeAddOwnerCountAccounts σ I acc S₁
                    have hcacc : (evm.setStorage S₂).accountMap = σ₂ := by
                      rw [hmap, hσ₂]
                    have hlcount : ownerCount S₁ = solcSlotWordAt ⟨3⟩ σ₁ I := by
                      rw [hσ₁]; exact (solcSlotWord_insert_storage σ I acc S₁ ⟨3⟩).symm
                    have hccount : ownerCount S₂ = solcSlotWordAt ⟨3⟩ σ₂ I := by
                      rw [hσ₂]; exact (solcSlotWord_insert_storage σ I acc S₂ ⟨3⟩).symm
                    have hcthreshold : storedThreshold S₂ = solcSlotWordAt ⟨4⟩ σ₂ I := by
                      rw [hσ₂]; exact (solcSlotWord_insert_storage σ I acc S₂ ⟨4⟩).symm
                    obtain ⟨_, _, _, _, h11161⟩ := safeAddOwnerLinksTrace h1753 (by simp)
                      hm₁ hc hperm
                    by_cases hno : (ownerCount S₁).toNat + 1 < UInt256.size
                    · obtain ⟨_, _, h1863⟩ := safeIncrementTrace h11161 (by simp)
                        (by rwa [hlcount] at hno) (by jump_dest)
                      by_cases ht : storedThreshold S₂ = threshold
                      · have hret := safeAddOwnerCountUnchanged h1863 (by simp) hperm
                          (by rwa [hcthreshold] at ht)
                        have hbody := ExecFuncBody.execBlockOK
                          (safeAddOwnerPrefix (hperm := hperm) hex' acc.storage key threshold hc hvalue hauth hv he'
                            (safeAddOwnerTailOK (hperm := hperm) hex' S₁ key threshold hno
                              (safeAddOwnerThresholdUnchanged _ (storage_setStorage hex' S₂) key threshold ht)))
                        rw [hself'] at hbody
                        refine reEquivReturnElim hcode hret fun _ _ hsuccess ↦ ?_
                        exact reEquivSelectorExecution hdispatch hdec hbody
                          (.success hsuccess rfl hcacc.symm
                            (.abi (.fallthrough rfl rfl encodeReturnValues_nil)))
                      · obtain ⟨_, _, _, h3415⟩ := safeAddOwnerCountChanged h1863 (by simp) hperm
                          (by rwa [hcthreshold] at ht)
                        have h6757' := safeRuntime_block_3321 (by simp) (by jump_dest) h3415
                        obtain ⟨_, _, h3423⟩ := safeAuthorizedTrace h6757' (by simp) hauth
                          (by jump_dest)
                        by_cases hle : threshold.toNat ≤ (ownerCount S₂).toNat
                        · by_cases hz : threshold = ⟨0⟩
                          · have hrev := safeThresholdTraceZero (hz ▸ h3423) (by simp)
                            have hbody := ExecFuncBody.execBlockRevert
                              (safeAddOwnerPrefix (hperm := hperm) hex' acc.storage key threshold hc hvalue hauth hv he'
                                (safeAddOwnerTailRevert (hperm := hperm) hex' S₁ key threshold hno
                                  (safeAddOwnerThresholdRevert _ (storage_setStorage hex' S₂) key threshold ht
                                    (hz ▸ safeThresholdSourceZero _ (storage_setStorage hex' S₂)))))
                            rw [hself'] at hbody
                            exact RDrev.reEquivElim hcode hrev fun _ _ hΞ ↦
                              reEquivSelectorExecution hdispatch hdec hbody (.revert hΞ rfl)
                          · obtain ⟨_, _, h3474⟩ := safeThresholdReach h3423 (by simp)
                              (by rwa [hccount] at hle) hz
                            obtain ⟨_, _, _, _, h1936⟩ := safeThresholdTrace h3474 (by simp)
                              hperm (by jump_dest)
                            have h664 := safeRuntime_block_2028 (by simp) (by jump_dest) h1936
                            have hret := safeRuntime_block_664 (by simp
                              [safeRuntime_block_2028_stack]) h664
                            have hbody := ExecFuncBody.execBlockOK
                              (safeAddOwnerPrefix (hperm := hperm) hex' acc.storage key threshold hc hvalue hauth hv he'
                                (safeAddOwnerTailOK (hperm := hperm) hex' S₁ key threshold hno
                                  (safeAddOwnerThresholdChanged (hperm := hperm) hex' S₂ key threshold ht hle hz)))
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
                            (by rwa [hccount] at hle)
                          have hbody := ExecFuncBody.execBlockRevert
                            (safeAddOwnerPrefix (hperm := hperm) hex' acc.storage key threshold hc hvalue hauth hv he'
                              (safeAddOwnerTailRevert (hperm := hperm) hex' S₁ key threshold hno
                                (safeAddOwnerThresholdRevert _ (storage_setStorage hex' S₂) key threshold ht
                                  (safeThresholdSourceTooLarge _ (storage_setStorage hex' S₂) threshold hle))))
                          rw [hself'] at hbody
                          exact RDrev.reEquivElim hcode hrev fun _ _ hΞ ↦
                            reEquivSelectorExecution hdispatch hdec hbody (.revert hΞ rfl)
                    · have hrev := safeIncrementOverflow h11161 (by simp)
                        (by rwa [hlcount] at hno)
                      have hbody := ExecFuncBody.execBlockRevert
                        (safeAddOwnerPrefix (hperm := hperm) hex' acc.storage key threshold hc hvalue hauth hv he'
                          (safeAddOwnerIncrementOverflow _ (storage_setStorage hex' S₁) key threshold hno))
                      rw [hself'] at hbody
                      exact RDrev.reEquivElim hcode hrev fun _ _ hΞ ↦
                        reEquivSelectorExecution hdispatch hdec hbody (.revert hΞ rfl)
              · have hrev := safeCanAddOwnerTraceExisting h1744 (by simp) hc
                  solcFreePtrMem_size hv he
                have hbody := safeAddOwnerSourceGuardRevert evm key threshold hvalue hauth
                  (safeCanAddOwnerSourceExisting evm rfl key hc hv (by rwa [ownerLink_eq_at]))
                exact RDrev.reEquivElim hcode hrev fun _ _ hΞ ↦
                  reEquivSelectorExecution hdispatch hdec hbody (.revert hΞ rfl)
            · have hrev := safeCanAddOwnerTraceInvalid h1744 (by simp) hc
                (by rw [solcFreePtrMem_size]; omega) hv
              have hbody := safeAddOwnerSourceGuardRevert evm key threshold hvalue hauth
                (safeCanAddOwnerSourceInvalid evm key hc hv)
              exact RDrev.reEquivElim hcode hrev fun _ _ hΞ ↦
                reEquivSelectorExecution hdispatch hdec hbody (.revert hΞ rfl)
          · have hrev := safeUnauthorizedTrace h6757
              (by simp [safeRuntime_block_1736_stack]) hauth
            exact reEquivSelectorRevert hcode hdispatch hrev fun locals ↦
              safeAddOwnerSourceUnauthorized _ locals hvalue hauth
        · have hrev := safeDecodeAddressWordNoncanon h9112 (by simp) hcheck hc
          exact reEquivSelectorDecodingFailed (cfg := config) hcode hdispatch
            (decodeCalldata_addr_uint256_none_noncanon hlen hbig hc) hrev
      · have hrev := safeDecodeAddressWordRevert h9112 (by simp)
          (solcDecodeLenCheckShort_4_64 hlong (by omega) hsize)
        exact reEquivSelectorDecodingFailed (cfg := config) hcode hdispatch
          (decodeCalldata_addr_uint256_none_short hlong (by omega)) hrev
    · have hrev := safeDecodeAddressWordRevert h9112 (by simp)
        (solcDecodeLenCheckHuge_4_64 (by omega) hsize)
      exact reEquivSelectorDecodingFailed (cfg := config) hcode hdispatch
        (decodeCalldata_addr_uint256_none_huge (by omega)) hrev
  · have h641 := safeRuntime_block_633_fallthrough (by simp)
      (isZero_eq_zero_of_ne hvalue) h633
    have hrev := safeRuntime_block_641 (by simp [safeRuntime_block_633_fallthrough_stack]) h641
    exact reEquivSelectorRevert hcode hdispatch hrev fun _ ↦ bodyReverts_nonPayable hvalue

/-- Refinement obligation for `addOwnerWithThreshold` (`addownerwiththresholdTransition`). -/
theorem safeAddownerwiththresholdRefines
    (hcode : I.code = safeBytecode)
    (hsize : I.calldata.size < UInt256.size)
    (hdispatch : selectorDispatchMsg contract I.calldata = some addownerwiththresholdTransition)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor config contract σ σ₀ g A I := by
  exact safeAddownerwiththresholdBodyCore hcode hsize hdispatch hexists

end Benchmarks.Safe.V0_cdb2eb5
