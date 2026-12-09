import Benchmarks.Safe.V0_cdb2eb5.Dispatch
import Benchmarks.Safe.V0_cdb2eb5.SwapOwnerTrace
import Benchmarks.Safe.V0_cdb2eb5.TripleDecoders
import Benchmarks.Safe.V0_cdb2eb5.TripleCalldata
import Benchmarks.Safe.V0_cdb2eb5.Blocks.Runtime_012
import Benchmarks.Safe.V0_cdb2eb5.Blocks.Runtime_027

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
open Benchmarks.Safe.V0_cdb2eb5.RuntimeBlocks

namespace Benchmarks.Safe.V0_cdb2eb5

set_option maxRecDepth 100000

variable {σ σ₀ : AccountMap} {g : UInt256} {A : Substate} {I : ExecutionEnv}

theorem safeSwapownerBodyCore
    (hcode : I.code = safeBytecode)
    (hsize : I.calldata.size < UInt256.size)
    (hdispatch : selectorDispatchMsg contract I.calldata = some swapownerTransition)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor config contract σ σ₀ g A I := by
  obtain ⟨acc, hacc⟩ := Option.ne_none_iff_exists'.1 hexists
  have hex := codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hself := setStorage_initState_self (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  obtain ⟨hlong, hword⟩ := selectorDispatchFacts 0xe3 0x18 0xb5 0x2b ⟨0xe318b52b⟩
    hdispatch swapownerSelectorBytes (by decide)
  obtain ⟨k, C, h1470⟩ := safeReachEntry (σ := σ) (σ₀ := σ₀) (A := A)
    (g := Sat256.ofUInt256 g) ⟨0xe318b52b⟩ 1 ⟨1470⟩ hcode hsize hlong hword
    (by native_decide)
  by_cases hvalue : I.weiValue = ⟨0⟩
  · have h1481 := safeRuntime_block_1470_taken (by simp)
      (by rw [hvalue]; decide) (by jump_dest) h1470
    have h10923 := safeRuntime_block_1481 (by simp) (by jump_dest) h1481
    by_cases hbig : I.calldata.size < 2 ^ 255 + 4
    · by_cases hlen : 100 ≤ I.calldata.size
      · have hcheck := solcCalldataStaticLenCheckOk (words := 3) hlen hbig hsize
        by_cases hc0 : (calldataWord I.calldata 4).toNat < EVM.addressModulus
        · by_cases hc1 : (calldataWord I.calldata 36).toNat < EVM.addressModulus
          · by_cases hc2 : (calldataWord I.calldata 68).toNat < EVM.addressModulus
            · obtain ⟨_, _, h1496⟩ := safeDecodeAddressTriple h10923 (by simp)
                hcheck hc0 hc1 hc2 (by jump_dest)
              have h6248 := safeRuntime_block_1496 (by simp) (by jump_dest) h1496
              have h6757 := safeRuntime_block_6154 (by simp) (by jump_dest) h6248
              have hdec : config.externalABI.decodeCalldata?
                  (swapownerTransition.params.map Param.name)
                  (transitionSignature swapownerTransition).paramTypes I.calldata =
                  some (swapOwnerArgs (calldataWord I.calldata 4) (calldataWord I.calldata 36)
                    (calldataWord I.calldata 68)) := by
                simpa only [hc0, hc1, hc2, and_self, if_true] using
                  (decodeAddressTriple (x := "prevOwner") (y := "oldOwner") (z := "newOwner")
                    hlen hbig)
              by_cases hauth : I.source = I.codeOwner
              · obtain ⟨_, _, h6256⟩ := safeAuthorizedTrace h6757 (by simp) hauth (by jump_dest)
                let evm := initState σ σ₀ (.ofUInt256 g) A I
                have hex' : CodeOwnerExists evm := hex
                have hself' : evm.setStorage acc.storage = evm := hself
                have hmap : ∀ s, (evm.setStorage s).accountMap =
                    σ.insert I.codeOwner { acc with storage := s } :=
                  fun s ↦ setStorage_initState_accountMap hacc s
                let prev := calldataWord I.calldata 4
                let old := calldataWord I.calldata 36
                let new := calldataWord I.calldata 68
                change RD safeBytecode I (.ofUInt256 g) evm ⟨6162⟩
                  [new, old, prev, ⟨664⟩, selWord I] _ _ _ σ _ _ at h6256
                have hselfEquiv := canonicalAddress_eq_address_iff new I.codeOwner hc2
                by_cases hself : AccountAddress.ofNat new.toNat ≠ I.codeOwner
                · have hselfWord : new ≠ UInt256.ofNat I.codeOwner.val :=
                    fun he ↦ hself (hselfEquiv.mpr he)
                  by_cases hvn : validOwner σ I new
                  · by_cases he : ownerLinkAt σ I new = ⟨0⟩
                    · have he' : ownerLink acc.storage new = ⟨0⟩ := by
                        rw [← ownerLinkAt_of_get? hacc]; exact he
                      obtain ⟨mem₁, aw₁, k₁, C₁, hm₁, h64₁, h6265⟩ := safeSwapCanAddOwnerTrace h6256
                        (by simp) hc2 solcFreePtrMem_size solcFreePtrMem_read64 hvn hselfWord he
                      by_cases hvo : validOwner σ I old
                      · by_cases hl : ownerLinkAt σ I prev = old
                        · have hl' : ownerLink acc.storage prev = old := by
                              rw [← ownerLinkAt_of_get? hacc]; exact hl
                          obtain ⟨mem₂, aw₂, k₂, C₂, hm₂, _, h6275⟩ := safeSwapCanRemoveOwnerTrace h6265
                            (by simp) hc0 hc1 hm₁ h64₁ hvo hl
                          cases hperm : I.perm with
                          | false =>
                              have hstatic := safeSwapOwnerTraceStatic h6275 (by simp) hperm
                              have hbody := safeSwapOwnerSourceStatic hex' acc.storage prev old new
                                hc0 hc1 hc2 hvalue hauth hself hvn he' hvo hl' hperm
                              rw [hself'] at hbody
                              exact RDstatic.reEquivElim hcode hstatic fun hΞ ↦
                                reEquivSelectorExecution hdispatch hdec hbody (.staticHalt hΞ rfl)
                          | true =>
                              have hret := safeSwapOwnerTrace h6275 (by simp) hm₂ hc0 hc1 hc2 hperm
                              have hbody := safeSwapOwnerSource (hperm := hperm) hex' acc.storage prev
                                old new hc0 hc1 hc2 hvalue hauth hself hvn he' hvo hl'
                              rw [hself'] at hbody
                              refine reEquivReturnElim hcode hret fun _ _ hsuccess ↦ ?_
                              exact reEquivSelectorExecution hdispatch hdec hbody
                                (.success hsuccess rfl
                                  (by rw [hmap]; exact safeSwapOwnerAccounts hacc prev old new)
                                  (.abi (.fallthrough rfl rfl encodeReturnValues_nil)))
                        · have hrev := safeSwapCanRemoveOwnerTraceUnlinked h6265 (by simp)
                            hc0 hc1 hm₁ hvo hl
                          have hbody := safeSwapOwnerSourceRemoveRevert evm (storage_initState hacc) prev old new
                            hc2 hvalue hauth hself hvn he'
                            (safeCanRemoveOwnerSourceUnlinked evm (storage_initState hacc) prev old hc0
                              hc1 hvo (by rwa [← ownerLinkAt_of_get? hacc]))
                          exact RDrev.reEquivElim hcode hrev fun _ _ hΞ ↦
                            reEquivSelectorExecution hdispatch hdec hbody (.revert hΞ rfl)
                      · have hrev := safeSwapCanRemoveOwnerTraceInvalid h6265 (by simp) hc1
                          (by omega) hvo
                        have hbody := safeSwapOwnerSourceRemoveRevert evm (storage_initState hacc) prev old new
                          hc2 hvalue hauth hself hvn he' (safeCanRemoveOwnerSourceInvalid evm prev old hc1 hvo)
                        exact RDrev.reEquivElim hcode hrev fun _ _ hΞ ↦
                          reEquivSelectorExecution hdispatch hdec hbody (.revert hΞ rfl)
                    · have hrev := safeSwapCanAddOwnerTraceExisting h6256 (by simp) hc2
                        hvn hselfWord he
                      have hbody := safeSwapOwnerSourceAddRevert evm prev old new hvalue hauth hself
                        (safeCanAddOwnerSourceExisting evm (storage_initState hacc) new hc2 hvn
                          (by rwa [← ownerLinkAt_of_get? hacc]))
                      exact RDrev.reEquivElim hcode hrev fun _ _ hΞ ↦
                        reEquivSelectorExecution hdispatch hdec hbody (.revert hΞ rfl)
                  · have hrev := safeInvalidSwapNewOwnerTrace h6256 (by simp) hc2
                      (fun hh ↦ hvn hh.1)
                    have hbody := safeSwapOwnerSourceAddRevert evm prev old new hvalue hauth hself
                      (safeCanAddOwnerSourceInvalid evm new hc2 hvn)
                    exact RDrev.reEquivElim hcode hrev fun _ _ hΞ ↦
                      reEquivSelectorExecution hdispatch hdec hbody (.revert hΞ rfl)
                · have heq : AccountAddress.ofNat new.toNat = I.codeOwner := not_not.mp hself
                  have hrev := safeInvalidSwapNewOwnerTrace h6256 (by simp) hc2
                    (fun hh ↦ hh.2 (hselfEquiv.mp heq))
                  have hbody := safeSwapOwnerSourceSelf evm prev old new hvalue hauth heq
                  exact RDrev.reEquivElim hcode hrev fun _ _ hΞ ↦
                    reEquivSelectorExecution hdispatch hdec hbody (.revert hΞ rfl)
              · have hrev := safeUnauthorizedTrace h6757
                  (by simp [safeRuntime_block_6154_stack]) hauth
                exact reEquivSelectorRevert hcode hdispatch hrev fun locals ↦
                  safeSwapOwnerSourceUnauthorized _ locals hvalue hauth
            · have hrev := safeDecodeAddressTripleNoncanon2 h10923 (by simp) hcheck hc0 hc1 hc2
              exact reEquivSelectorDecodingFailed (cfg := config) hcode hdispatch
                (by simpa only [hc0, hc1, hc2, and_false, if_false] using
                  (decodeAddressTriple (x := "prevOwner") (y := "oldOwner") (z := "newOwner")
                    hlen hbig)) hrev
          · have hrev := safeDecodeAddressTripleNoncanon1 h10923 (by simp) hcheck hc0 hc1
            exact reEquivSelectorDecodingFailed (cfg := config) hcode hdispatch
              (by simpa only [hc0, hc1, false_and, and_false, if_false] using
                (decodeAddressTriple (x := "prevOwner") (y := "oldOwner") (z := "newOwner")
                  hlen hbig)) hrev
        · have hrev := safeDecodeAddressTripleNoncanon0 h10923 (by simp) hcheck hc0
          exact reEquivSelectorDecodingFailed (cfg := config) hcode hdispatch
            (by simpa only [hc0, false_and, if_false] using
              (decodeAddressTriple (x := "prevOwner") (y := "oldOwner") (z := "newOwner")
                hlen hbig)) hrev
      · have hrev := safeDecodeAddressTripleRevert h10923 (by simp)
          (solcCalldataStaticLenCheckShort (words := 3) hlong (by omega) hsize (by decide))
        exact reEquivSelectorDecodingFailed (cfg := config) hcode hdispatch
          (decodeAddressTripleShort hlong (by omega)) hrev
    · have hrev := safeDecodeAddressTripleRevert h10923 (by simp)
        (solcCalldataStaticLenCheckHuge (words := 3) (by omega) hsize (by decide))
      exact reEquivSelectorDecodingFailed (cfg := config) hcode hdispatch
        (decodeAddressTripleHuge (by omega)) hrev
  · have h1478 := safeRuntime_block_1470_fallthrough (by simp)
      (isZero_eq_zero_of_ne hvalue) h1470
    have hrev := safeRuntime_block_1478 (by simp [safeRuntime_block_1470_fallthrough_stack]) h1478
    exact reEquivSelectorRevert hcode hdispatch hrev fun _ ↦ bodyReverts_nonPayable hvalue

/-- Refinement obligation for `swapOwner` (`swapownerTransition`). -/
theorem safeSwapownerRefines
    (hcode : I.code = safeBytecode)
    (hsize : I.calldata.size < UInt256.size)
    (hdispatch : selectorDispatchMsg contract I.calldata = some swapownerTransition)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor config contract σ σ₀ g A I := by
  obtain ⟨acc, hacc⟩ := Option.ne_none_iff_exists'.1 hexists
  have hex := codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hself := setStorage_initState_self (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  exact safeSwapownerBodyCore hcode hsize hdispatch hexists

end Benchmarks.Safe.V0_cdb2eb5
