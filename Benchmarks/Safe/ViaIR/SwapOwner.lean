import Benchmarks.Safe.ViaIR.Dispatch
import Benchmarks.Safe.ViaIR.IRLengthCheck
import Benchmarks.Safe.ViaIR.SwapOwnerTrace
import Benchmarks.Safe.ViaIR.TripleDecoders
import Benchmarks.Safe.ViaIR.TripleCalldata
import Benchmarks.Safe.ViaIR.Blocks.Runtime_008

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
open Benchmarks.Safe.ViaIR.RuntimeBlocks

namespace Benchmarks.Safe.ViaIR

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
  obtain ⟨k, C, h1184⟩ := safeReachEntry (σ := σ) (σ₀ := σ₀) (A := A)
    (g := Sat256.ofUInt256 g) ⟨0xe318b52b⟩ 24 ⟨1184⟩ hcode hsize hlong hword
    (by native_decide)
  have hlenWord := safeIRArgumentSizeSub hlong hsize
  by_cases hvalue : I.weiValue = ⟨0⟩
  · have h1191 := safeRuntime_block_1184_fallthrough (by simp) hvalue h1184
    simp only [safeRuntime_block_1184_fallthrough_stack] at h1191
    by_cases hbig : I.calldata.size < 2 ^ 255 + 4
    · by_cases hlen : 100 ≤ I.calldata.size
      · have h1203 := safeRuntime_block_1191_fallthrough (by simp)
          (by rw [hlenWord]; exact solcCalldataStaticLenCheckOk (words := 3) hlen hbig hsize) h1191
        by_cases hc0 : (calldataWord I.calldata 4).toNat < EVM.addressModulus
        · by_cases hc1 : (calldataWord I.calldata 36).toNat < EVM.addressModulus
          · by_cases hc2 : (calldataWord I.calldata 68).toNat < EVM.addressModulus
            · obtain ⟨_, _, h1227⟩ := safeDecodeAddressTriple h1203 (by simp) hc0 hc1 hc2
              have h9325 := safeRuntime_block_1227 (by simp) (by jump_dest) h1227
              have hdec : config.externalABI.decodeCalldata?
                  (swapownerTransition.params.map Param.name)
                  (transitionSignature swapownerTransition).paramTypes I.calldata =
                  some (swapOwnerArgs (calldataWord I.calldata 4) (calldataWord I.calldata 36)
                    (calldataWord I.calldata 68)) := by
                simpa only [hc0, hc1, hc2, and_self, if_true] using
                  (decodeAddressTriple (x := "prevOwner") (y := "oldOwner") (z := "newOwner")
                    hlen hbig)
              by_cases hauth : I.source = I.codeOwner
              · obtain ⟨_, _, h1236⟩ := safeAuthorizedTrace h9325 (by simp) hauth (by jump_dest)
                have h9379 := safeRuntime_block_1236 (by simp) (by jump_dest) h1236
                let evm := initState σ σ₀ (.ofUInt256 g) A I
                have hex' : CodeOwnerExists evm := hex
                have hself' : evm.setStorage acc.storage = evm := hself
                have hmap : ∀ s, (evm.setStorage s).accountMap =
                    σ.insert I.codeOwner { acc with storage := s } :=
                  fun s ↦ setStorage_initState_accountMap hacc s
                let prev := calldataWord I.calldata 4
                let old := calldataWord I.calldata 36
                let new := calldataWord I.calldata 68
                change RD safeBytecode I (.ofUInt256 g) evm ⟨9379⟩
                  [new, ⟨1245⟩, old, prev, new, ⟨0⟩] _ _ _ σ _ _ at h9379
                by_cases hvn : validOwner σ I new
                · by_cases he : ownerLinkAt σ I new = ⟨0⟩
                  · have he' : ownerLink acc.storage new = ⟨0⟩ := by
                      rw [← ownerLinkAt_of_get? hacc]; exact he
                    obtain ⟨mem₁, aw₁, k₁, C₁, hm₁, h64₁, h1245⟩ := safeCanAddOwnerTrace h9379
                      (by simp) hc2 solcFreePtrMem_size solcFreePtrMem_read64 hvn he (by jump_dest)
                    have h10772 := safeRuntime_block_1245 (by simp) (by jump_dest) h1245
                    by_cases hvo : validOwner σ I old
                    · by_cases hl : ownerLinkAt σ I prev = old
                      · have hl' : ownerLink acc.storage prev = old := by
                            rw [← ownerLinkAt_of_get? hacc]; exact hl
                        obtain ⟨mem₂, aw₂, k₂, C₂, hm₂, _, h1255⟩ := safeCanRemoveOwnerTrace h10772
                          (by simp) hc0 hc1 hm₁ h64₁ hvo hl (by jump_dest)
                        cases hperm : I.perm with
                        | false =>
                            have hstatic := safeSwapOwnerTraceStatic h1255 (by simp) hperm
                            have hbody := safeSwapOwnerSourceStatic hex' acc.storage prev old new
                              hc0 hc1 hc2 hvalue hauth hvn he' hvo hl' hperm
                            rw [hself'] at hbody
                            exact RDstatic.reEquivElim hcode hstatic fun hΞ ↦
                              reEquivSelectorExecution hdispatch hdec hbody (.staticHalt hΞ rfl)
                        | true =>
                            have hret := safeSwapOwnerTrace h1255 (by simp) hm₂ hc0 hc1 hc2 hperm
                            have hbody := safeSwapOwnerSource (hperm := hperm) hex' acc.storage prev
                              old new hc0 hc1 hc2 hvalue hauth hvn he' hvo hl'
                            rw [hself'] at hbody
                            refine reEquivReturnElim hcode hret fun _ _ hsuccess ↦ ?_
                            exact reEquivSelectorExecution hdispatch hdec hbody
                              (.success hsuccess rfl
                                (by rw [hmap]; exact safeSwapOwnerAccounts hacc prev old new)
                                (.abi (.fallthrough rfl rfl encodeReturnValues_nil)))
                      · have hrev := safeCanRemoveOwnerTraceUnlinked h10772 (by simp)
                          hc0 hc1 hm₁ hvo hl
                        have hbody := safeSwapOwnerSourceRemoveRevert evm (storage_initState hacc) prev old new
                          hc2 hvalue hauth hvn he'
                          (safeCanRemoveOwnerSourceUnlinked evm (storage_initState hacc) prev old hc0
                            hc1 hvo (by rwa [← ownerLinkAt_of_get? hacc]))
                        exact RDrev.reEquivElim hcode hrev fun _ _ hΞ ↦
                          reEquivSelectorExecution hdispatch hdec hbody (.revert hΞ rfl)
                    · have hrev := safeCanRemoveOwnerTraceInvalid h10772 (by simp) hc1
                        (by omega) hvo
                      have hbody := safeSwapOwnerSourceRemoveRevert evm (storage_initState hacc) prev old new
                        hc2 hvalue hauth hvn he' (safeCanRemoveOwnerSourceInvalid evm prev old hc1 hvo)
                      exact RDrev.reEquivElim hcode hrev fun _ _ hΞ ↦
                        reEquivSelectorExecution hdispatch hdec hbody (.revert hΞ rfl)
                  · have hrev := safeCanAddOwnerTraceExisting h9379 (by simp) hc2
                      solcFreePtrMem_size hvn he
                    have hbody := safeSwapOwnerSourceAddRevert evm prev old new hvalue hauth
                      (safeCanAddOwnerSourceExisting evm (storage_initState hacc) new hc2 hvn
                        (by rwa [← ownerLinkAt_of_get? hacc]))
                    exact RDrev.reEquivElim hcode hrev fun _ _ hΞ ↦
                      reEquivSelectorExecution hdispatch hdec hbody (.revert hΞ rfl)
                · have hrev := safeCanAddOwnerTraceInvalid h9379 (by simp) hc2
                    (by rw [solcFreePtrMem_size]; omega) hvn
                  have hbody := safeSwapOwnerSourceAddRevert evm prev old new hvalue hauth
                    (safeCanAddOwnerSourceInvalid evm new hc2 hvn)
                  exact RDrev.reEquivElim hcode hrev fun _ _ hΞ ↦
                    reEquivSelectorExecution hdispatch hdec hbody (.revert hΞ rfl)
              · have hrev := safeUnauthorizedTrace h9325
                  (by simp [safeRuntime_block_1227_stack]) hauth
                exact reEquivSelectorRevert hcode hdispatch hrev fun locals ↦
                  safeSwapOwnerSourceUnauthorized _ locals hvalue hauth
            · have hrev := safeDecodeAddressTripleNoncanon2 h1203 (by simp) hc0 hc1 hc2
              exact reEquivSelectorDecodingFailed (cfg := config) hcode hdispatch
                (by simpa only [hc0, hc1, hc2, and_false, if_false] using
                  (decodeAddressTriple (x := "prevOwner") (y := "oldOwner") (z := "newOwner")
                    hlen hbig)) hrev
          · have hrev := safeDecodeAddressTripleNoncanon1 h1203 (by simp) hc0 hc1
            exact reEquivSelectorDecodingFailed (cfg := config) hcode hdispatch
              (by simpa only [hc0, hc1, false_and, and_false, if_false] using
                (decodeAddressTriple (x := "prevOwner") (y := "oldOwner") (z := "newOwner")
                  hlen hbig)) hrev
        · have hrev := safeDecodeAddressTripleNoncanon0 h1203 (by simp) hc0
          exact reEquivSelectorDecodingFailed (cfg := config) hcode hdispatch
            (by simpa only [hc0, false_and, if_false] using
              (decodeAddressTriple (x := "prevOwner") (y := "oldOwner") (z := "newOwner")
                hlen hbig)) hrev
      · have h589 := safeRuntime_block_1191_taken (by simp)
          (by
            rw [hlenWord]
            change UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩)
              (UInt256.ofNat (32 * 3)) ≠ ⟨0⟩
            rw [solcCalldataStaticLenCheckShort (words := 3) hlong (by omega) hsize (by decide)]
            decide) (by jump_dest) h1191
        have hrev := safeRuntime_block_589 (by simp) h589
        exact reEquivSelectorDecodingFailed (cfg := config) hcode hdispatch
          (decodeAddressTripleShort hlong (by omega)) hrev
    · have h589 := safeRuntime_block_1191_taken (by simp)
        (by
          rw [hlenWord]
          change UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩)
            (UInt256.ofNat (32 * 3)) ≠ ⟨0⟩
          rw [solcCalldataStaticLenCheckHuge (words := 3) (by omega) hsize (by decide)]
          decide) (by jump_dest) h1191
      have hrev := safeRuntime_block_589 (by simp) h589
      exact reEquivSelectorDecodingFailed (cfg := config) hcode hdispatch
        (decodeAddressTripleHuge (by omega)) hrev
  · have h589 := safeRuntime_block_1184_taken (by simp) hvalue (by jump_dest) h1184
    have hrev := safeRuntime_block_589 (by simp) h589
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

end Benchmarks.Safe.ViaIR
