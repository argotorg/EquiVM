import Benchmarks.Auction.OwnershipRoutine
import Benchmarks.Auction.AddressSource

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 100000

namespace Auction

theorem renounceOwnershipBodySplit {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀)
    (s : SlotMap)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (ho : solcSourceWord evm₀.executionEnv = ownerWordOf s) :
    (evm₀.executionEnv.perm = true → ExecTransitionBody auctionConfig auctionContract
      (evm₀.setStorage s) ∅ renounceOwnershipTransition.body
      (.returned { contract := auctionContract, locals := ∅ }
        (evm₀.setStorage (ownerSlots s ⟨0⟩)) none)) ∧
      (evm₀.executionEnv.perm = false →
        ExecTransitionBody auctionConfig auctionContract (evm₀.setStorage s) ∅
          renounceOwnershipTransition.body .staticViolation) := by
  have hwv' : (evm₀.setStorage s).executionEnv.weiValue = ⟨0⟩ := by
    simpa only [setStorage_executionEnv] using hwv
  have howner := evalOwnerEq_true (evm₀.setStorage s) ∅ (by simp)
    (by rw [storage_setStorage hex, setStorage_executionEnv]; exact ho)
  have hvalue := evalZeroAddr auctionConfig { contract := auctionContract, locals := ∅ }
    (evm₀.setStorage s)
  have hassign := assignOwner hex s ∅ ⟨0⟩ (by simp) (by decide)
  constructor
  · intro hperm
    exact ExecFuncBody.execBlockOK
      (nonpayableRequireAssignStorageBlock hwv' howner hvalue hassign
        (by simpa only [setStorage_executionEnv] using hperm))
  · intro hperm
    exact ExecFuncBody.execBlockStatic
      (nonpayableRequireAssignStorageBlockStatic hwv' howner hvalue hassign
        (by simpa only [setStorage_executionEnv] using hperm))

theorem renounceOwnershipBody {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (ho : solcSourceWord evm₀.executionEnv = ownerWordOf s)
    (hperm : evm₀.executionEnv.perm = true) :
    ExecTransitionBody auctionConfig auctionContract (evm₀.setStorage s) ∅
      renounceOwnershipTransition.body
      (.returned { contract := auctionContract, locals := ∅ }
        (evm₀.setStorage (ownerSlots s ⟨0⟩)) none) :=
  (renounceOwnershipBodySplit hex s hwv ho).1 hperm

theorem renounceOwnershipBodyCore {σ σ₀ A I} {g : UInt256}
    (hcode : I.code = auctionBytecode) (_hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I (entryBytes 8))
    (hreach : EntryReached 8 σ σ₀ A I g)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor auctionConfig auctionContract σ σ₀ g A I := by
  obtain ⟨acc, hacc⟩ := Option.ne_none_iff_exists'.1 hexists
  have hex := codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hself := setStorage_initState_self (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  by_cases hwv : I.weiValue = ⟨0⟩
  · have hd := dispatchEntry 8 hsel
    have hsz := calldata_size_ge_of_selIs I (entryBytes 8) (entryBytes_size 8) hsel
    have hdec : auctionConfig.externalABI.decodeCalldata?
        (renounceOwnershipTransition.params.map Param.name)
        (transitionSignature renounceOwnershipTransition).paramTypes I.calldata = some ∅ :=
      decodeCalldata_empty_ok hsz
    obtain ⟨_, _, rd550⟩ := hreach
    obtain ⟨_, _, rd563⟩ := entryGuardZero 8 (by decide) rd550 hwv
    have rd2029 := evm_run rd563 with [push2 ⟨413⟩, push2 ⟨2029⟩, jump (by jump_dest)]
    by_cases ho : solcSourceWord I = ownerWord σ I
    · have hoS : solcSourceWord I = ownerWordOf acc.storage := by
        rw [← ownerWord_of_get? hacc]; exact ho
      obtain ⟨_, _, rd2071⟩ := ownerAllowed 3 rd2029 ho (by evm_ov)
      have rd3574 := evm_run rd2071 with [
        jumpdest, push2 ⟨1163⟩, push0, push2 ⟨3574⟩, jump (by jump_dest) ]
      rcases transferOwnerRoutineSplit rd3574 (by jump_dest) (by evm_ov) with
        ⟨_hperm, _, _, rd1163⟩ | ⟨hperm, hstatic⟩
      swap
      · have hs := (renounceOwnershipBodySplit hex acc.storage hwv hoS).2 hperm
        rw [hself] at hs
        exact hstatic.reEquivStaticHalt hcode hd hdec hs
      obtain ⟨_, _, rd413⟩ := auctionInternalReturn rd1163 (by jump_dest) (by evm_ov)
      have hbody := renounceOwnershipBody (hperm := _hperm) hex acc.storage hwv hoS
      rw [hself] at hbody
      exact (auctionStop rd413 (by evm_ov)).reEquivExecutionGen
        hcode hd hdec hbody
        (by rw [sstoreAccountMap_of_get? hacc, setStorage_initState_accountMap hacc,
          solcSlotWord_of_get? hacc]; rfl)
        (.fallthrough rfl rfl (by native_decide))
    · have hbody : ExecTransitionBody auctionConfig auctionContract
          (initState σ σ₀ (Sat256.ofUInt256 g) A I) ∅
          renounceOwnershipTransition.body .reverted := by
        apply ownerBodyReverts _ _ _ hwv
        · rw [ownerWordOf_initState]; exact ho
        · simp
      exact (ownerDenied 3 rd2029 ho (by evm_ov)).reEquivExecutionRevert hcode hd hdec hbody
  · exact entryNonpayableRevert 8 (by decide) hcode hsel hreach hwv

end Auction
