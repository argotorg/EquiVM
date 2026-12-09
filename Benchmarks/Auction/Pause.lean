import Benchmarks.Auction.PauseRoutine
import Benchmarks.Auction.OwnershipRoutine

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 100000

namespace Auction

theorem pauseBodySplit {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (ho : solcSourceWord evm₀.executionEnv = ownerWordOf s)
    (hp : pausedWordOf s = ⟨0⟩) :
    (evm₀.executionEnv.perm = true → ExecTransitionBody auctionConfig auctionContract
      (evm₀.setStorage s) ∅ pauseTransition.body
      (.returned { contract := auctionContract, locals := ∅ }
        (evm₀.setStorage (pauseSlots s)) none)) ∧
      (evm₀.executionEnv.perm = false →
        ExecTransitionBody auctionConfig auctionContract (evm₀.setStorage s) ∅
          pauseTransition.body .staticViolation) := by
  have hwv' : (evm₀.setStorage s).executionEnv.weiValue = ⟨0⟩ := by
    simpa only [setStorage_executionEnv] using hwv
  have hprefix {result : ExecResult}
      (htail : ExecBlock auctionConfig { contract := auctionContract, locals := ∅ }
        (evm₀.setStorage s) (pauseTransition.body.drop 2) result) :
      ExecBlock auctionConfig { contract := auctionContract, locals := ∅ }
        (evm₀.setStorage s) pauseTransition.body result :=
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv'))
      (ExecBlock.consNormal (ExecStmt.requireTrue
        (evalOwnerEq_true (evm₀.setStorage s) ∅ (by simp)
          (by rw [storage_setStorage hex, setStorage_executionEnv]; exact ho))) htail)
  have hblock := pauseBlockSplit (evm₀.setStorage s) ∅ (by simp)
    (by rw [storage_setStorage hex]; exact hp)
  rw [storage_setStorage hex, setStorage_setStorage, setStorage_executionEnv] at hblock
  exact ⟨fun hperm ↦ ExecFuncBody.execBlockOK (hprefix (hblock.1 hperm)),
    fun hperm ↦ ExecFuncBody.execBlockStatic (hprefix (hblock.2 hperm))⟩

theorem pauseBody {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (ho : solcSourceWord evm₀.executionEnv = ownerWordOf s)
    (hp : pausedWordOf s = ⟨0⟩)
    (hperm : evm₀.executionEnv.perm = true) :
    ExecTransitionBody auctionConfig auctionContract (evm₀.setStorage s) ∅
      pauseTransition.body
      (.returned { contract := auctionContract, locals := ∅ }
        (evm₀.setStorage (pauseSlots s)) none) :=
  (pauseBodySplit hex s hwv ho hp).1 hperm

theorem pauseBodyAlreadyPaused (evm : EVM.State)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (ho : solcSourceWord evm.executionEnv = ownerWordOf evm.storage)
    (hp : pausedWordOf evm.storage ≠ ⟨0⟩) :
    ExecTransitionBody auctionConfig auctionContract evm ∅ pauseTransition.body .reverted := by
  apply ExecFuncBody.execBlockRevert
  exact ((ABlock.start.requireStep (evalCallvalueEq_true hwv)).requireStep
    (evalOwnerEq_true evm ∅ (by simp) ho)).run (pauseBlockReverts evm ∅ (by simp) hp)

theorem pauseBodyCore {σ σ₀ A I} {g : UInt256}
    (hcode : I.code = auctionBytecode) (_hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I (entryBytes 10))
    (hreach : EntryReached 10 σ σ₀ A I g)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor auctionConfig auctionContract σ σ₀ g A I := by
  obtain ⟨acc, hacc⟩ := Option.ne_none_iff_exists'.1 hexists
  have hex := codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hself := setStorage_initState_self (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  by_cases hwv : I.weiValue = ⟨0⟩
  · have hd := dispatchEntry 10 hsel
    have hsz := calldata_size_ge_of_selIs I (entryBytes 10) (entryBytes_size 10) hsel
    have hdec : auctionConfig.externalABI.decodeCalldata?
        (pauseTransition.params.map Param.name)
        (transitionSignature pauseTransition).paramTypes I.calldata = some ∅ :=
      decodeCalldata_empty_ok hsz
    obtain ⟨_, _, rd685⟩ := hreach
    obtain ⟨_, _, rd698⟩ := entryGuardZero 10 (by decide) rd685 hwv
    have rd2080 := evm_run rd698 with [push2 ⟨413⟩, push2 ⟨2080⟩, jump (by jump_dest)]
    by_cases ho : solcSourceWord I = ownerWord σ I
    · obtain ⟨_, _, rd2122⟩ := ownerAllowed 4 rd2080 ho (by evm_ov)
      have rd3655 := evm_run rd2122 with [
        jumpdest, push2 ⟨1163⟩, push2 ⟨3655⟩, jump (by jump_dest) ]
      by_cases hp : pausedWord σ I = ⟨0⟩
      · have hoS : solcSourceWord I = ownerWordOf acc.storage := by
          rw [← ownerWord_of_get? hacc]; exact ho
        have hpS : pausedWordOf acc.storage = ⟨0⟩ := by
          rw [← pausedWord_of_get? hacc]; exact hp
        rcases pauseRoutineOkSplit rd3655 hp (by jump_dest) (by evm_ov) with
          ⟨_hperm, _, _, rd1163⟩ | ⟨hperm, hstatic⟩
        swap
        · have hs := (pauseBodySplit hex acc.storage hwv hoS hpS).2 hperm
          rw [hself] at hs
          exact hstatic.reEquivStaticHalt hcode hd hdec hs
        obtain ⟨_, _, rd413⟩ := auctionInternalReturn rd1163 (by jump_dest) (by evm_ov)
        have hbody := pauseBody (hperm := _hperm) hex acc.storage hwv hoS hpS
        rw [hself] at hbody
        exact (auctionStop rd413 (by evm_ov)).reEquivExecutionGen
          hcode hd hdec hbody
          (by rw [sstoreAccountMap_of_get? hacc, setStorage_initState_accountMap hacc,
            solcSlotWord_of_get? hacc]; rfl)
          (.fallthrough rfl rfl (by native_decide))
      · have hbody := pauseBodyAlreadyPaused
          (initState σ σ₀ (Sat256.ofUInt256 g) A I) hwv
          (by rw [ownerWordOf_initState]; exact ho)
          (by rw [pausedWordOf_initState]; exact hp)
        exact (pauseRoutineRevert rd3655 hp (by evm_ov)).reEquivExecutionRevert
          hcode hd hdec hbody
    · have hbody : ExecTransitionBody auctionConfig auctionContract
          (initState σ σ₀ (Sat256.ofUInt256 g) A I) ∅
          pauseTransition.body .reverted := by
        apply ownerBodyReverts _ _ _ hwv
        · rw [ownerWordOf_initState]; exact ho
        · simp
      exact (ownerDenied 4 rd2080 ho (by evm_ov)).reEquivExecutionRevert hcode hd hdec hbody
  · exact entryNonpayableRevert 10 (by decide) hcode hsel hreach hwv

end Auction
