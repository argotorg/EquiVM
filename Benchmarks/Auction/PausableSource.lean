import Benchmarks.Auction.SetterSource

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace Auction

def pausedWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.land (solcSlotWord σ I ⟨51⟩) ⟨255⟩

def pauseWord (old : UInt256) : UInt256 :=
  UInt256.lor (UInt256.land old (UInt256.lnot ⟨255⟩)) ⟨1⟩

/-- The `_paused` byte of a storage map. -/
def pausedWordOf (s : SlotMap) : UInt256 :=
  UInt256.land (s.load ⟨51⟩) ⟨255⟩

/-- The storage map after `_paused = true`. -/
def pauseSlots (s : SlotMap) : SlotMap :=
  s.store ⟨51⟩ (pauseWord (s.load ⟨51⟩))

theorem pausedWord_of_get? {σ : AccountMap} {I : ExecutionEnv} {acc : Account}
    (hacc : σ.get? I.codeOwner = some acc) : pausedWord σ I = pausedWordOf acc.storage := by
  unfold pausedWord pausedWordOf
  rw [solcSlotWord_of_get? hacc]

theorem pausedWordOf_source {s0 : EVM.State} {I : ExecutionEnv} {σ : AccountMap}
    {evm : EVM.State} (hs : SourceState s0 I σ evm) :
    pausedWordOf evm.storage = pausedWord σ I := by
  unfold pausedWord pausedWordOf
  rw [hs.slotRead]

theorem pausedWordOf_initState (σ σ₀ : AccountMap) (g : Sat256) (A : Substate)
    (I : ExecutionEnv) :
    pausedWordOf (initState σ σ₀ g A I).storage = pausedWord σ I := by
  unfold pausedWord pausedWordOf
  rw [storage_initState_load]

theorem readPausedFalse (evm : EVM.State) (locals : Store)
    (hbase : locals.get? "_paused" = none)
    (hp : pausedWordOf evm.storage = ⟨0⟩) :
    evalExpr? auctionConfig { contract := auctionContract, locals := locals } evm
      (.storage pausedRef) = .ok (.bool false) := by
  rw [pausedRef, scalarRead evm locals "_paused" .bool (auctionBoolLoc ⟨51⟩)
    hbase (by native_decide) rfl]
  exact congrArg EvalResult.ok (storageLocLoad_bool_offset0_false _ ⟨51⟩ hp)

theorem readPausedTrue (evm : EVM.State) (locals : Store)
    (hbase : locals.get? "_paused" = none)
    (hp : pausedWordOf evm.storage ≠ ⟨0⟩) :
    evalExpr? auctionConfig { contract := auctionContract, locals := locals } evm
      (.storage pausedRef) = .ok (.bool true) := by
  rw [pausedRef, scalarRead evm locals "_paused" .bool (auctionBoolLoc ⟨51⟩)
    hbase (by native_decide) rfl]
  exact congrArg EvalResult.ok (storageLocLoad_bool_offset0_true _ ⟨51⟩ hp)

theorem readNotPausedTrue (evm : EVM.State) (locals : Store)
    (hbase : locals.get? "_paused" = none)
    (hp : pausedWordOf evm.storage = ⟨0⟩) :
    evalExpr? auctionConfig { contract := auctionContract, locals := locals } evm
      (.unary .not (.storage pausedRef)) = .ok (.bool true) := by
  simp only [evalExpr?, readPausedFalse evm locals hbase hp, EvalResult.bind, bind,
    evalUnaryOp?, EvalResult.ofOption, Bool.not_false]

theorem readNotPausedFalse (evm : EVM.State) (locals : Store)
    (hbase : locals.get? "_paused" = none)
    (hp : pausedWordOf evm.storage ≠ ⟨0⟩) :
    evalExpr? auctionConfig { contract := auctionContract, locals := locals } evm
      (.unary .not (.storage pausedRef)) = .ok (.bool false) := by
  simp only [evalExpr?, readPausedTrue evm locals hbase hp, EvalResult.bind, bind,
    evalUnaryOp?, EvalResult.ofOption, Bool.not_true]

theorem pauseBlockSplit (evm : EVM.State) (locals : Store)
    (hbase : locals.get? "_paused" = none)
    (hp : pausedWordOf evm.storage = ⟨0⟩) :
    (evm.executionEnv.perm = true → ExecBlock auctionConfig
      { contract := auctionContract, locals := locals } evm
      [.require (.unary .not (.storage pausedRef)), .assign .storage pausedRef (.boolLit true)]
      (.ok { contract := auctionContract, locals := locals }
        (evm.setStorage (pauseSlots evm.storage)))) ∧
      (evm.executionEnv.perm = false →
        ExecBlock auctionConfig { contract := auctionContract, locals := locals } evm
        [.require (.unary .not (.storage pausedRef)), .assign .storage pausedRef (.boolLit true)]
        .staticViolation) := by
  have hguard := readNotPausedTrue evm locals hbase hp
  have hvalue : evalExpr? auctionConfig { contract := auctionContract, locals := locals }
      evm (.boolLit true) = .ok (.bool true) := by
    simp only [evalExpr?, pure]
  have hassign := scalarWrite evm _ locals "_paused" (.elem .bool)
    (auctionBoolLoc ⟨51⟩) (.bool true) hbase (by native_decide) rfl (by exact Or.inl ⟨_, rfl⟩)
    (storageLocStore_plain (storageLocStore_bool_true_offset0 evm.storage ⟨51⟩))
  exact ⟨fun hperm ↦ ExecBlock.consNormal (ExecStmt.requireTrue hguard)
      (assignStorageBlock hvalue hassign hperm),
    fun hperm ↦ ExecBlock.consNormal (ExecStmt.requireTrue hguard)
      (ExecBlock.consStatic (ExecStmt.assignStatic hvalue hassign hperm))⟩

theorem pauseBlockPlain (evm : EVM.State) (locals : Store)
    (hbase : locals.get? "_paused" = none)
    (hp : pausedWordOf evm.storage = ⟨0⟩) (hperm : evm.executionEnv.perm = true) :
    ExecBlock auctionConfig { contract := auctionContract, locals := locals } evm
      [.require (.unary .not (.storage pausedRef)), .assign .storage pausedRef (.boolLit true)]
      (.ok { contract := auctionContract, locals := locals }
        (evm.setStorage (pauseSlots evm.storage))) :=
  (pauseBlockSplit evm locals hbase hp).1 hperm

theorem pauseBlock {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (locals : Store) (hbase : locals.get? "_paused" = none)
    (hp : pausedWordOf s = ⟨0⟩) (hperm : evm₀.executionEnv.perm = true) :
    ExecBlock auctionConfig { contract := auctionContract, locals := locals }
      (evm₀.setStorage s)
      [.require (.unary .not (.storage pausedRef)), .assign .storage pausedRef (.boolLit true)]
      (.ok { contract := auctionContract, locals := locals }
        (evm₀.setStorage (pauseSlots s))) := by
  have h := pauseBlockPlain (evm₀.setStorage s) locals hbase
    (by rw [storage_setStorage hex]; exact hp) (by rw [setStorage_executionEnv]; exact hperm)
  rwa [storage_setStorage hex, setStorage_setStorage] at h

theorem pauseBlockReverts (evm : EVM.State) (locals : Store)
    (hbase : locals.get? "_paused" = none)
    (hp : pausedWordOf evm.storage ≠ ⟨0⟩) :
    ExecBlock auctionConfig { contract := auctionContract, locals := locals } evm
      [.require (.unary .not (.storage pausedRef)), .assign .storage pausedRef (.boolLit true)]
      .reverted :=
  ExecBlock.consRevert (ExecStmt.requireFalse (readNotPausedFalse evm locals hbase hp))

end Auction
