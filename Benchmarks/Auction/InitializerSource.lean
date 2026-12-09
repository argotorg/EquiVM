import Reasoning.Storage
import Benchmarks.Auction.InitializerStorage
import Benchmarks.Auction.SetterSource

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace Auction

def initializeTopOf (s : SlotMap) : Bool :=
  decide (initializingWordOf s = ⟨0⟩)


theorem readInitializing (evm : EVM.State) (locals : Store)
    (hbase : locals.get? "_initializing" = none) :
    evalExpr? auctionConfig { contract := auctionContract, locals := locals } evm
      (.storage initializingRef) = .ok (.bool (!initializeTopOf evm.storage)) := by
  rw [initializingRef, scalarRead evm locals "_initializing" .bool (auctionBoolLocAt ⟨0⟩ 1)
    hbase (by native_decide) rfl, loadBoolAt, wordToElemBool]
  rfl

theorem readNotInitializing (evm : EVM.State) (locals : Store)
    (hbase : locals.get? "_initializing" = none) :
    evalExpr? auctionConfig { contract := auctionContract, locals := locals } evm
      (.unary .not (.storage initializingRef)) = .ok (.bool (initializeTopOf evm.storage)) := by
  simp only [evalExpr?, readInitializing evm locals hbase, EvalResult.bind, bind,
    evalUnaryOp?, EvalResult.ofOption, Bool.not_not]

theorem readInitialized (evm : EVM.State) (locals : Store)
    (hbase : locals.get? "_initialized" = none) :
    evalExpr? auctionConfig { contract := auctionContract, locals := locals } evm
      (.storage initializedRef) =
      .ok (.bool (!decide (initializedWordOf evm.storage = ⟨0⟩))) := by
  rw [initializedRef, scalarRead evm locals "_initialized" .bool (auctionBoolLoc ⟨0⟩)
    hbase (by native_decide) rfl, loadBool, wordToElemBool]
  rfl

theorem evalInitializerGuardTrue (evm : EVM.State) (locals : Store)
    (hi : locals.get? "_initializing" = none) (hz : locals.get? "_initialized" = none)
    (hg : initializingWordOf evm.storage ≠ ⟨0⟩ ∨
      initializedWordOf evm.storage = ⟨0⟩) :
    evalExpr? auctionConfig { contract := auctionContract, locals := locals } evm
      (.binary .or (.storage initializingRef) (.unary .not (.storage initializedRef))) =
      .ok (.bool true) := by
  by_cases ht : initializingWordOf evm.storage = ⟨0⟩
  · have hzero := hg.resolve_left (not_not_intro ht)
    simp only [evalExpr?, readInitializing evm locals hi, readInitialized evm locals hz,
      initializeTopOf, ht, hzero, decide_true, Bool.not_true, EvalResult.bind, bind,
      evalUnaryOp?, EvalResult.ofOption, Bool.not_false, pure]
  · simp only [evalExpr?, readInitializing evm locals hi, initializeTopOf, ht, decide_false,
      Bool.not_false, EvalResult.bind, bind, pure]

theorem evalInitializerGuardFalse (evm : EVM.State) (locals : Store)
    (hi : locals.get? "_initializing" = none) (hz : locals.get? "_initialized" = none)
    (ht : initializingWordOf evm.storage = ⟨0⟩)
    (hd : initializedWordOf evm.storage ≠ ⟨0⟩) :
    evalExpr? auctionConfig { contract := auctionContract, locals := locals } evm
      (.binary .or (.storage initializingRef) (.unary .not (.storage initializedRef))) =
      .ok (.bool false) := by
  simp only [evalExpr?, readInitializing evm locals hi, readInitialized evm locals hz,
    initializeTopOf, ht, hd, decide_true, decide_false, Bool.not_true, Bool.not_false,
    EvalResult.bind, bind, evalUnaryOp?, EvalResult.ofOption, pure]

def setInitializingSlots (s : SlotMap) (value : Bool) : SlotMap :=
  s.store ⟨0⟩ (setBoolOffset1Word (s.load ⟨0⟩) value)

def setInitializedSlots (s : SlotMap) : SlotMap :=
  s.store ⟨0⟩
    (UInt256.lor (UInt256.land (s.load ⟨0⟩) (UInt256.lnot ⟨255⟩)) ⟨1⟩)

/-- The storage map after the top-level entry of the `initializer` modifier. -/
def initializerEnteredSlots (s : SlotMap) : SlotMap :=
  if initializeTopOf s then setInitializedSlots (setInitializingSlots s true) else s

theorem assignInitializing {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (locals : Store) (value : Bool)
    (hbase : locals.get? "_initializing" = none) :
    assignStorageRef? auctionConfig { contract := auctionContract, locals := locals }
      (evm₀.setStorage s) .storage initializingRef (.bool value) =
      .ok ({ contract := auctionContract, locals := locals },
        evm₀.setStorage (setInitializingSlots s value)) :=
  scalarWrite (evm₀.setStorage s) _ locals "_initializing" (.elem .bool)
    (auctionBoolLocAt ⟨0⟩ 1) _ hbase (by native_decide) rfl (by exact Or.inl ⟨_, rfl⟩)
    (storageLocStore_threaded hex (storageLocStore_bool_offset1 s ⟨0⟩ value))

theorem assignInitialized {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (locals : Store) (hbase : locals.get? "_initialized" = none) :
    assignStorageRef? auctionConfig { contract := auctionContract, locals := locals }
      (evm₀.setStorage s) .storage initializedRef (.bool true) =
      .ok ({ contract := auctionContract, locals := locals },
        evm₀.setStorage (setInitializedSlots s)) :=
  scalarWrite (evm₀.setStorage s) _ locals "_initialized" (.elem .bool)
    (auctionBoolLoc ⟨0⟩) _ hbase (by native_decide) rfl (by exact Or.inl ⟨_, rfl⟩)
    (storageLocStore_threaded hex (storageLocStore_bool_true_offset0 s ⟨0⟩))

theorem initializerBeginSourceSplit {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀)
    (s : SlotMap) (locals : Store)
    (hi : locals.get? "_initializing" = none) (hz : locals.get? "_initialized" = none)
    (ht : locals.get? "isTopLevelCall" = some (.bool (initializeTopOf s))) :
    ((initializeTopOf s = true → evm₀.executionEnv.perm = true) →
      ExecStmt auctionConfig { contract := auctionContract, locals := locals }
      (evm₀.setStorage s)
      (.ite (.var "isTopLevelCall")
        [.assign .storage initializingRef (.boolLit true),
          .assign .storage initializedRef (.boolLit true)] [])
      (.ok { contract := auctionContract, locals := locals }
        (evm₀.setStorage (initializerEnteredSlots s)))) ∧
      (evm₀.executionEnv.perm = false → initializeTopOf s = true →
        ExecStmt auctionConfig { contract := auctionContract, locals := locals }
          (evm₀.setStorage s)
          (.ite (.var "isTopLevelCall")
            [.assign .storage initializingRef (.boolLit true),
              .assign .storage initializedRef (.boolLit true)] []) .staticViolation) := by
  have hcond : evalExpr? auctionConfig { contract := auctionContract, locals := locals }
      (evm₀.setStorage s) (.var "isTopLevelCall") = .ok (.bool (initializeTopOf s)) := by
    simp only [evalExpr?, ht, EvalResult.ofOption]
  have hvalue : ∀ evm : EVM.State,
      evalExpr? auctionConfig { contract := auctionContract, locals := locals }
        evm (.boolLit true) = .ok (.bool true) := by
    intro evm; simp only [evalExpr?, pure]
  have hassign := assignInitializing hex s locals true hi
  constructor
  · intro hperm
    by_cases hb : initializeTopOf s = true
    · rw [initializerEnteredSlots, if_pos hb]
      apply ExecStmt.iteTrue (by simpa only [hb] using hcond)
      apply ExecBlock.consNormal (ExecStmt.assign
        (hperm := Or.inr (by simpa only [setStorage_executionEnv] using hperm hb))
        (hvalue _) hassign)
      exact assignStorageBlock (hvalue _)
        (assignInitialized hex (setInitializingSlots s true) locals hz)
        (by simpa only [setStorage_executionEnv] using hperm hb)
    · rw [initializerEnteredSlots, if_neg hb]
      have hf : initializeTopOf s = false := Bool.eq_false_iff.mpr hb
      exact ExecStmt.iteFalse (by simpa only [hf] using hcond) ExecBlock.nil
  · intro hperm htop
    exact ExecStmt.iteTrue (by simpa only [htop] using hcond)
      (ExecBlock.consStatic (ExecStmt.assignStatic (hvalue _) hassign
        (by simpa only [setStorage_executionEnv] using hperm)))

end Auction
