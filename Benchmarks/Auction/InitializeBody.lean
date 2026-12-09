import Benchmarks.Auction.InitializeSourceStores

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 100000

namespace Auction

def initializePrefixStatements : List Stmt :=
  [nonpayable,
    .require (.binary .or (.storage initializingRef) (.unary .not (.storage initializedRef))),
    .letDecl "isTopLevelCall" (some boolTy) (.unary .not (.storage initializingRef)),
    .ite (.var "isTopLevelCall")
      [.assign .storage initializingRef (.boolLit true),
        .assign .storage initializedRef (.boolLit true)] []]

theorem initializePrefixSourceSplit {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀)
    (s : SlotMap) (args : InitializeArgs)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (hg : initializingWordOf s ≠ ⟨0⟩ ∨ initializedWordOf s = ⟨0⟩) :
    ((initializeTopOf s = true → evm₀.executionEnv.perm = true) →
      ExecBlock auctionConfig { contract := auctionContract, locals := args.locals }
      (evm₀.setStorage s) initializePrefixStatements
      (.ok { contract := auctionContract, locals := args.bodyLocals (initializeTopOf s) }
        (evm₀.setStorage (initializerEnteredSlots s)))) ∧
      (evm₀.executionEnv.perm = false → initializeTopOf s = true →
        ExecBlock auctionConfig { contract := auctionContract, locals := args.locals }
          (evm₀.setStorage s) initializePrefixStatements .staticViolation) := by
  have hwv' : (evm₀.setStorage s).executionEnv.weiValue = ⟨0⟩ := by
    simpa only [setStorage_executionEnv] using hwv
  have hbegin := initializerBeginSourceSplit hex s (args.bodyLocals (initializeTopOf s))
    (by simp [InitializeArgs.bodyLocals, InitializeArgs.locals])
    (by simp [InitializeArgs.bodyLocals, InitializeArgs.locals])
    (by simp [InitializeArgs.bodyLocals])
  have hprefix {result : ExecResult}
      (htail : ExecBlock auctionConfig
        { contract := auctionContract, locals := args.bodyLocals (initializeTopOf s) }
        (evm₀.setStorage s) (initializePrefixStatements.drop 3) result) :
      ExecBlock auctionConfig { contract := auctionContract, locals := args.locals }
        (evm₀.setStorage s) initializePrefixStatements result := by
    apply ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv'))
    apply ExecBlock.consNormal (ExecStmt.requireTrue
      (evalInitializerGuardTrue (evm₀.setStorage s) args.locals
        (by simp [InitializeArgs.locals]) (by simp [InitializeArgs.locals])
        (by rw [storage_setStorage hex]; exact hg)))
    apply ExecBlock.consNormal (ExecStmt.letDecl
      (by
        have h := readNotInitializing (evm₀.setStorage s) args.locals
          (by simp [InitializeArgs.locals])
        rw [storage_setStorage hex] at h
        exact h))
    exact htail
  exact ⟨fun hperm ↦ hprefix (ExecBlock.consNormal (hbegin.1 hperm) ExecBlock.nil),
    fun hperm htop ↦ hprefix (ExecBlock.consStatic (hbegin.2 hperm htop))⟩

theorem initializePrefixSource {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀)
    (s : SlotMap) (args : InitializeArgs)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (hg : initializingWordOf s ≠ ⟨0⟩ ∨ initializedWordOf s = ⟨0⟩)
    (hperm : evm₀.executionEnv.perm = true) :
    ExecBlock auctionConfig { contract := auctionContract, locals := args.locals }
      (evm₀.setStorage s) initializePrefixStatements
      (.ok { contract := auctionContract, locals := args.bodyLocals (initializeTopOf s) }
        (evm₀.setStorage (initializerEnteredSlots s))) :=
  (initializePrefixSourceSplit hex s args hwv hg).1 (fun _ ↦ hperm)

theorem initializeBody {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (args : InitializeArgs)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩) (hc : args.canonical)
    (hg : initializingWordOf s ≠ ⟨0⟩ ∨ initializedWordOf s = ⟨0⟩)
    (hperm : evm₀.executionEnv.perm = true) :
    ExecTransitionBody auctionConfig auctionContract (evm₀.setStorage s)
      args.locals initializeTransition.body
      (.returned { contract := auctionContract, locals := args.bodyLocals (initializeTopOf s) }
        (evm₀.setStorage (initializeFinalSlots args evm₀.executionEnv s)) none) := by
  have hp := initializePrefixSource hex s args hwv hg hperm
  have hs := initializeSetupSource hex (initializerEnteredSlots s)
    (args.bodyLocals (initializeTopOf s))
    (by simp [InitializeArgs.bodyLocals, InitializeArgs.locals])
    (by simp [InitializeArgs.bodyLocals, InitializeArgs.locals])
    (by simp [InitializeArgs.bodyLocals, InitializeArgs.locals]) hperm
  have hpa := pauseBlock hex (initializeBaseSlots evm₀.executionEnv s)
    (args.bodyLocals (initializeTopOf s))
    (by simp [InitializeArgs.bodyLocals, InitializeArgs.locals])
    (pausedWordOf_initializeBaseSlots _ _) hperm
  have ha := initializeParamsSource hex (initializePausedSlots evm₀.executionEnv s) args
    (initializeTopOf s) hc hperm
  have he := initializerExitSource hex (args.slotWrites (initializePausedSlots evm₀.executionEnv s))
    (args.bodyLocals (initializeTopOf s)) (initializeTopOf s)
    (by simp [InitializeArgs.bodyLocals, InitializeArgs.locals])
    (by simp [InitializeArgs.bodyLocals]) hperm
  exact ExecFuncBody.execBlockOK
    (execBlock_append hp (execBlock_append hs (execBlock_append hpa (execBlock_append ha he))))

theorem initializeBodyStatic {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (args : InitializeArgs)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (hg : initializingWordOf s ≠ ⟨0⟩ ∨ initializedWordOf s = ⟨0⟩)
    (hperm : evm₀.executionEnv.perm = false) :
    ExecTransitionBody auctionConfig auctionContract (evm₀.setStorage s)
      args.locals initializeTransition.body .staticViolation := by
  have hp := initializePrefixSourceSplit hex s args hwv hg
  apply ExecFuncBody.execBlockStatic
  change ExecBlock _ _ _
    (initializePrefixStatements ++ initializeTransition.body.drop 4) .staticViolation
  by_cases htop : initializeTopOf s = true
  · exact execBlock_append_term (hp.2 hperm htop) (by intro _ _ h; cases h)
  · apply execBlock_append (hp.1 (fun hb ↦ (htop hb).elim))
    have hs := initializeSetupSourceSplit hex (initializerEnteredSlots s)
      (args.bodyLocals (initializeTopOf s))
      (by simp [InitializeArgs.bodyLocals, InitializeArgs.locals])
      (by simp [InitializeArgs.bodyLocals, InitializeArgs.locals])
      (by simp [InitializeArgs.bodyLocals, InitializeArgs.locals])
    have hstatic := hs.2 hperm
    change ExecBlock _ _ _
      ([.assign .storage pausedRef (.boolLit false), .assign .storage statusRef notEntered,
        .assign .storage ownerRef sender] ++ initializeTransition.body.drop 7) .staticViolation
    exact execBlock_append_term hstatic (by intro _ _ h; cases h)

theorem initializeBodyReverts (evm : EVM.State) (args : InitializeArgs)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hi : initializingWordOf evm.storage = ⟨0⟩)
    (hz : initializedWordOf evm.storage ≠ ⟨0⟩) :
    ExecTransitionBody auctionConfig auctionContract evm args.locals initializeTransition.body
      .reverted := by
  apply ExecFuncBody.execBlockRevert
  exact nonpayableSecondRequireReverts hwv
    (evalInitializerGuardFalse evm args.locals
      (by simp [InitializeArgs.locals]) (by simp [InitializeArgs.locals]) hi hz)

end Auction
