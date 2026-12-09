import Benchmarks.Auction.InitializeState

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 100000

namespace Auction

def InitializeArgs.bodyLocals (args : InitializeArgs) (top : Bool) : Store :=
  args.locals.insert "isTopLevelCall" (.bool top)

def initializeParamStatements : List Stmt :=
  [.assign .storage nounsRef (.var "_nouns"),
    .assign .storage wethRef (.var "_weth"),
    .assign .storage timeBufferRef (.var "_timeBuffer"),
    .assign .storage reservePriceRef (.var "_reservePrice"),
    .assign .storage minBidIncRef (.var "_minBidIncrementPercentage"),
    .assign .storage durationRef (.var "_duration")]

theorem initializeParamsSource {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (args : InitializeArgs) (top : Bool)
    (hc : args.canonical)
    (hperm : evm₀.executionEnv.perm = true) :
    ExecBlock auctionConfig { contract := auctionContract, locals := args.bodyLocals top }
      (evm₀.setStorage s) initializeParamStatements
      (.ok { contract := auctionContract, locals := args.bodyLocals top }
        (evm₀.setStorage (args.slotWrites s))) := by
  apply ExecBlock.consNormal (ExecStmt.assign
    (hperm := Or.inr (by simpa only [setStorage_executionEnv] using hperm))
    (value := .address (.ofNat args.nouns.toNat))
    (by simp [evalExpr?, InitializeArgs.bodyLocals, InitializeArgs.locals, EvalResult.ofOption,
      Std.HashMap.getElem_insert])
    (scalarWrite _ _ _ "nouns" (.elem .address) (auctionAddrLoc ⟨201⟩) _
      (by simp [InitializeArgs.bodyLocals, InitializeArgs.locals]) (by native_decide) rfl
      (by exact Or.inl ⟨_, rfl⟩)
      (storageLocStore_threaded hex (storageLocStore_address_offset0 _ ⟨201⟩ args.nouns hc.1))))
  apply ExecBlock.consNormal (ExecStmt.assign
    (hperm := Or.inr (by simpa only [setStorage_executionEnv] using hperm))
    (value := .address (.ofNat args.weth.toNat))
    (by simp [evalExpr?, InitializeArgs.bodyLocals, InitializeArgs.locals, EvalResult.ofOption,
      Std.HashMap.getElem_insert])
    (scalarWrite _ _ _ "weth" (.elem .address) (auctionAddrLoc ⟨202⟩) _
      (by simp [InitializeArgs.bodyLocals, InitializeArgs.locals]) (by native_decide) rfl
      (by exact Or.inl ⟨_, rfl⟩)
      (storageLocStore_threaded hex (storageLocStore_address_offset0 _ ⟨202⟩ args.weth hc.2.1))))
  apply ExecBlock.consNormal (ExecStmt.assign
    (hperm := Or.inr (by simpa only [setStorage_executionEnv] using hperm))
    (value := .int (Int.ofNat args.timeBuffer.toNat))
    (by simp [evalExpr?, InitializeArgs.bodyLocals, InitializeArgs.locals, EvalResult.ofOption,
      Std.HashMap.getElem_insert])
    (scalarWrite _ _ _ "timeBuffer" (.elem (.int uint256Int)) (auctionUint256Loc ⟨203⟩) _
      (by simp [InitializeArgs.bodyLocals, InitializeArgs.locals]) (by native_decide) rfl
      (by exact Or.inl ⟨_, rfl⟩)
      (storageLocStore_threaded hex (storageLocStore_uint256 _ ⟨203⟩ args.timeBuffer))))
  apply ExecBlock.consNormal (ExecStmt.assign
    (hperm := Or.inr (by simpa only [setStorage_executionEnv] using hperm))
    (value := .int (Int.ofNat args.reservePrice.toNat))
    (by simp [evalExpr?, InitializeArgs.bodyLocals, InitializeArgs.locals, EvalResult.ofOption,
      Std.HashMap.getElem_insert])
    (scalarWrite _ _ _ "reservePrice" (.elem (.int uint256Int)) (auctionUint256Loc ⟨204⟩) _
      (by simp [InitializeArgs.bodyLocals, InitializeArgs.locals]) (by native_decide) rfl
      (by exact Or.inl ⟨_, rfl⟩)
      (storageLocStore_threaded hex (storageLocStore_uint256 _ ⟨204⟩ args.reservePrice))))
  apply ExecBlock.consNormal (ExecStmt.assign
    (hperm := Or.inr (by simpa only [setStorage_executionEnv] using hperm))
    (value := .int (Int.ofNat args.minBidIncrement.toNat))
    (by simp [evalExpr?, InitializeArgs.bodyLocals, InitializeArgs.locals, EvalResult.ofOption,
      Std.HashMap.getElem_insert])
    (scalarWrite _ _ _ "minBidIncrementPercentage" (.elem (.int (.uint ⟨8, by decide⟩)))
      (auctionUint8LocAt ⟨205⟩ 0) _
      (by simp [InitializeArgs.bodyLocals, InitializeArgs.locals]) (by native_decide) rfl
      (by exact Or.inl ⟨_, rfl⟩)
      (storageLocStore_threaded hex
        (storageLocStore_uint8 _ ⟨205⟩ args.minBidIncrement hc.2.2))))
  apply ExecBlock.consNormal (ExecStmt.assign
    (hperm := Or.inr (by simpa only [setStorage_executionEnv] using hperm))
    (value := .int (Int.ofNat args.duration.toNat))
    (by simp [evalExpr?, InitializeArgs.bodyLocals, InitializeArgs.locals, EvalResult.ofOption,
      Std.HashMap.getElem_insert])
    (scalarWrite _ _ _ "duration" (.elem (.int uint256Int)) (auctionUint256Loc ⟨206⟩) _
      (by simp [InitializeArgs.bodyLocals, InitializeArgs.locals]) (by native_decide) rfl
      (by exact Or.inl ⟨_, rfl⟩)
      (storageLocStore_threaded hex (storageLocStore_uint256 _ ⟨206⟩ args.duration))))
  exact ExecBlock.nil

theorem initializeSetupSourceSplit {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀)
    (s : SlotMap) (locals : Store)
    (hp : locals.get? "_paused" = none) (hs : locals.get? "_status" = none)
    (ho : locals.get? "_owner" = none) :
    (evm₀.executionEnv.perm = true → ExecBlock auctionConfig
      { contract := auctionContract, locals := locals } (evm₀.setStorage s)
      [.assign .storage pausedRef (.boolLit false), .assign .storage statusRef notEntered,
        .assign .storage ownerRef sender]
      (.ok { contract := auctionContract, locals := locals }
        (evm₀.setStorage (initializerSetupSlots evm₀.executionEnv s)))) ∧
      (evm₀.executionEnv.perm = false →
        ExecBlock auctionConfig { contract := auctionContract, locals := locals }
        (evm₀.setStorage s)
        [.assign .storage pausedRef (.boolLit false), .assign .storage statusRef notEntered,
          .assign .storage ownerRef sender] .staticViolation) := by
  have hvalue : evalExpr? auctionConfig { contract := auctionContract, locals := locals }
      (evm₀.setStorage s) (.boolLit false) = .ok (.bool false) := by
    simp only [evalExpr?, pure]
  have hassign := scalarWrite (evm₀.setStorage s) _ locals "_paused" (.elem .bool)
    (auctionBoolLoc ⟨51⟩) _ hp (by native_decide) rfl (by exact Or.inl ⟨_, rfl⟩)
    (storageLocStore_threaded hex (storageLocStore_bool_false_offset0 s ⟨51⟩))
  constructor
  · intro hperm
    apply ExecBlock.consNormal (ExecStmt.assign
      (hperm := Or.inr (by simpa only [setStorage_executionEnv] using hperm)) hvalue hassign)
    apply ExecBlock.consNormal (ExecStmt.assign
      (hperm := Or.inr (by simpa only [setStorage_executionEnv] using hperm))
      (value := .int 1)
      (by simp [notEntered, evalExpr?, pure])
      (scalarWrite _ _ locals "_status" (.elem (.int uint256Int)) (auctionUint256Loc ⟨101⟩) _
        hs (by native_decide) rfl (by exact Or.inl ⟨_, rfl⟩)
        (storageLocStore_threaded hex (storageLocStore_uint256 _ ⟨101⟩ ⟨1⟩))))
    exact assignStorageBlock (value := .address (.ofNat
        (solcSourceWord evm₀.executionEnv).toNat))
      (by rw [solcSource_ofNat]; simp [sender, evalExpr?, envValue, pure])
      (assignOwner hex _ locals _ ho (solcSourceWord_canonical _))
      (by simpa only [setStorage_executionEnv] using hperm)
  · intro hperm
    exact ExecBlock.consStatic (ExecStmt.assignStatic hvalue hassign
      (by simpa only [setStorage_executionEnv] using hperm))

theorem initializeSetupSource {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (locals : Store)
    (hp : locals.get? "_paused" = none) (hs : locals.get? "_status" = none)
    (ho : locals.get? "_owner" = none)
    (hperm : evm₀.executionEnv.perm = true) :
    ExecBlock auctionConfig { contract := auctionContract, locals := locals }
      (evm₀.setStorage s)
      [.assign .storage pausedRef (.boolLit false), .assign .storage statusRef notEntered,
        .assign .storage ownerRef sender]
      (.ok { contract := auctionContract, locals := locals }
        (evm₀.setStorage (initializerSetupSlots evm₀.executionEnv s))) :=
  (initializeSetupSourceSplit hex s locals hp hs ho).1 hperm

theorem initializerExitSource {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (locals : Store) (top : Bool)
    (hi : locals.get? "_initializing" = none)
    (ht : locals.get? "isTopLevelCall" = some (.bool top))
    (hperm : evm₀.executionEnv.perm = true) :
    ExecBlock auctionConfig { contract := auctionContract, locals := locals }
      (evm₀.setStorage s)
      [.ite (.var "isTopLevelCall") [.assign .storage initializingRef (.boolLit false)] []]
      (.ok { contract := auctionContract, locals := locals }
        (evm₀.setStorage (initializerExitedSlots s top))) := by
  apply ExecBlock.consNormal ?_ ExecBlock.nil
  cases top
  · rw [initializerExitedSlots, if_neg Bool.false_ne_true]
    apply ExecStmt.iteFalse
    · simp only [evalExpr?, ht, EvalResult.ofOption]
    · exact ExecBlock.nil
  · rw [initializerExitedSlots, if_pos rfl]
    apply ExecStmt.iteTrue
    · simp only [evalExpr?, ht, EvalResult.ofOption]
    · exact assignStorageBlock (by simp [evalExpr?, pure])
        (assignInitializing hex s locals false hi)
        (by simpa only [setStorage_executionEnv] using hperm)

end Auction
