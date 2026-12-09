import Reasoning.Storage
import Benchmarks.Auction.InitializerSource
import Benchmarks.Auction.InitializeRuntime
import Benchmarks.Auction.PausableSource
import Benchmarks.Auction.OwnershipRoutine

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace Auction

def initializerPauseSlots (s : SlotMap) : SlotMap :=
  s.store ⟨51⟩ (UInt256.land (s.load ⟨51⟩) (UInt256.lnot ⟨255⟩))

def initializerStatusSlots (s : SlotMap) : SlotMap :=
  s.store ⟨101⟩ ⟨1⟩

/-- The storage map after `__Pausable_init`, `__ReentrancyGuard_init` and `__Ownable_init` of
    the caller `I`. -/
def initializerSetupSlots (I : ExecutionEnv) (s : SlotMap) : SlotMap :=
  ownerSlots (initializerStatusSlots (initializerPauseSlots s)) (solcSourceWord I)

def initializeBaseSlots (I : ExecutionEnv) (s : SlotMap) : SlotMap :=
  initializerSetupSlots I (initializerEnteredSlots s)

def initializePausedSlots (I : ExecutionEnv) (s : SlotMap) : SlotMap :=
  pauseSlots (initializeBaseSlots I s)

/-- The storage map after the constructor-parameter stores of `initialize`. -/
def InitializeArgs.slotWrites (args : InitializeArgs) (s : SlotMap) : SlotMap :=
  let s1 := s.store ⟨201⟩ (setAddressOffset0Word (s.load ⟨201⟩) args.nouns)
  let s2 := s1.store ⟨202⟩ (setAddressOffset0Word (s1.load ⟨202⟩) args.weth)
  let s3 := s2.store ⟨203⟩ args.timeBuffer
  let s4 := s3.store ⟨204⟩ args.reservePrice
  let s5 := s4.store ⟨205⟩
    (UInt256.lor (UInt256.land (s4.load ⟨205⟩) (UInt256.lnot ⟨255⟩))
      args.minBidIncrement)
  s5.store ⟨206⟩ args.duration

def initializerExitedSlots (s : SlotMap) (top : Bool) : SlotMap :=
  if top then setInitializingSlots s false else s

/-- The storage map after `initialize`; `top` is read at entry. -/
def initializeFinalSlots (args : InitializeArgs) (I : ExecutionEnv) (s : SlotMap) : SlotMap :=
  initializerExitedSlots (args.slotWrites (initializePausedSlots I s)) (initializeTopOf s)

theorem pausedWordOf_initializeBaseSlots (I : ExecutionEnv) (s : SlotMap) :
    pausedWordOf (initializeBaseSlots I s) = ⟨0⟩ := by
  unfold pausedWordOf initializeBaseSlots initializerSetupSlots ownerSlots
    initializerStatusSlots initializerPauseSlots
  rw [SlotMap.load_store_ne _ _ (by decide : (⟨51⟩ : UInt256) ≠ ⟨151⟩),
    SlotMap.load_store_ne _ _ (by decide : (⟨51⟩ : UInt256) ≠ ⟨101⟩), SlotMap.load_store_self]
  apply u256_inj
  simp only [uland_toNat, Nat.and_assoc]
  have hm : (UInt256.lnot (⟨255⟩ : UInt256)).toNat &&& (⟨255⟩ : UInt256).toNat = 0 := by decide
  rw [hm, Nat.and_zero]
  rfl

theorem initializerEnteredSlots_eq (s : SlotMap) :
    initializerEnteredSlots s =
      if initializingWordOf s = ⟨0⟩ then
        s.store ⟨0⟩ (setBoolPairTrueWord (s.load ⟨0⟩))
      else s := by
  unfold initializerEnteredSlots initializeTopOf setInitializedSlots setInitializingSlots
  by_cases h : initializingWordOf s = ⟨0⟩
  · simp only [h, decide_true, if_true, SlotMap.store_store_self, SlotMap.load_store_self,
      setInitializingThenInitialized]
  · simp [h]

/-! ### The EVM-side maps, for an account map holding the storage map `s` -/

section EVMMaps

variable (σ : AccountMap) (I : ExecutionEnv) (acc : Account) (s : SlotMap)

theorem initializingWord_insert_storage :
    initializingWord (σ.insert I.codeOwner { acc with storage := s }) I =
      initializingWordOf s := by
  unfold initializingWord initializingWordOf
  rw [solcSlotWord_insert_storage]

theorem initializerEntered_insert_storage :
    initializerEntered (σ.insert I.codeOwner { acc with storage := s }) I =
      σ.insert I.codeOwner { acc with storage := initializerEnteredSlots s } := by
  rw [initializerEnteredSlots_eq, initializerEntered, initializingWord_insert_storage]
  by_cases h : initializingWordOf s = ⟨0⟩
  · simp only [h, if_true, solcSlotWord_insert_storage, sstoreAccountMap_insert_storage]
  · simp [h]

theorem initializerSetupMap_insert_storage :
    initializerOwnerMap (initializerStatusMap (initializerPauseMap
      (σ.insert I.codeOwner { acc with storage := s }) I) I) I =
      σ.insert I.codeOwner { acc with storage := initializerSetupSlots I s } := by
  simp only [initializerOwnerMap, initializerStatusMap, initializerPauseMap,
    initializerSetupSlots, initializerStatusSlots, initializerPauseSlots, ownerSlots,
    sstoreAccountMap_insert_storage, solcSlotWord_insert_storage]

theorem initializeBaseMap_insert_storage :
    initializeBaseMap (σ.insert I.codeOwner { acc with storage := s }) I =
      σ.insert I.codeOwner { acc with storage := initializeBaseSlots I s } := by
  rw [initializeBaseMap, initializerEntered_insert_storage, initializerSetupMap_insert_storage]
  rfl

theorem initializePausedMap_insert_storage :
    initializePausedMap (σ.insert I.codeOwner { acc with storage := s }) I =
      σ.insert I.codeOwner { acc with storage := initializePausedSlots I s } := by
  rw [initializePausedMap, initializeBaseMap_insert_storage, solcSlotWord_insert_storage,
    sstoreAccountMap_insert_storage]
  rfl

theorem InitializeArgs.storeMap_insert_storage (args : InitializeArgs) :
    args.storeMap (σ.insert I.codeOwner { acc with storage := s }) I =
      σ.insert I.codeOwner { acc with storage := args.slotWrites s } := by
  simp only [InitializeArgs.storeMap, InitializeArgs.slotWrites,
    sstoreAccountMap_insert_storage, solcSlotWord_insert_storage]

theorem initializeFinalMap_insert_storage (args : InitializeArgs) :
    initializeFinalMap args (σ.insert I.codeOwner { acc with storage := s }) I =
      σ.insert I.codeOwner { acc with storage := initializeFinalSlots args I s } := by
  rw [initializeFinalMap, initializePausedMap_insert_storage,
    InitializeArgs.storeMap_insert_storage, initializingWord_insert_storage]
  unfold initializerExited initializeFinalSlots initializerExitedSlots initializeTopOf
  by_cases h : initializingWordOf s = ⟨0⟩
  · rw [h, if_neg (show UInt256.isZero (⟨0⟩ : UInt256) ≠ ⟨0⟩ by decide)]
    simp only [decide_true, if_true, sstoreAccountMap_insert_storage,
      solcSlotWord_insert_storage, setInitializingSlots, setBoolOffset1Word_false]
  · rw [isZero_eq_zero_of_ne h, if_pos rfl]
    simp [h]

end EVMMaps

theorem initializeFinalMap_of_get? (args : InitializeArgs) {σ : AccountMap} {I : ExecutionEnv}
    {acc : Account} (hacc : σ.get? I.codeOwner = some acc) :
    initializeFinalMap args σ I =
      σ.insert I.codeOwner { acc with storage := initializeFinalSlots args I acc.storage } := by
  have h := initializeFinalMap_insert_storage σ I acc acc.storage args
  rwa [accountMap_insert_self_of_get? hacc] at h

end Auction
