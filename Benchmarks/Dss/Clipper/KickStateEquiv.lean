import Reasoning.WordArithmetic
import Benchmarks.Dss.Clipper.KickSourceFinish
import Benchmarks.Dss.Clipper.KickTailEVM

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
open Benchmarks.Dss.Clipper.Immutables

namespace Benchmarks.Dss.Clipper

set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
set_option linter.unusedTactic false

/-! Relate the compiler's account-map updates to the source interpreter's state updates. -/


theorem clipperKickSalesBaseSlot_eq (evm : EVM.State) (σ : AccountMap)
    (I : ExecutionEnv)
    (hid : clipperKickSourceIdWord evm = clipperKickIdWord σ I) :
    clipperKickSourceSalesBaseSlot evm = clipperKickSalesBaseSlot σ I := by
  unfold clipperKickSourceSalesBaseSlot clipperKickSourceIdKey salesBase mapSlot
    clipperKickSalesBaseSlot solcMappingSlot
  rw [keyValueToWord_uint256, hid]


theorem clipperKickSalesUint96Mask_idempotent (w : UInt256) :
    UInt256.land (UInt256.land w clipperSalesUint96Mask) clipperSalesUint96Mask =
      UInt256.land w clipperSalesUint96Mask := by
  apply u256_inj
  rw [u256_land_toNat]
  rw [u256_land_toNat]
  have hmask : clipperSalesUint96Mask.toNat = 2 ^ 96 - 1 := by native_decide
  rw [hmask]
  have hlt : Nat.land w.toNat (2 ^ 96 - 1) < UInt256.size := by
    exact lt_of_le_of_lt (nat_land_le_right _ _)
      (by norm_num [UInt256.size])
  rw [Nat.mod_eq_of_lt hlt]
  have hlt' : Nat.land (Nat.land w.toNat (2 ^ 96 - 1)) (2 ^ 96 - 1) <
      UInt256.size := by
    exact lt_of_le_of_lt (nat_land_le_right _ _)
      (by norm_num [UInt256.size])
  rw [Nat.mod_eq_of_lt hlt']
  change (w.toNat &&& (2 ^ 96 - 1)) &&& (2 ^ 96 - 1) =
    w.toNat &&& (2 ^ 96 - 1)
  rw [Nat.land_assoc, Nat.and_self]


theorem clipperSlotWord_eq_of_accounts_eq
    {σ : AccountMap} (evm : EVM.State) (I : ExecutionEnv) (slot : UInt256)
    (henv : evm.executionEnv = I)
    (hAccounts : σ = evm.accountMap) :
    solcSlotWord σ I slot = evm.storage.load slot := by
  rw [storage_load_eq_solcSlotWord, henv, hAccounts]

theorem clipperKickInitializedState_accounts_eq
    {σ : AccountMap} (evm : EVM.State) (I : ExecutionEnv)
    (henv : evm.executionEnv = I)
    (hpresent : ∃ acc, evm.accountMap.get? I.codeOwner = some acc)
    (hAccounts : σ = evm.accountMap) :
    clipperKickInitializedMap σ I =
      (clipperKickSourceInitializedState evm I).accountMap := by
  let evmId := clipperKickSourceIdState evm
  let evmLen := clipperKickSourceActiveLengthState evm
  let evmActive := clipperKickSourceActiveState evm
  let evmPos := clipperKickSourceSalesPosState evm
  let evmTab := clipperKickSourceSalesTabState evm I
  let evmLot := clipperKickSourceSalesLotState evm I
  let evmUsr := clipperKickSourceSalesUsrState evm I
  let σId := clipperKickIdMap σ I
  let σLen := clipperKickActiveLengthMap σ I
  let σActive := clipperKickActiveMap σ I
  let σPos := clipperKickSalesPosMap σ I
  let σTab := clipperKickSalesTabMap σ I
  let σLot := clipperKickSalesLotMap σ I
  have howner : evm.executionEnv.codeOwner = I.codeOwner := by rw [henv]
  have hid : clipperKickSourceIdWord evm = clipperKickIdWord σ I := by
    rw [clipperKickSourceIdWord, clipperKickIdWord,
      ← clipperSlotWord_eq_of_accounts_eq evm I ⟨10⟩ henv hAccounts]
  have henvId : evmId.executionEnv = I := by
    simp [evmId, clipperKickSourceIdState, setStorage_executionEnv, henv]
  have hownerId : evmId.executionEnv.codeOwner = I.codeOwner :=
    congrArg ExecutionEnv.codeOwner henvId
  have hId : σId = evmId.accountMap := by
    simpa [σId, evmId, clipperKickIdMap, clipperKickSourceIdState,
      setStorage_storage_store_accountMap, howner, hid] using
      congrArg (fun m => sstoreAccountMap I.codeOwner m ⟨10⟩
        (clipperKickIdWord σ I)) hAccounts
  have hlen : clipperKickSourceActiveLengthWord evm =
      clipperKickActiveLengthWord σ I := by
    simpa [clipperKickSourceActiveLengthWord, clipperKickActiveLengthWord,
      evmId, σId, howner, hownerId] using
      (clipperSlotWord_eq_of_accounts_eq evmId I ⟨11⟩ henvId hId).symm
  have henvLen : evmLen.executionEnv = I := by
    dsimp only [evmLen]
    rw [clipperKickSourceActiveLengthState, setStorage_executionEnv]
    exact henvId
  have hLen : σLen = evmLen.accountMap := by
    simpa [σLen, σId, evmLen, evmId, clipperKickActiveLengthMap,
      clipperKickSourceActiveLengthState, setStorage_storage_store_accountMap, henvId,
      hlen] using congrArg (fun m => sstoreAccountMap I.codeOwner m ⟨11⟩
        (clipperKickActiveLengthWord σ I + ⟨1⟩)) hId
  have helem : clipperKickSourceActiveElemSlot evm =
      clipperKickActiveElemSlot σ I := by
    simp only [clipperKickSourceActiveElemSlot, clipperKickActiveElemSlot, hlen]
    exact u256_add_comm _ _
  have henvActive : evmActive.executionEnv = I := by
    dsimp only [evmActive]
    rw [clipperKickSourceActiveState, setStorage_executionEnv]
    exact henvLen
  have hActive : σActive = evmActive.accountMap := by
    simpa [σActive, σLen, evmActive, evmLen, clipperKickActiveMap,
      clipperKickSourceActiveState, setStorage_storage_store_accountMap, henvLen,
      helem, hid] using congrArg (fun m => sstoreAccountMap I.codeOwner m
        (clipperKickActiveElemSlot σ I) (clipperKickIdWord σ I)) hLen
  have hpostLen : clipperKickSourcePostPushLengthWord evm =
      clipperKickPostPushLengthWord σ I := by
    simpa [clipperKickSourcePostPushLengthWord, clipperKickPostPushLengthWord,
      evmActive, σActive, henvActive] using
      (clipperSlotWord_eq_of_accounts_eq evmActive I ⟨11⟩
        henvActive hActive).symm
  have hpos : clipperKickSourceActivePosWord evm =
      clipperKickActivePosWord σ I := by
    simp only [clipperKickSourceActivePosWord, clipperKickActivePosWord, hpostLen]
    exact subOne_eq_addNotZero _
  have hbase : clipperKickSourceSalesBaseSlot evm =
      clipperKickSalesBaseSlot σ I := clipperKickSalesBaseSlot_eq evm σ I hid
  have henvPos : evmPos.executionEnv = I := by
    dsimp only [evmPos]
    rw [clipperKickSourceSalesPosState, setStorage_executionEnv]
    exact henvActive
  have hPos : σPos = evmPos.accountMap := by
    simpa [σPos, σActive, evmPos, evmActive, clipperKickSalesPosMap,
      clipperKickSourceSalesPosState, setStorage_storage_store_accountMap, henvActive,
      hbase, hpos] using congrArg (fun m => sstoreAccountMap I.codeOwner m
        (clipperKickSalesBaseSlot σ I) (clipperKickActivePosWord σ I)) hActive
  have henvTab : evmTab.executionEnv = I := by
    dsimp only [evmTab]
    rw [clipperKickSourceSalesTabState, setStorage_executionEnv]
    exact henvPos
  have hTab : σTab = evmTab.accountMap := by
    simpa [σTab, σPos, evmTab, evmPos, clipperKickSalesTabMap,
      clipperKickSourceSalesTabState, setStorage_storage_store_accountMap, henvPos,
      hbase] using congrArg (fun m => sstoreAccountMap I.codeOwner m
        (clipperKickSalesBaseSlot σ I + ⟨1⟩) (clipperKickTabWord I)) hPos
  have henvLot : evmLot.executionEnv = I := by
    dsimp only [evmLot]
    rw [clipperKickSourceSalesLotState, setStorage_executionEnv]
    exact henvTab
  have hLot : σLot = evmLot.accountMap := by
    simpa [σLot, σTab, evmLot, evmTab, clipperKickSalesLotMap,
      clipperKickSourceSalesLotState, setStorage_storage_store_accountMap, henvTab,
      hbase] using congrArg (fun m => sstoreAccountMap I.codeOwner m
        (clipperKickSalesBaseSlot σ I + ⟨2⟩) (clipperKickLotWord I)) hTab
  obtain ⟨acc0, hacc0⟩ := hpresent
  have hex0 : CodeOwnerExists evm := by
    unfold CodeOwnerExists
    simpa [howner] using (Option.ne_none_iff_exists'.2 ⟨acc0, hacc0⟩)
  have hexLot : CodeOwnerExists evmLot :=
    (((((hex0.setStorage _).setStorage _).setStorage _).setStorage _).setStorage _).setStorage _
  let slot := clipperKickPackedSlot σ I
  let old := solcSlotWord σLot I slot
  let usrVal := setAddressOffset0Word old (clipperKickUsrMaskedWord I)
  let σUsr := sstoreAccountMap I.codeOwner σLot slot usrVal
  have hsourceSlot : clipperKickSourceSalesBaseSlot evm + ⟨3⟩ = slot := by
    simp [slot, clipperKickPackedSlot, hbase, u256_add_comm]
  have hold : evmLot.storage.load
      (clipperKickSourceSalesBaseSlot evm + ⟨3⟩) = old := by
    have hread := clipperSlotWord_eq_of_accounts_eq evmLot I slot henvLot hLot
    simpa [old, hsourceSlot] using hread.symm
  have hold' : evmLot.storage.load slot = old := by
    simpa [henvLot, hsourceSlot] using hold
  have henvUsr : evmUsr.executionEnv = I := by
    dsimp only [evmUsr]
    rw [clipperKickSourceSalesUsrState, setStorage_executionEnv]
    exact henvLot
  have hUsr : σUsr = evmUsr.accountMap := by
    dsimp only [σUsr, evmUsr]
    rw [clipperKickSourceSalesUsrState, setStorage_storage_store_accountMap, henvLot,
      hsourceSlot, hold']
    exact congrArg (fun m => sstoreAccountMap I.codeOwner m slot usrVal) hLot
  have husrRead : evmUsr.storage.load
      (clipperKickSourceSalesBaseSlot evm + ⟨3⟩) = usrVal := by
    dsimp only [evmUsr]
    rw [clipperKickSourceSalesUsrState, storage_setStorage hexLot, SlotMap.load_store_self,
      hold]
  have hmask96 : clipperKickUint96Mask = clipperSalesUint96Mask := by
    native_decide
  have htime : evmUsr.executionEnv.header.timestamp = I.header.timestamp := by
    exact congrArg (fun ee => ee.header.timestamp) henvUsr
  have hpacked :
      UInt256.lor
        (UInt256.mul
          (UInt256.land
            (UInt256.land (UInt256.ofNat evmUsr.executionEnv.header.timestamp)
              clipperSalesUint96Mask)
            clipperSalesUint96Mask)
          (UInt256.shiftLeft (⟨1⟩ : UInt256) ⟨160⟩))
        (UInt256.land
          (evmUsr.storage.load
            (clipperKickSourceSalesBaseSlot evm + ⟨3⟩)) solcAddrMask) =
        clipperKickPackedWord σ I := by
    rw [clipperKickSalesUint96Mask_idempotent, htime, husrRead]
    simp only [clipperKickPackedWord, hmask96, old, usrVal]
    rw [← ctorSetAddressWord_eq old (clipperKickUsrMaskedWord I)]
    rw [u256_land_comm (UInt256.ofNat I.header.timestamp) clipperSalesUint96Mask]
    rw [u256_land_comm (clipperKickUsrMaskedWord I) solcAddrMask]
  have hpacked' :
      UInt256.lor
        (UInt256.mul
          (UInt256.land
            (UInt256.land (UInt256.ofNat I.header.timestamp)
              clipperSalesUint96Mask)
            clipperSalesUint96Mask)
          (UInt256.shiftLeft (⟨1⟩ : UInt256) ⟨160⟩))
        (UInt256.land
          ((clipperKickSourceSalesUsrState evm I).storage.load slot) solcAddrMask) =
        clipperKickPackedWord σ I := by
    simpa [evmUsr, henvUsr, hsourceSlot] using hpacked
  have hFinalFromUsr :
      (sstoreAccountMap I.codeOwner σUsr slot (clipperKickPackedWord σ I))
      = (clipperKickSourceInitializedState evm I).accountMap := by
    rw [clipperKickSourceInitializedState]
    rw [setStorage_storage_store_accountMap, henvUsr, hsourceSlot, hpacked']
    exact congrArg (fun m => sstoreAccountMap I.codeOwner m slot
      (clipperKickPackedWord σ I)) hUsr
  have hOverwrite :
      (sstoreAccountMap I.codeOwner σLot slot (clipperKickPackedWord σ I))
      = (sstoreAccountMap I.codeOwner σUsr slot (clipperKickPackedWord σ I)) := by
    simpa [σUsr] using sstoreAccountMap_self_update
      σLot I.codeOwner slot usrVal (clipperKickPackedWord σ I)
  change
    (sstoreAccountMap I.codeOwner σLot slot (clipperKickPackedWord σ I))
    = (clipperKickSourceInitializedState evm I).accountMap
  exact hOverwrite.trans hFinalFromUsr

theorem clipperKickTopState_accounts_eq
    {σ : AccountMap} (evmLock evm : EVM.State) (I : ExecutionEnv)
    (id top : UInt256)
    (henv : evm.executionEnv = I)
    (hslot : clipperKickSourceSalesBaseSlot evmLock + ⟨4⟩ =
      clipperKickTopSlot id)
    (hAccounts : σ = evm.accountMap) :
    clipperKickTopMap σ I id top =
      (clipperKickSourceTopState evmLock evm top).accountMap := by
  simpa [clipperKickTopMap, clipperKickSourceTopState,
    setStorage_storage_store_accountMap, henv, hslot] using
    congrArg (fun m => sstoreAccountMap I.codeOwner m
      (clipperKickTopSlot id) top) hAccounts

theorem clipperKickUnlockedState_accounts_eq
    {σ : AccountMap} (evm : EVM.State) (I : ExecutionEnv)
    (henv : evm.executionEnv = I)
    (hAccounts : σ = evm.accountMap) :
    sstoreAccountMap I.codeOwner σ ⟨13⟩ ⟨0⟩ =
      (evm.setStorage (evm.storage.store ⟨13⟩ ⟨0⟩)).accountMap := by
  simpa [setStorage_storage_store_accountMap, henv] using
    congrArg (fun m => sstoreAccountMap I.codeOwner m ⟨13⟩ ⟨0⟩) hAccounts

end Benchmarks.Dss.Clipper
