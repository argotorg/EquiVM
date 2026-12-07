import Benchmarks.Dss.Clipper.KickEventEVM
import Benchmarks.Dss.Clipper.Guards
import Benchmarks.Dss.Clipper.Count
import Benchmarks.Dss.Clipper.RedoDoneSource

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
open Benchmarks.Dss.Clipper.Immutables

namespace Benchmarks.Dss.Clipper

set_option linter.unusedTactic false

/-! Source-side state names for the storage-initialization prefix of `kick`. -/

def clipperKickLockedState (evm : EVM.State) : EVM.State :=
  Stele.EVM.storageStore evm evm.executionEnv.codeOwner ⟨13⟩ ⟨1⟩

abbrev clipperKickSourceIdWord (evm : EVM.State) : UInt256 :=
  ⟨1⟩ + Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨10⟩

def clipperKickSourceIdState (evm : EVM.State) : EVM.State :=
  Stele.EVM.storageStore evm evm.executionEnv.codeOwner ⟨10⟩
    (clipperKickSourceIdWord evm)

abbrev clipperKickSourceActiveLengthWord (evm : EVM.State) : UInt256 :=
  Stele.EVM.storageLoad (clipperKickSourceIdState evm)
    evm.executionEnv.codeOwner ⟨11⟩

def clipperKickSourceActiveLengthState (evm : EVM.State) : EVM.State :=
  Stele.EVM.storageStore (clipperKickSourceIdState evm)
    (clipperKickSourceIdState evm).executionEnv.codeOwner ⟨11⟩
    (clipperKickSourceActiveLengthWord evm + ⟨1⟩)

abbrev clipperKickSourceActiveElemSlot (evm : EVM.State) : UInt256 :=
  activeDataSlot + clipperKickSourceActiveLengthWord evm

def clipperKickSourceActiveState (evm : EVM.State) : EVM.State :=
  Stele.EVM.storageStore (clipperKickSourceActiveLengthState evm)
    (clipperKickSourceActiveLengthState evm).executionEnv.codeOwner
    (clipperKickSourceActiveElemSlot evm) (clipperKickSourceIdWord evm)

abbrev clipperKickSourcePostPushLengthWord (evm : EVM.State) : UInt256 :=
  Stele.EVM.storageLoad (clipperKickSourceActiveState evm)
    (clipperKickSourceActiveState evm).executionEnv.codeOwner ⟨11⟩

abbrev clipperKickSourceActivePosWord (evm : EVM.State) : UInt256 :=
  UInt256.sub (clipperKickSourcePostPushLengthWord evm) ⟨1⟩

abbrev clipperKickSourceIdKey (evm : EVM.State) : KeyValue :=
  .int (Int.ofNat (clipperKickSourceIdWord evm).toNat)

abbrev clipperKickSourceSalesBaseSlot (evm : EVM.State) : UInt256 :=
  salesBase (clipperKickSourceIdKey evm)

def clipperKickSourceSalesPosState (evm : EVM.State) : EVM.State :=
  Stele.EVM.storageStore (clipperKickSourceActiveState evm)
    (clipperKickSourceActiveState evm).executionEnv.codeOwner
    (clipperKickSourceSalesBaseSlot evm) (clipperKickSourceActivePosWord evm)

def clipperKickSourceSalesTabState (evm : EVM.State) (I : ExecutionEnv) : EVM.State :=
  Stele.EVM.storageStore (clipperKickSourceSalesPosState evm)
    (clipperKickSourceSalesPosState evm).executionEnv.codeOwner
    (clipperKickSourceSalesBaseSlot evm + ⟨1⟩) (clipperKickTabWord I)

def clipperKickSourceSalesLotState (evm : EVM.State) (I : ExecutionEnv) : EVM.State :=
  Stele.EVM.storageStore (clipperKickSourceSalesTabState evm I)
    (clipperKickSourceSalesTabState evm I).executionEnv.codeOwner
    (clipperKickSourceSalesBaseSlot evm + ⟨2⟩) (clipperKickLotWord I)

def clipperKickSourceSalesUsrState (evm : EVM.State) (I : ExecutionEnv) : EVM.State :=
  Stele.EVM.storageStore (clipperKickSourceSalesLotState evm I)
    (clipperKickSourceSalesLotState evm I).executionEnv.codeOwner
    (clipperKickSourceSalesBaseSlot evm + ⟨3⟩)
    (setAddressOffset0Word
      (Stele.EVM.storageLoad (clipperKickSourceSalesLotState evm I)
        (clipperKickSourceSalesLotState evm I).executionEnv.codeOwner
        (clipperKickSourceSalesBaseSlot evm + ⟨3⟩))
      (clipperKickUsrMaskedWord I))

def clipperKickSourceInitializedState (evm : EVM.State) (I : ExecutionEnv) : EVM.State :=
  let evmUsr := clipperKickSourceSalesUsrState evm I
  let ticWord := UInt256.land (UInt256.ofNat evmUsr.executionEnv.header.timestamp)
    clipperSalesUint96Mask
  Stele.EVM.storageStore evmUsr evmUsr.executionEnv.codeOwner
    (clipperKickSourceSalesBaseSlot evm + ⟨3⟩)
    (UInt256.lor
      (UInt256.mul
        (UInt256.land ticWord clipperSalesUint96Mask)
        (UInt256.shiftLeft (⟨1⟩ : UInt256) ⟨160⟩))
      (UInt256.land
        (Stele.EVM.storageLoad evmUsr evmUsr.executionEnv.codeOwner
          (clipperKickSourceSalesBaseSlot evm + ⟨3⟩)) solcAddrMask))

abbrev clipperKickLocalsId (evm : EVM.State) (I : ExecutionEnv) : Store :=
  (clipperKickStore I).insert "id"
    (.int (Int.ofNat (clipperKickSourceIdWord evm).toNat))

abbrev clipperKickLocalsActivePos (evm : EVM.State) (I : ExecutionEnv) : Store :=
  (clipperKickLocalsId evm I).insert "activePos"
    (.int (Int.ofNat (clipperKickSourceActivePosWord evm).toNat))

theorem clipperKickStore_get_wards (I : ExecutionEnv) :
    (clipperKickStore I).get? "wards" = none := by
  simp [clipperKickStore]

theorem clipperKickStore_get_locked (I : ExecutionEnv) :
    (clipperKickStore I).get? "locked" = none := by
  simp [clipperKickStore]

theorem clipperKickStore_get_stopped (I : ExecutionEnv) :
    (clipperKickStore I).get? "stopped" = none := by
  simp [clipperKickStore]

theorem clipperKickStore_get_kicks (I : ExecutionEnv) :
    (clipperKickStore I).get? "kicks" = none := by
  simp [clipperKickStore]

theorem clipperKickLocalsId_get_active (evm : EVM.State) (I : ExecutionEnv) :
    (clipperKickLocalsId evm I).get? "active" = none := by
  simp [clipperKickLocalsId, clipperKickStore]

theorem clipperKickLocalsActivePos_get_sales (evm : EVM.State) (I : ExecutionEnv) :
    (clipperKickLocalsActivePos evm I).get? "sales" = none := by
  unfold clipperKickLocalsActivePos clipperKickLocalsId
  rw [store_get_ne _ _ (by decide), store_get_ne _ _ (by decide)]
  simp [clipperKickStore]

theorem evalExpr_clipperStopped_lt_one (v : ClipperImmutables)
    (evm : EVM.State) (locals : Store) (hbase : locals.get? "stopped" = none)
    (hload : (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨14⟩).toNat < 1) :
    evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evm
      (.binary .lt (.storage stoppedRef) (.intLit 1)) = .ok (.bool true) := by
  have hstorage :
      evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evm
        (.storage stoppedRef) =
          .ok (.int (Int.ofNat
            (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨14⟩).toNat)) := by
    exact evalExpr_storage_scalar_value (hbackend := rfl)
      (cfg := config)
      (stele := { contract := contract, locals := locals, immutables := immStore v })
      (slot := stoppedRef)
      (er := { base := "stopped", steps := [] })
      (t := .int uint256Int)
      (loc := wordLoc ⟨14⟩)
      (hbase := hbase)
      (her := by
        simp only [stoppedRef, evalStorageRef, evalStorageRefSteps]
        rfl)
      (hty := by simp [storageTypeAt?, contract, storageDecls, uint256St])
      (hloc := by rfl)
      (hload := by simpa using storageLocLoad_uint256_own evm ⟨14⟩)
  simp only [evalExpr?, hstorage, EvalResult.bind, bind, pure]
  change evalBinaryOp? BinaryOp.lt
      (.int (Int.ofNat
        (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨14⟩).toNat))
      (.int 1) = .ok (.bool true)
  simp [evalBinaryOp?]
  omega

theorem evalExpr_clipperStopped_lt_one_false (v : ClipperImmutables)
    (evm : EVM.State) (locals : Store) (hbase : locals.get? "stopped" = none)
    (hload : 1 ≤ (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨14⟩).toNat) :
    evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evm
      (.binary .lt (.storage stoppedRef) (.intLit 1)) = .ok (.bool false) := by
  have hstorage :
      evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evm
        (.storage stoppedRef) =
          .ok (.int (Int.ofNat
            (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨14⟩).toNat)) := by
    exact evalExpr_storage_scalar_value (hbackend := rfl)
      (cfg := config)
      (stele := { contract := contract, locals := locals, immutables := immStore v })
      (slot := stoppedRef)
      (er := { base := "stopped", steps := [] })
      (t := .int uint256Int)
      (loc := wordLoc ⟨14⟩)
      (hbase := hbase)
      (her := by
        simp only [stoppedRef, evalStorageRef, evalStorageRefSteps]
        rfl)
      (hty := by simp [storageTypeAt?, contract, storageDecls, uint256St])
      (hloc := by rfl)
      (hload := by simpa using storageLocLoad_uint256_own evm ⟨14⟩)
  simp only [evalExpr?, hstorage, EvalResult.bind, bind, pure]
  change evalBinaryOp? BinaryOp.lt
      (.int (Int.ofNat
        (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨14⟩).toNat))
      (.int 1) = .ok (.bool false)
  simp [evalBinaryOp?]
  omega

theorem clipperEvalKickTabPositive (v : ClipperImmutables) (evm : EVM.State)
    (I : ExecutionEnv) (h : 0 < (clipperKickTabWord I).toNat) :
    evalExpr? config { contract := contract, locals := clipperKickStore I, immutables := immStore v } evm
      (.binary .gt (.var "tab") (.intLit 0)) = .ok (.bool true) := by
  have htab :
      evalExpr? config { contract := contract, locals := clipperKickStore I, immutables := immStore v } evm
        (.var "tab") = .ok (clipperKickTabValue I) := by
    simp only [evalExpr?, clipperKickStore]
    rw [store_get_ne _ _ (by decide), store_get_ne _ _ (by decide),
      store_get_ne _ _ (by decide), store_get_self]
    rfl
  simpa [evalExpr?, htab, clipperKickTabValue, EvalResult.bind, bind,
    evalBinaryOp?] using h

theorem clipperEvalKickTabNotPositive (v : ClipperImmutables) (evm : EVM.State)
    (I : ExecutionEnv) (h : ¬ 0 < (clipperKickTabWord I).toNat) :
    evalExpr? config { contract := contract, locals := clipperKickStore I, immutables := immStore v } evm
      (.binary .gt (.var "tab") (.intLit 0)) = .ok (.bool false) := by
  have htab :
      evalExpr? config { contract := contract, locals := clipperKickStore I, immutables := immStore v } evm
        (.var "tab") = .ok (clipperKickTabValue I) := by
    simp only [evalExpr?, clipperKickStore]
    rw [store_get_ne _ _ (by decide), store_get_ne _ _ (by decide),
      store_get_ne _ _ (by decide), store_get_self]
    rfl
  simp [evalExpr?, htab, clipperKickTabValue, EvalResult.bind, bind, evalBinaryOp?, h]

theorem clipperEvalKickLotPositive (v : ClipperImmutables) (evm : EVM.State)
    (I : ExecutionEnv) (h : 0 < (clipperKickLotWord I).toNat) :
    evalExpr? config { contract := contract, locals := clipperKickStore I, immutables := immStore v } evm
      (.binary .gt (.var "lot") (.intLit 0)) = .ok (.bool true) := by
  have hlot :
      evalExpr? config { contract := contract, locals := clipperKickStore I, immutables := immStore v } evm
        (.var "lot") = .ok (clipperKickLotValue I) := by
    simp only [evalExpr?, clipperKickStore]
    rw [store_get_ne _ _ (by decide), store_get_ne _ _ (by decide), store_get_self]
    rfl
  simpa [evalExpr?, hlot, clipperKickLotValue, EvalResult.bind, bind,
    evalBinaryOp?] using h

theorem clipperEvalKickLotNotPositive (v : ClipperImmutables) (evm : EVM.State)
    (I : ExecutionEnv) (h : ¬ 0 < (clipperKickLotWord I).toNat) :
    evalExpr? config { contract := contract, locals := clipperKickStore I, immutables := immStore v } evm
      (.binary .gt (.var "lot") (.intLit 0)) = .ok (.bool false) := by
  have hlot :
      evalExpr? config { contract := contract, locals := clipperKickStore I, immutables := immStore v } evm
        (.var "lot") = .ok (clipperKickLotValue I) := by
    simp only [evalExpr?, clipperKickStore]
    rw [store_get_ne _ _ (by decide), store_get_ne _ _ (by decide), store_get_self]
    rfl
  simp [evalExpr?, hlot, clipperKickLotValue, EvalResult.bind, bind, evalBinaryOp?, h]

theorem clipperEvalKickUsrNonzero (v : ClipperImmutables) (evm : EVM.State)
    (I : ExecutionEnv) (h : clipperKickUsrMaskedWord I ≠ ⟨0⟩) :
    evalExpr? config { contract := contract, locals := clipperKickStore I, immutables := immStore v } evm
      (.binary .ne (.var "usr") zeroAddr) = .ok (.bool true) := by
  have haddr : AccountAddress.ofNat (clipperKickUsrWord I).toNat ≠
      AccountAddress.ofNat 0 := by
    intro heq
    apply h
    calc
      clipperKickUsrMaskedWord I =
          keyValueToWord (.address
            (AccountAddress.ofNat (clipperKickUsrWord I).toNat)) :=
        (keyValueToWord_address_ofNat_mask (clipperKickUsrWord I)).symm
      _ = keyValueToWord (.address (AccountAddress.ofNat (⟨0⟩ : UInt256).toNat)) :=
        congrArg (fun a : AccountAddress => keyValueToWord (.address a)) heq
      _ = UInt256.land solcAddrMask ⟨0⟩ := keyValueToWord_address_ofNat_mask ⟨0⟩
      _ = ⟨0⟩ := by native_decide
  have husr :
      evalExpr? config { contract := contract, locals := clipperKickStore I, immutables := immStore v } evm
        (.var "usr") = .ok (clipperKickUsrValue I) := by
    simp only [evalExpr?, clipperKickStore]
    rw [store_get_ne _ _ (by decide), store_get_self]
    rfl
  have hzero :
      evalExpr? config { contract := contract, locals := clipperKickStore I, immutables := immStore v } evm
        zeroAddr = .ok (.address (AccountAddress.ofNat 0)) := by
    simp only [zeroAddr, evalExpr?, pure]
    change EvalResult.ofOption .typeError (castValue? (.int 0) addrSt) =
      .ok (.address (AccountAddress.ofNat 0))
    rfl
  simp only [evalExpr?, husr, hzero, EvalResult.bind, bind]
  change evalBinaryOp? .ne (clipperKickUsrValue I)
    (.address (AccountAddress.ofNat 0)) = .ok (.bool true)
  simp [evalBinaryOp?, clipperKickUsrValue, haddr]

theorem clipperEvalKickIdExpr (v : ClipperImmutables) (evm : EVM.State)
    (I : ExecutionEnv) :
    evalExpr? config { contract := contract, locals := clipperKickStore I, immutables := immStore v } evm
      (wrap256 (.binary .add (.storage kicksRef) (.intLit 1))) =
      .ok (.int (Int.ofNat (clipperKickSourceIdWord evm).toNat)) := by
  have hkicks :
      evalExpr? config { contract := contract, locals := clipperKickStore I, immutables := immStore v } evm
        (.storage kicksRef) =
          .ok (.int (Int.ofNat
            (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨10⟩).toNat)) := by
    exact evalExpr_storage_scalar_value (hbackend := rfl)
      (cfg := config) (stele := { contract := contract, locals := clipperKickStore I, immutables := immStore v })
      (slot := kicksRef) (er := { base := "kicks", steps := [] })
      (t := .int uint256Int) (loc := wordLoc ⟨10⟩)
      (hbase := clipperKickStore_get_kicks I)
      (her := by
        simp only [kicksRef, evalStorageRef, evalStorageRefSteps]
        rfl)
      (hty := by simp [storageTypeAt?, contract, storageDecls, uint256St])
      (hloc := by rfl)
      (hload := by simpa using storageLocLoad_uint256_own evm ⟨10⟩)
  let old := Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨10⟩
  rw [wrap256]
  simp only [evalExpr?, hkicks, EvalResult.bind, bind, pure]
  change (if wordModulus = 0 then EvalResult.revert else
      .ok (Value.int ((Int.ofNat old.toNat + 1) % wordModulus))) =
    .ok (Value.int (Int.ofNat (⟨1⟩ + old).toNat))
  rw [if_neg (by norm_num [wordModulus])]
  have hmod :
      (Int.ofNat old.toNat + 1) % wordModulus = Int.ofNat (⟨1⟩ + old).toNat := by
    rw [show Int.ofNat old.toNat + 1 = Int.ofNat (old.toNat + 1) by simp]
    rw [wordModulus]
    rw [show (Int.ofNat (old.toNat + 1)) % (2 : Int) ^ 256 =
        Int.ofNat ((old.toNat + 1) % UInt256.size) by
      exact (Int.natCast_mod (old.toNat + 1) UInt256.size).symm]
    rw [uadd_toNat]
    rw [show (⟨1⟩ : UInt256).toNat = 1 by native_decide, Nat.add_comm]
  rw [hmod]

theorem clipperKickAssignId (v : ClipperImmutables) (evm : EVM.State)
    (I : ExecutionEnv) :
    assignStorageRef? config
      { contract := contract, locals := clipperKickLocalsId evm I, immutables := immStore v }
      evm .storage kicksRef (.int (Int.ofNat (clipperKickSourceIdWord evm).toNat)) =
      .ok ({ contract := contract, locals := clipperKickLocalsId evm I, immutables := immStore v },
        clipperKickSourceIdState evm) := by
  apply assignStorageRef_storage_scalar (hbackend := rfl)
    (er := { base := "kicks", steps := [] }) (ty := uint256St)
    (loc := wordLoc ⟨10⟩) (hleaf := by first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
  · simp [kicksRef, clipperKickLocalsId, clipperKickStore]
  · simp only [kicksRef, evalStorageRef, evalStorageRefSteps]
    rfl
  · simp [storageTypeAt?, contract, storageDecls, uint256St]
  · rfl
  · simpa [clipperKickSourceIdState, wordLoc, uint256Loc] using
      storageLocStore_uint256_own evm ⟨10⟩ (clipperKickSourceIdWord evm)

theorem clipperEvalKickIdPositive (v : ClipperImmutables) (evm : EVM.State)
    (I : ExecutionEnv) (h : clipperKickSourceIdWord evm ≠ ⟨0⟩) :
    evalExpr? config
      { contract := contract, locals := clipperKickLocalsId evm I, immutables := immStore v }
      (clipperKickSourceIdState evm)
      (.binary .gt (.var "id") (.intLit 0)) = .ok (.bool true) := by
  have hpos : 0 < (clipperKickSourceIdWord evm).toNat := by
    exact Nat.pos_of_ne_zero (fun hz => h (uint256_toNat_eq_zero hz))
  have hid :
      evalExpr? config
        { contract := contract, locals := clipperKickLocalsId evm I, immutables := immStore v }
        (clipperKickSourceIdState evm) (.var "id") =
        .ok (.int (Int.ofNat (clipperKickSourceIdWord evm).toNat)) := by
    simp only [evalExpr?, clipperKickLocalsId, store_get_self, EvalResult.ofOption]
  simpa [evalExpr?, hid, EvalResult.bind, bind, evalBinaryOp?] using hpos

theorem clipperEvalKickIdNotPositive (v : ClipperImmutables) (evm : EVM.State)
    (I : ExecutionEnv) (h : clipperKickSourceIdWord evm = ⟨0⟩) :
    evalExpr? config
      { contract := contract, locals := clipperKickLocalsId evm I, immutables := immStore v }
      (clipperKickSourceIdState evm)
      (.binary .gt (.var "id") (.intLit 0)) = .ok (.bool false) := by
  have hid :
      evalExpr? config
        { contract := contract, locals := clipperKickLocalsId evm I, immutables := immStore v }
        (clipperKickSourceIdState evm) (.var "id") =
        .ok (.int (Int.ofNat (clipperKickSourceIdWord evm).toNat)) := by
    simp only [evalExpr?, clipperKickLocalsId, store_get_self, EvalResult.ofOption]
  simp only [evalExpr?, hid, EvalResult.bind, bind, pure]
  change evalBinaryOp? .gt
      (.int (Int.ofNat (clipperKickSourceIdWord evm).toNat)) (.int 0) =
        .ok (.bool false)
  rw [h]
  native_decide

set_option maxHeartbeats 1000000 in
theorem clipperKickPushActive (v : ClipperImmutables) (evm : EVM.State)
    (I : ExecutionEnv)
    (hlen : (clipperKickSourceActiveLengthWord evm).toNat + 1 < UInt256.size) :
    pushArray? config
      { contract := contract, locals := clipperKickLocalsId evm I, immutables := immStore v }
      (clipperKickSourceIdState evm) activeRef
      (some (.int (Int.ofNat (clipperKickSourceIdWord evm).toNat))) =
      .ok (clipperKickSourceActiveState evm) := by
  let evmId := clipperKickSourceIdState evm
  let len := clipperKickSourceActiveLengthWord evm
  let evmLen := clipperKickSourceActiveLengthState evm
  have hresolve :
      resolveStorageRef? config
        { contract := contract, locals := clipperKickLocalsId evm I, immutables := immStore v }
        evmId activeRef =
      .ok (({ base := "active", steps := [] } : EvaledStorageRef),
        .dynamicArray uint256St) := by
    have hactiveElem : (clipperKickLocalsId evm I)["active"]? = none := by
      simpa [Std.HashMap.get?_eq_getElem?] using clipperKickLocalsId_get_active evm I
    simp [resolveStorageRef?, evalStorageRef, activeRef, hactiveElem, config,
      storageTypeAt?, contract, storageDecls, EvalResult.bind, bind, pure]
    rfl
  have hlenLoad : storageLocLoad (Stele.EVM.storage evmId) (wordLoc ⟨11⟩) =
      .int (Int.ofNat len.toNat) := by
    simpa [len, evmId, clipperKickSourceIdState, storageStore_executionEnv] using
      storageLocLoad_uint256_own evmId ⟨11⟩
  have hlenNat :
      (Stele.EVM.storageLoad evmId evmId.executionEnv.codeOwner ⟨11⟩).toNat = len.toNat := by
    simpa [show wordLoc = uint256Loc from rfl, storageLocLoad_uint256_own] using hlenLoad
  have hinc : (len + ⟨1⟩).toNat = len.toNat + 1 := by
    rw [uadd_toNat, show (⟨1⟩ : UInt256).toNat = 1 by native_decide,
      Nat.mod_eq_of_lt hlen]
  have hstoreLen :
      storageLocStore (Stele.EVM.storage evmId) (wordLoc ⟨11⟩) (.int ((len.toNat : Int) + 1)) =
      some ((Stele.EVM.storage evmId).store ⟨11⟩ (len + ⟨1⟩)) := by
    rw [show (len.toNat : Int) + 1 = Int.ofNat (len.toNat + 1) by simp, ← hinc]
    simpa [wordLoc, uint256Loc] using storageLocStore_uint256 (Stele.EVM.storage evmId) ⟨11⟩ (len + ⟨1⟩)
  have hwrite :
      solidityWriteStorage? storageLayoutRaw
        ((Stele.EVM.storage evmId).store ⟨11⟩ (len + ⟨1⟩))
        ({ base := "active", steps := [.aindex (.int (Int.ofNat len.toNat))] } :
          EvaledStorageRef)
        uint256St (.int (Int.ofNat (clipperKickSourceIdWord evm).toNat)) =
      .ok (((Stele.EVM.storage evmId).store ⟨11⟩ (len + ⟨1⟩)).store
        (activeDataSlot + len) (clipperKickSourceIdWord evm)) := by
    have hstore :
        storageLocStore ((Stele.EVM.storage evmId).store ⟨11⟩ (len + ⟨1⟩))
          (wordLoc (activeSlot (.int (Int.ofNat len.toNat))))
          (.int (Int.ofNat (clipperKickSourceIdWord evm).toNat)) =
        some (((Stele.EVM.storage evmId).store ⟨11⟩ (len + ⟨1⟩)).store
          (activeDataSlot + len) (clipperKickSourceIdWord evm)) := by
      unfold activeSlot
      rw [keyValueToWord_uint256]
      exact storageLocStore_uint256 _ _ _
    change solidityWriteStorage? storageLayoutRaw
      ((Stele.EVM.storage evmId).store ⟨11⟩ (len + ⟨1⟩))
      { base := "active", steps := [.aindex (.int (Int.ofNat len.toNat))] }
      uint256St (.int (Int.ofNat (clipperKickSourceIdWord evm).toNat)) = _
    simp [uint256St, solidityWriteStorage?, solidityLeafLoc?, storageLayoutRaw,
      EvalResult.ofOption, EvalResult.bind, bind, hstore]
    simp only [Int.ofNat_eq_natCast] at hstore ⊢
    rw [hstore]
  unfold pushArray?
  rw [hresolve]
  change (do
    let s' ← solidityPushStorage? storageLayoutRaw
      { base := "active", steps := [] } (.dynamicArray uint256St)
        (some (.int (Int.ofNat (clipperKickSourceIdWord evm).toNat))) (Stele.EVM.storage evmId)
    pure (Stele.EVM.setStorage evmId s')) = _
  simp only [solidityPushStorage?]
  rw [clipperActiveDynamicLength, hlenNat]
  simp only [EvalResult.bind, bind]
  rw [show solidityLengthLoc? storageLayoutRaw { base := "active", steps := [] } =
    some (wordLoc ⟨11⟩) from rfl]
  simp only [EvalResult.ofOption, EvalResult.bind, bind]
  rw [hstoreLen]
  simp only [EvalResult.bind, bind, List.nil_append]
  simp only [Int.ofNat_eq_natCast] at hwrite ⊢
  rw [hwrite]
  exact congrArg EvalResult.ok
    (((StorageRel.refl evmId).store ⟨11⟩ (fun _ => len + ⟨1⟩)).store
      (activeDataSlot + len) (fun _ => clipperKickSourceIdWord evm)).1

theorem clipperEvalKickActiveLengthAfterPush (v : ClipperImmutables)
    (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? config
      { contract := contract, locals := clipperKickLocalsId evm I, immutables := immStore v }
      (clipperKickSourceActiveState evm) (.arrayLength .storage activeRef) =
      .ok (.int (Int.ofNat (clipperKickSourcePostPushLengthWord evm).toNat)) := by
  simpa [clipperKickSourcePostPushLengthWord, clipperKickSourceActiveState,
    storageStore_executionEnv] using
    clipperEvalActiveLength v (clipperKickSourceActiveState evm)
      (clipperKickLocalsId evm I) (clipperKickLocalsId_get_active evm I)

theorem clipperEvalKickActivePosExpr (v : ClipperImmutables)
    (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? config
      { contract := contract, locals := clipperKickLocalsId evm I, immutables := immStore v }
      (clipperKickSourceActiveState evm)
      (wrap256 (.binary .sub (.arrayLength .storage activeRef) (.intLit 1))) =
      .ok (.int (Int.ofNat (clipperKickSourceActivePosWord evm).toNat)) := by
  let n := clipperKickSourcePostPushLengthWord evm
  have hlen := clipperEvalKickActiveLengthAfterPush v evm I
  rw [wrap256]
  simp only [evalExpr?, hlen, EvalResult.bind, bind, pure]
  change (if wordModulus = 0 then EvalResult.revert else
      .ok (Value.int ((Int.ofNat n.toNat - 1) % wordModulus))) =
    .ok (Value.int (Int.ofNat (UInt256.sub n ⟨1⟩).toNat))
  rw [if_neg (by norm_num [wordModulus])]
  simpa using clipperIntModWord_sub_toNat n ⟨1⟩

abbrev clipperKickSourceSalesRef (evm : EVM.State) (field : Ident) :
    EvaledStorageRef :=
  { base := "sales", steps := [.mindex (clipperKickSourceIdKey evm), .field field] }

theorem clipperEvalKickVarId (v : ClipperImmutables) (evm evmRead : EVM.State)
    (I : ExecutionEnv) :
    evalExpr? config
      { contract := contract, locals := clipperKickLocalsActivePos evm I, immutables := immStore v }
      evmRead (.var "id") =
      .ok (.int (Int.ofNat (clipperKickSourceIdWord evm).toNat)) := by
  simp only [evalExpr?, clipperKickLocalsActivePos]
  rw [store_get_ne _ _ (by decide), clipperKickLocalsId, store_get_self]
  rfl

theorem clipperEvalKickVarActivePos (v : ClipperImmutables)
    (evm evmRead : EVM.State) (I : ExecutionEnv) :
    evalExpr? config
      { contract := contract, locals := clipperKickLocalsActivePos evm I, immutables := immStore v }
      evmRead (.var "activePos") =
      .ok (.int (Int.ofNat (clipperKickSourceActivePosWord evm).toNat)) := by
  simp only [evalExpr?, clipperKickLocalsActivePos, store_get_self, EvalResult.ofOption]

theorem clipperEvalKickVarTab (v : ClipperImmutables) (evm evmRead : EVM.State)
    (I : ExecutionEnv) :
    evalExpr? config
      { contract := contract, locals := clipperKickLocalsActivePos evm I, immutables := immStore v }
      evmRead (.var "tab") = .ok (clipperKickTabValue I) := by
  simp only [evalExpr?, clipperKickLocalsActivePos]
  rw [store_get_ne _ _ (by decide), clipperKickLocalsId,
    store_get_ne _ _ (by decide), clipperKickStore,
    store_get_ne _ _ (by decide), store_get_ne _ _ (by decide),
    store_get_ne _ _ (by decide), store_get_self]
  rfl

theorem clipperEvalKickVarLot (v : ClipperImmutables) (evm evmRead : EVM.State)
    (I : ExecutionEnv) :
    evalExpr? config
      { contract := contract, locals := clipperKickLocalsActivePos evm I, immutables := immStore v }
      evmRead (.var "lot") = .ok (clipperKickLotValue I) := by
  simp only [evalExpr?, clipperKickLocalsActivePos]
  rw [store_get_ne _ _ (by decide), clipperKickLocalsId,
    store_get_ne _ _ (by decide), clipperKickStore,
    store_get_ne _ _ (by decide), store_get_ne _ _ (by decide), store_get_self]
  rfl

theorem clipperEvalKickVarUsr (v : ClipperImmutables) (evm evmRead : EVM.State)
    (I : ExecutionEnv) :
    evalExpr? config
      { contract := contract, locals := clipperKickLocalsActivePos evm I, immutables := immStore v }
      evmRead (.var "usr") = .ok (clipperKickUsrValue I) := by
  simp only [evalExpr?, clipperKickLocalsActivePos]
  rw [store_get_ne _ _ (by decide), clipperKickLocalsId,
    store_get_ne _ _ (by decide), clipperKickStore,
    store_get_ne _ _ (by decide), store_get_self]
  rfl

theorem clipperKickAssignSalesPos (v : ClipperImmutables)
    (evm : EVM.State) (I : ExecutionEnv)
    (hperm : evm.executionEnv.perm = true) :
    ExecStmt config
      { contract := contract, locals := clipperKickLocalsActivePos evm I, immutables := immStore v }
      (clipperKickSourceActiveState evm)
      (.assign .storage (salesF (.var "id") "pos") (.var "activePos"))
      (.ok { contract := contract, locals := clipperKickLocalsActivePos evm I, immutables := immStore v }
        (clipperKickSourceSalesPosState evm)) := by
  apply ExecStmt.assign (hperm := Or.inr (by
    simpa only [clipperKickSourceActiveState,
      clipperKickSourceActiveLengthState,
      clipperKickSourceIdState, storageStore_executionEnv] using hperm))
    (clipperEvalKickVarActivePos v evm (clipperKickSourceActiveState evm) I)
  apply assignStorageRef_storage_scalar (hbackend := rfl)
    (er := clipperKickSourceSalesRef evm "pos") (ty := uint256St)
    (loc := wordLoc (clipperKickSourceSalesBaseSlot evm)) (hleaf := by first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
  · exact clipperKickLocalsActivePos_get_sales evm I
  · simp [salesF, clipperKickSourceSalesRef, evalStorageRef, evalStorageRefSteps,
      evalStorageRefStep,
      clipperEvalKickVarId v evm (clipperKickSourceActiveState evm) I,
      valueToKey?, EvalResult.bind, EvalResult.ofOption, bind, pure]
  · simp [storageTypeAt?, storageTypeStep?, contract, storageDecls, SaleStructTy,
      uint256St]
  · rfl
  · simpa [clipperKickSourceSalesPosState, wordLoc, uint256Loc] using
      storageLocStore_uint256_own (clipperKickSourceActiveState evm)
        (clipperKickSourceSalesBaseSlot evm) (clipperKickSourceActivePosWord evm)

theorem clipperKickAssignSalesTab (v : ClipperImmutables)
    (evm : EVM.State) (I : ExecutionEnv)
    (hperm : evm.executionEnv.perm = true) :
    ExecStmt config
      { contract := contract, locals := clipperKickLocalsActivePos evm I, immutables := immStore v }
      (clipperKickSourceSalesPosState evm)
      (.assign .storage (salesF (.var "id") "tab") (.var "tab"))
      (.ok { contract := contract, locals := clipperKickLocalsActivePos evm I, immutables := immStore v }
        (clipperKickSourceSalesTabState evm I)) := by
  apply ExecStmt.assign (hperm := Or.inr (by
    simpa only [clipperKickSourceActiveState,
      clipperKickSourceActiveLengthState,
      clipperKickSourceIdState,
      clipperKickSourceSalesPosState, storageStore_executionEnv] using hperm)) (by
    simpa [clipperKickTabValue] using
      clipperEvalKickVarTab v evm (clipperKickSourceSalesPosState evm) I)
  apply assignStorageRef_storage_scalar (hbackend := rfl)
    (er := clipperKickSourceSalesRef evm "tab") (ty := uint256St)
    (loc := wordLoc (clipperKickSourceSalesBaseSlot evm + ⟨1⟩)) (hleaf := by first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
  · exact clipperKickLocalsActivePos_get_sales evm I
  · simp [salesF, clipperKickSourceSalesRef, evalStorageRef, evalStorageRefSteps,
      evalStorageRefStep,
      clipperEvalKickVarId v evm (clipperKickSourceSalesPosState evm) I,
      valueToKey?, EvalResult.bind, EvalResult.ofOption, bind, pure]
  · simp [clipperKickSourceSalesRef, storageTypeAt?, storageTypeStep?, contract,
      storageDecls, SaleStructTy, uint256St]
  · rfl
  · simpa [clipperKickSourceSalesTabState, wordLoc, uint256Loc] using
      storageLocStore_uint256_own (clipperKickSourceSalesPosState evm)
        (clipperKickSourceSalesBaseSlot evm + ⟨1⟩) (clipperKickTabWord I)

theorem clipperKickAssignSalesLot (v : ClipperImmutables)
    (evm : EVM.State) (I : ExecutionEnv)
    (hperm : evm.executionEnv.perm = true) :
    ExecStmt config
      { contract := contract, locals := clipperKickLocalsActivePos evm I, immutables := immStore v }
      (clipperKickSourceSalesTabState evm I)
      (.assign .storage (salesF (.var "id") "lot") (.var "lot"))
      (.ok { contract := contract, locals := clipperKickLocalsActivePos evm I, immutables := immStore v }
        (clipperKickSourceSalesLotState evm I)) := by
  apply ExecStmt.assign (hperm := Or.inr (by
    simpa only [clipperKickSourceActiveState,
      clipperKickSourceActiveLengthState,
      clipperKickSourceIdState,
      clipperKickSourceSalesPosState,
      clipperKickSourceSalesTabState, storageStore_executionEnv] using hperm)) (by
    simpa [clipperKickLotValue] using
      clipperEvalKickVarLot v evm (clipperKickSourceSalesTabState evm I) I)
  apply assignStorageRef_storage_scalar (hbackend := rfl)
    (er := clipperKickSourceSalesRef evm "lot") (ty := uint256St)
    (loc := wordLoc (clipperKickSourceSalesBaseSlot evm + ⟨2⟩)) (hleaf := by first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
  · exact clipperKickLocalsActivePos_get_sales evm I
  · simp [salesF, clipperKickSourceSalesRef, evalStorageRef, evalStorageRefSteps,
      evalStorageRefStep,
      clipperEvalKickVarId v evm (clipperKickSourceSalesTabState evm I) I,
      valueToKey?, EvalResult.bind, EvalResult.ofOption, bind, pure]
  · simp [clipperKickSourceSalesRef, storageTypeAt?, storageTypeStep?, contract,
      storageDecls, SaleStructTy, uint256St]
  · rfl
  · simpa [clipperKickSourceSalesLotState, wordLoc, uint256Loc] using
      storageLocStore_uint256_own (clipperKickSourceSalesTabState evm I)
        (clipperKickSourceSalesBaseSlot evm + ⟨2⟩) (clipperKickLotWord I)

theorem clipperKickUsrMaskedWord_canonical (I : ExecutionEnv) :
    (clipperKickUsrMaskedWord I).toNat < EVM.addressModulus := by
  unfold clipperKickUsrMaskedWord
  rw [u256_land_comm]
  exact solcAddrMask_result_canonical (clipperKickUsrWord I)

theorem clipperKickUsrValue_masked (I : ExecutionEnv) :
    clipperKickUsrValue I =
      .address (AccountAddress.ofNat (clipperKickUsrMaskedWord I).toNat) := by
  simpa [clipperKickUsrValue, clipperKickUsrMaskedWord] using
    (solcAddressValue_masked (clipperKickUsrWord I))

theorem clipperEvalKickUsrZero (v : ClipperImmutables) (evm : EVM.State)
    (I : ExecutionEnv) (h : clipperKickUsrMaskedWord I = ⟨0⟩) :
    evalExpr? config { contract := contract, locals := clipperKickStore I, immutables := immStore v } evm
      (.binary .ne (.var "usr") zeroAddr) = .ok (.bool false) := by
  have husr :
      evalExpr? config { contract := contract, locals := clipperKickStore I, immutables := immStore v } evm
        (.var "usr") = .ok (clipperKickUsrValue I) := by
    simp only [evalExpr?, clipperKickStore]
    rw [store_get_ne _ _ (by decide), store_get_self]
    rfl
  have hzero :
      evalExpr? config { contract := contract, locals := clipperKickStore I, immutables := immStore v } evm
        zeroAddr = .ok (.address (AccountAddress.ofNat 0)) := by
    simp [zeroAddr, addrSt, evalExpr?, castValue?, EvalResult.bind,
      EvalResult.ofOption, pure, bind]
  rw [clipperKickUsrValue_masked I] at husr
  simp only [evalExpr?, husr, hzero, EvalResult.bind, bind]
  rw [h]
  native_decide

theorem clipperKickAssignSalesUsr (v : ClipperImmutables)
    (evm : EVM.State) (I : ExecutionEnv)
    (hperm : evm.executionEnv.perm = true) :
    ExecStmt config
      { contract := contract, locals := clipperKickLocalsActivePos evm I, immutables := immStore v }
      (clipperKickSourceSalesLotState evm I)
      (.assign .storage (salesF (.var "id") "usr") (.var "usr"))
      (.ok { contract := contract, locals := clipperKickLocalsActivePos evm I, immutables := immStore v }
        (clipperKickSourceSalesUsrState evm I)) := by
  have husr := clipperEvalKickVarUsr v evm (clipperKickSourceSalesLotState evm I) I
  rw [clipperKickUsrValue_masked I] at husr
  apply ExecStmt.assign (hperm := Or.inr (by
    simpa only [clipperKickSourceActiveState,
      clipperKickSourceActiveLengthState,
      clipperKickSourceIdState,
      clipperKickSourceSalesPosState,
      clipperKickSourceSalesTabState,
      clipperKickSourceSalesLotState, storageStore_executionEnv] using hperm)) husr
  apply assignStorageRef_storage_scalar_value (hbackend := rfl)
    (er := clipperKickSourceSalesRef evm "usr") (ty := addrSt)
    (loc := addrLoc (clipperKickSourceSalesBaseSlot evm + ⟨3⟩)) (hleaf := by first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
  · exact clipperKickLocalsActivePos_get_sales evm I
  · simp [salesF, clipperKickSourceSalesRef, evalStorageRef, evalStorageRefSteps,
      evalStorageRefStep,
      clipperEvalKickVarId v evm (clipperKickSourceSalesLotState evm I) I,
      valueToKey?, EvalResult.bind, EvalResult.ofOption, bind, pure]
  · simp [clipperKickSourceSalesRef, storageTypeAt?, storageTypeStep?, contract,
      storageDecls, SaleStructTy, addrSt]
  · rfl
  · simpa [clipperKickSourceSalesUsrState, addrLoc] using
      storageLocStore_address_offset0_own (clipperKickSourceSalesLotState evm I)
        (clipperKickSourceSalesBaseSlot evm + ⟨3⟩) (clipperKickUsrMaskedWord I)
        (clipperKickUsrMaskedWord_canonical I)

abbrev clipperKickSourceTicWord (evm : EVM.State) : UInt256 :=
  UInt256.land (UInt256.ofNat evm.executionEnv.header.timestamp)
    clipperSalesUint96Mask

theorem clipperKickSourceTicWord_toNat (evm : EVM.State) :
    (clipperKickSourceTicWord evm).toNat =
      (UInt256.ofNat evm.executionEnv.header.timestamp).toNat % 2 ^ 96 := by
  unfold clipperKickSourceTicWord
  rw [u256_land_toNat]
  have hmask : clipperSalesUint96Mask.toNat = 2 ^ 96 - 1 := by native_decide
  rw [hmask, nat_land_mask_eq_mod]
  exact Nat.mod_eq_of_lt
    (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num [UInt256.size]))

theorem clipperKickAssignSalesTic (v : ClipperImmutables)
    (evm : EVM.State) (I : ExecutionEnv)
    (hperm : evm.executionEnv.perm = true) :
    ExecStmt config
      { contract := contract, locals := clipperKickLocalsActivePos evm I, immutables := immStore v }
      (clipperKickSourceSalesUsrState evm I)
      (.assign .storage (salesF (.var "id") "tic") (wrap96 (.env .timestamp)))
      (.ok { contract := contract, locals := clipperKickLocalsActivePos evm I, immutables := immStore v }
        (clipperKickSourceInitializedState evm I)) := by
  let evmUsr := clipperKickSourceSalesUsrState evm I
  let ticWord := clipperKickSourceTicWord evmUsr
  have hrhs :
      evalExpr? config
        { contract := contract, locals := clipperKickLocalsActivePos evm I, immutables := immStore v }
        evmUsr (wrap96 (.env .timestamp)) =
      .ok (.int (Int.ofNat ticWord.toNat)) := by
    rw [clipperKickSourceTicWord_toNat]
    simpa [evmUsr] using
      clipperEvalRedoTimestamp96 v evmUsr (clipperKickLocalsActivePos evm I)
  apply ExecStmt.assign (hperm := Or.inr (by
    simpa only [evmUsr,
      clipperKickSourceActiveState,
      clipperKickSourceActiveLengthState,
      clipperKickSourceIdState,
      clipperKickSourceSalesPosState,
      clipperKickSourceSalesTabState,
      clipperKickSourceSalesLotState,
      clipperKickSourceSalesUsrState, storageStore_executionEnv] using hperm)) hrhs
  apply assignStorageRef_storage_scalar (hbackend := rfl)
    (er := clipperKickSourceSalesRef evm "tic") (ty := uint96St)
    (loc := uint96Loc (clipperKickSourceSalesBaseSlot evm + ⟨3⟩)
      ⟨20, by decide⟩ (by decide)) (hleaf := by first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
  · exact clipperKickLocalsActivePos_get_sales evm I
  · simp [salesF, clipperKickSourceSalesRef, evalStorageRef, evalStorageRefSteps,
      evalStorageRefStep, clipperEvalKickVarId v evm evmUsr I, valueToKey?,
      EvalResult.bind, EvalResult.ofOption, bind, pure]
  · simp [storageTypeAt?, storageTypeStep?, contract, storageDecls, SaleStructTy,
      uint96St]
  · rfl
  · have hstore := clipperStorageLocStore_uint96_offset20 evmUsr
        (clipperKickSourceSalesBaseSlot evm + ⟨3⟩) ticWord
    simpa only [clipperKickSourceInitializedState, clipperKickSourceTicWord]
      using hstore

end Benchmarks.Dss.Clipper
