import Reasoning.WordArithmetic
import Benchmarks.WETH9.TransferFromDefs

/-!
# WETH9 `transferFrom` source-level (Stele) body

The `transferFromTransition.body` executed on `tfStore I`, in the three success branches
(`src == caller`; `src ≠ caller ∧ allowance == uint(-1)`; `src ≠ caller ∧ allowance ≠ uint(-1)`)
and the two require reverts.  Each success lemma exposes the post-state accountMap as the same
`wtfPostMap` tower the EVM produces, so the refinement bridge uses direct account-map equality.
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000
set_option maxHeartbeats 1000000

namespace Benchmarks.WETH9

/-- The source allowance word `allowance[src][msg.sender]` read from `σ`. -/
abbrev tfAllowWord (I : ExecutionEnv) (σ : AccountMap) : UInt256 :=
  solcSlotWord σ I (wtfAllowSlot I (tfSrcMasked I))

/-- The source `balanceOf[src]` word read from `σ`. -/
abbrev tfBalSrcWord (I : ExecutionEnv) (σ : AccountMap) : UInt256 :=
  solcSlotWord σ I (wtfBalSlot (tfSrcMasked I))

/-! ## Infrastructure: store lookups, wrapping arithmetic, reads, assigns, post-state maps -/


/-! ### Store lookups -/

theorem tfStore_get_balanceOf (I : ExecutionEnv) : (tfStore I).get? "balanceOf" = none := by
  unfold tfStore
  rw [store_get_ne _ _ (by native_decide), store_get_ne _ _ (by native_decide),
    store_get_ne _ _ (by native_decide)]
  simp

theorem tfStore_get_allowance (I : ExecutionEnv) : (tfStore I).get? "allowance" = none := by
  unfold tfStore
  rw [store_get_ne _ _ (by native_decide), store_get_ne _ _ (by native_decide),
    store_get_ne _ _ (by native_decide)]
  simp

theorem tfStore_get_src (I : ExecutionEnv) : (tfStore I).get? "src" = some (tfSrcVal I) := by
  unfold tfStore
  rw [store_get_ne _ _ (by native_decide), store_get_ne _ _ (by native_decide)]
  simp

theorem tfStore_get_wad (I : ExecutionEnv) : (tfStore I).get? "wad" = some (tfWadVal I) := by
  unfold tfStore; simp

theorem tfStore_index_src (I : ExecutionEnv) : (tfStore I)["src"] = tfSrcVal I := by
  unfold tfStore; simp [Std.HashMap.getElem_insert]

theorem tfStore_index_dst (I : ExecutionEnv) : (tfStore I)["dst"] = tfDstVal I := by
  unfold tfStore; simp [Std.HashMap.getElem_insert]

/-! ### Slot-map functions and post-state maps -/

/-- Slot map after `allowance[src][caller] -= wad`. -/
def tfAllowSlots (s : SlotMap) (I : ExecutionEnv) : SlotMap :=
  s.store (wtfAllowSlot I (tfSrcMasked I))
    (UInt256.sub (s.load (wtfAllowSlot I (tfSrcMasked I))) (tfWadWord I))

/-- Slot map after `balanceOf[src] -= wad`. -/
def tfSrcSlots (s : SlotMap) (I : ExecutionEnv) : SlotMap :=
  s.store (wtfBalSlot (tfSrcMasked I))
    (UInt256.sub (s.load (wtfBalSlot (tfSrcMasked I))) (tfWadWord I))

/-- Slot map after `balanceOf[dst] += wad`. -/
def tfDstSlots (s : SlotMap) (I : ExecutionEnv) : SlotMap :=
  s.store (wtfBalSlot (tfDstMasked I))
    (UInt256.add (s.load (wtfBalSlot (tfDstMasked I))) (tfWadWord I))

/-- Skip-case post-state accountMap: `balanceOf[src] -= wad; balanceOf[dst] += wad`. -/
theorem tfSkip_accountMap {σ σ₀ A I} {g : Sat256} {acc : Account}
    (hacc : σ.get? I.codeOwner = some acc) :
    ((initState σ σ₀ g A I).setStorage
        (tfDstSlots (tfSrcSlots acc.storage I) I)).accountMap =
      wtfPostMap I σ (tfSrcMasked I) (tfDstMasked I) (tfWadWord I) := by
  have hc : ∀ x, UInt256.add (tfWadWord I) x = UInt256.add x (tfWadWord I) :=
    fun x => u256_add_comm _ _
  rw [setStorage_initState_accountMap hacc]
  unfold wtfPostMap wtfSrcDebitedMap
  rw [sstoreAccountMap_of_get? hacc, solcSlotWord_of_get? hacc, sstoreAccountMap_insert_storage,
    solcSlotWord_insert_storage]
  rw [hc]
  rfl

/-- Spend-case post-state accountMap: allowance debit then `balanceOf` src/dst. -/
theorem tfSpend_accountMap {σ σ₀ A I} {g : Sat256} {acc : Account}
    (hacc : σ.get? I.codeOwner = some acc) :
    ((initState σ σ₀ g A I).setStorage
        (tfDstSlots (tfSrcSlots (tfAllowSlots acc.storage I) I) I)).accountMap =
      wtfPostMap I (tfAllowDebitMap I σ) (tfSrcMasked I) (tfDstMasked I) (tfWadWord I) := by
  have hc : ∀ x, UInt256.add (tfWadWord I) x = UInt256.add x (tfWadWord I) :=
    fun x => u256_add_comm _ _
  rw [setStorage_initState_accountMap hacc]
  unfold wtfPostMap wtfSrcDebitedMap tfAllowDebitMap
  rw [sstoreAccountMap_of_get? hacc, solcSlotWord_of_get? hacc, sstoreAccountMap_insert_storage,
    solcSlotWord_insert_storage, sstoreAccountMap_insert_storage, solcSlotWord_insert_storage, hc]
  rfl

/-! ### Source-level reads -/

theorem tfEvalSrc (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? config { contract := contract, locals := tfStore I } evm (.var "src") =
      .ok (tfSrcVal I) := by
  simp only [evalExpr?, EvalResult.ofOption]; rw [tfStore_get_src]

theorem tfEvalWad (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? config { contract := contract, locals := tfStore I } evm (.var "wad") =
      .ok (tfWadVal I) := by
  simp only [evalExpr?, EvalResult.ofOption]; rw [tfStore_get_wad]

theorem tfEvalSrcBal (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? config { contract := contract, locals := tfStore I } evm
      (.storage (balanceOfRef (.var "src"))) =
      .ok (.int (Int.ofNat (evm.storage.load
        (wtfBalSlot (tfSrcMasked I))).toNat)) := by
  refine evalExpr_storage_scalar_value
    (stele := { contract := contract, locals := tfStore I }) (slot := balanceOfRef (.var "src"))
    (er := { base := "balanceOf",
             steps := [.mindex (.address (AccountAddress.ofNat (tfSrcWord I).toNat))] })
    (t := .int uint256Int)
    (loc := wordLoc (balanceOfSlot (.address (AccountAddress.ofNat (tfSrcWord I).toNat))))
    (value := .int (Int.ofNat (evm.storage.load
      (wtfBalSlot (tfSrcMasked I))).toNat))
    (hbase := tfStore_get_balanceOf I) ?_ ?_ (by rfl) ?_
  · simp [evalStorageRef, evalStorageRefStep, balanceOfRef, tfSrcVal, valueToKey?,
      EvalResult.bind, EvalResult.ofOption, bind, pure, evalExpr?, tfStore_index_src]
  · simp [storageTypeAt?, storageTypeStep?, contract, storageDecls, uint256St]
  · rw [show wordLoc (balanceOfSlot (.address (AccountAddress.ofNat (tfSrcWord I).toNat)))
        = uint256Loc (balanceOfSlot (.address (AccountAddress.ofNat (tfSrcWord I).toNat))) from rfl,
      storageLocLoad_uint256, tfBalSrcSlot_eq]

theorem tfEvalDstBal (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? config { contract := contract, locals := tfStore I } evm
      (.storage (balanceOfRef (.var "dst"))) =
      .ok (.int (Int.ofNat (evm.storage.load
        (wtfBalSlot (tfDstMasked I))).toNat)) := by
  refine evalExpr_storage_scalar_value
    (stele := { contract := contract, locals := tfStore I }) (slot := balanceOfRef (.var "dst"))
    (er := { base := "balanceOf",
             steps := [.mindex (.address (AccountAddress.ofNat (tfDstWord I).toNat))] })
    (t := .int uint256Int)
    (loc := wordLoc (balanceOfSlot (.address (AccountAddress.ofNat (tfDstWord I).toNat))))
    (value := .int (Int.ofNat (evm.storage.load
      (wtfBalSlot (tfDstMasked I))).toNat))
    (hbase := tfStore_get_balanceOf I) ?_ ?_ (by rfl) ?_
  · simp [evalStorageRef, evalStorageRefStep, balanceOfRef, tfDstVal, valueToKey?,
      EvalResult.bind, EvalResult.ofOption, bind, pure, evalExpr?, tfStore_index_dst]
  · simp [storageTypeAt?, storageTypeStep?, contract, storageDecls, uint256St]
  · rw [show wordLoc (balanceOfSlot (.address (AccountAddress.ofNat (tfDstWord I).toNat)))
        = uint256Loc (balanceOfSlot (.address (AccountAddress.ofNat (tfDstWord I).toNat))) from rfl,
      storageLocLoad_uint256, tfBalDstSlot_eq]

theorem tfEvalAllow (evm : EVM.State) (I : ExecutionEnv) (hsrc : evm.executionEnv = I) :
    evalExpr? config { contract := contract, locals := tfStore I } evm
      (.storage (allowanceRef (.var "src") sender)) =
      .ok (.int (Int.ofNat (evm.storage.load
        (wtfAllowSlot I (tfSrcMasked I))).toNat)) := by
  refine evalExpr_storage_scalar_value
    (stele := { contract := contract, locals := tfStore I })
    (slot := allowanceRef (.var "src") sender)
    (er := { base := "allowance",
             steps := [.mindex (.address (AccountAddress.ofNat (tfSrcWord I).toNat)),
                       .mindex (.address I.source)] })
    (t := .int uint256Int)
    (loc := wordLoc (allowanceSlot (.address (AccountAddress.ofNat (tfSrcWord I).toNat))
      (.address I.source)))
    (value := .int (Int.ofNat (evm.storage.load
      (wtfAllowSlot I (tfSrcMasked I))).toNat))
    (hbase := tfStore_get_allowance I) ?_ ?_ (by rfl) ?_
  · simp [evalStorageRef, evalStorageRefStep, allowanceRef, sender, envValue, hsrc, tfSrcVal,
      valueToKey?, EvalResult.bind, EvalResult.ofOption, bind, pure, evalExpr?, tfStore_index_src]
  · simp [storageTypeAt?, storageTypeStep?, contract, storageDecls, uint256St]
  · rw [show wordLoc (allowanceSlot (.address (AccountAddress.ofNat (tfSrcWord I).toNat))
          (.address I.source))
        = uint256Loc (allowanceSlot (.address (AccountAddress.ofNat (tfSrcWord I).toNat))
          (.address I.source)) from rfl,
      storageLocLoad_uint256, tfAllowSlot_eq]

/-! ### Require / condition evaluations -/

theorem tfEvalSrcBalGe_true (evm : EVM.State) (I : ExecutionEnv)
    (henough : (tfWadWord I).toNat ≤
      (evm.storage.load (wtfBalSlot (tfSrcMasked I))).toNat) :
    evalExpr? config { contract := contract, locals := tfStore I } evm
      (.binary .ge (.storage (balanceOfRef (.var "src"))) (.var "wad")) = .ok (.bool true) := by
  conv_lhs => unfold evalExpr?
  rw [tfEvalSrcBal, tfEvalWad]
  generalize evm.storage.load (wtfBalSlot (tfSrcMasked I)) = w at henough ⊢
  simp [EvalResult.bind, bind, evalBinaryOp?]
  omega

theorem tfEvalSrcBalGe_false (evm : EVM.State) (I : ExecutionEnv)
    (hlt : (evm.storage.load
      (wtfBalSlot (tfSrcMasked I))).toNat < (tfWadWord I).toNat) :
    evalExpr? config { contract := contract, locals := tfStore I } evm
      (.binary .ge (.storage (balanceOfRef (.var "src"))) (.var "wad")) = .ok (.bool false) := by
  conv_lhs => unfold evalExpr?
  rw [tfEvalSrcBal, tfEvalWad]
  generalize evm.storage.load (wtfBalSlot (tfSrcMasked I)) = w at hlt ⊢
  simp [EvalResult.bind, bind, evalBinaryOp?]
  omega

theorem tfEvalSrcNeSender_true (evm : EVM.State) (I : ExecutionEnv)
    (hne : AccountAddress.ofNat (tfSrcWord I).toNat ≠ evm.executionEnv.source) :
    evalExpr? config { contract := contract, locals := tfStore I } evm
      (.binary .ne (.var "src") sender) = .ok (.bool true) := by
  conv_lhs => unfold evalExpr?
  rw [tfEvalSrc]
  simp [EvalResult.bind, bind, evalExpr?, evalBinaryOp?, sender, envValue, tfSrcVal, hne]

theorem tfEvalSrcNeSender_false (evm : EVM.State) (I : ExecutionEnv)
    (heq : AccountAddress.ofNat (tfSrcWord I).toNat = evm.executionEnv.source) :
    evalExpr? config { contract := contract, locals := tfStore I } evm
      (.binary .ne (.var "src") sender) = .ok (.bool false) := by
  conv_lhs => unfold evalExpr?
  rw [tfEvalSrc]
  simp [EvalResult.bind, bind, evalExpr?, evalBinaryOp?, sender, envValue, tfSrcVal, heq]

theorem tfEvalAllowNeMax_true (evm : EVM.State) (I : ExecutionEnv) (hsrc : evm.executionEnv = I)
    (hnotMax : (evm.storage.load
      (wtfAllowSlot I (tfSrcMasked I))).toNat ≠ UInt256.size - 1) :
    evalExpr? config { contract := contract, locals := tfStore I } evm
      (.binary .ne (.storage (allowanceRef (.var "src") sender)) (.intLit maxUint256)) =
      .ok (.bool true) := by
  conv_lhs => unfold evalExpr?
  rw [tfEvalAllow evm I hsrc]
  rw [show evalExpr? config { contract := contract, locals := tfStore I } evm (.intLit maxUint256)
      = .ok (.int maxUint256) by simp only [evalExpr?, pure]]
  generalize evm.storage.load (wtfAllowSlot I (tfSrcMasked I)) = w at hnotMax ⊢
  simp [EvalResult.bind, bind, evalBinaryOp?, maxUint256]
  intro h
  apply hnotMax
  apply Int.ofNat.inj
  have hmaxInt : Int.ofNat (UInt256.size - 1) =
      (115792089237316195423570985008687907853269984665640564039457584007913129639935 : Int) := by
    norm_num [UInt256.size]
  rw [hmaxInt]; exact h

theorem tfEvalAllowNeMax_false (evm : EVM.State) (I : ExecutionEnv) (hsrc : evm.executionEnv = I)
    (hmax : (evm.storage.load
      (wtfAllowSlot I (tfSrcMasked I))).toNat = UInt256.size - 1) :
    evalExpr? config { contract := contract, locals := tfStore I } evm
      (.binary .ne (.storage (allowanceRef (.var "src") sender)) (.intLit maxUint256)) =
      .ok (.bool false) := by
  conv_lhs => unfold evalExpr?
  rw [tfEvalAllow evm I hsrc]
  rw [show evalExpr? config { contract := contract, locals := tfStore I } evm (.intLit maxUint256)
      = .ok (.int maxUint256) by simp only [evalExpr?, pure]]
  generalize evm.storage.load (wtfAllowSlot I (tfSrcMasked I)) = w at hmax ⊢
  simp [EvalResult.bind, bind, evalBinaryOp?, maxUint256, UInt256.size, hmax]

theorem tfEvalCond_skipSender (evm : EVM.State) (I : ExecutionEnv)
    (heq : AccountAddress.ofNat (tfSrcWord I).toNat = evm.executionEnv.source) :
    evalExpr? config { contract := contract, locals := tfStore I } evm
      (.binary .and (.binary .ne (.var "src") sender)
        (.binary .ne (.storage (allowanceRef (.var "src") sender)) (.intLit maxUint256))) =
      .ok (.bool false) := by
  conv_lhs => unfold evalExpr?
  rw [tfEvalSrcNeSender_false evm I heq]
  simp only [EvalResult.bind, bind, pure]

theorem tfEvalCond_skipMax (evm : EVM.State) (I : ExecutionEnv) (hsrc : evm.executionEnv = I)
    (hne : AccountAddress.ofNat (tfSrcWord I).toNat ≠ evm.executionEnv.source)
    (hmax : (evm.storage.load
      (wtfAllowSlot I (tfSrcMasked I))).toNat = UInt256.size - 1) :
    evalExpr? config { contract := contract, locals := tfStore I } evm
      (.binary .and (.binary .ne (.var "src") sender)
        (.binary .ne (.storage (allowanceRef (.var "src") sender)) (.intLit maxUint256))) =
      .ok (.bool false) := by
  conv_lhs => unfold evalExpr?
  rw [tfEvalSrcNeSender_true evm I hne]
  simp only [EvalResult.bind, bind]
  rw [tfEvalAllowNeMax_false evm I hsrc hmax]
  rfl

theorem tfEvalCond_spend (evm : EVM.State) (I : ExecutionEnv) (hsrc : evm.executionEnv = I)
    (hne : AccountAddress.ofNat (tfSrcWord I).toNat ≠ evm.executionEnv.source)
    (hnotMax : (evm.storage.load
      (wtfAllowSlot I (tfSrcMasked I))).toNat ≠ UInt256.size - 1) :
    evalExpr? config { contract := contract, locals := tfStore I } evm
      (.binary .and (.binary .ne (.var "src") sender)
        (.binary .ne (.storage (allowanceRef (.var "src") sender)) (.intLit maxUint256))) =
      .ok (.bool true) := by
  conv_lhs => unfold evalExpr?
  rw [tfEvalSrcNeSender_true evm I hne]
  simp only [EvalResult.bind, bind]
  rw [tfEvalAllowNeMax_true evm I hsrc hnotMax]
  rfl

theorem tfEvalAllowGeWad_true (evm : EVM.State) (I : ExecutionEnv) (hsrc : evm.executionEnv = I)
    (hle : (tfWadWord I).toNat ≤ (evm.storage.load
      (wtfAllowSlot I (tfSrcMasked I))).toNat) :
    evalExpr? config { contract := contract, locals := tfStore I } evm
      (.binary .ge (.storage (allowanceRef (.var "src") sender)) (.var "wad")) =
      .ok (.bool true) := by
  conv_lhs => unfold evalExpr?
  rw [tfEvalAllow evm I hsrc, tfEvalWad]
  generalize evm.storage.load (wtfAllowSlot I (tfSrcMasked I)) = w at hle ⊢
  simp [EvalResult.bind, bind, evalBinaryOp?]
  omega

theorem tfEvalAllowGeWad_false (evm : EVM.State) (I : ExecutionEnv) (hsrc : evm.executionEnv = I)
    (hlt : (evm.storage.load
      (wtfAllowSlot I (tfSrcMasked I))).toNat < (tfWadWord I).toNat) :
    evalExpr? config { contract := contract, locals := tfStore I } evm
      (.binary .ge (.storage (allowanceRef (.var "src") sender)) (.var "wad")) =
      .ok (.bool false) := by
  conv_lhs => unfold evalExpr?
  rw [tfEvalAllow evm I hsrc, tfEvalWad]
  generalize evm.storage.load (wtfAllowSlot I (tfSrcMasked I)) = w at hlt ⊢
  simp [EvalResult.bind, bind, evalBinaryOp?]
  omega

/-! ### Unchecked arithmetic RHS reads and storage assigns -/

theorem tfEvalSrcSubRaw (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? config { contract := contract, locals := tfStore I } evm
      (.binary .sub (.storage (balanceOfRef (.var "src"))) (.var "wad")) =
      .ok (.int (Int.ofNat (evm.storage.load
        (wtfBalSlot (tfSrcMasked I))).toNat - Int.ofNat (tfWadWord I).toNat)) := by
  conv_lhs => unfold evalExpr?
  rw [tfEvalSrcBal, tfEvalWad]
  simp [EvalResult.bind, bind, evalBinaryOp?]

theorem tfEvalDstAddRaw (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? config { contract := contract, locals := tfStore I } evm
      (.binary .add (.storage (balanceOfRef (.var "dst"))) (.var "wad")) =
      .ok (.int (Int.ofNat (evm.storage.load
        (wtfBalSlot (tfDstMasked I))).toNat + Int.ofNat (tfWadWord I).toNat)) := by
  conv_lhs => unfold evalExpr?
  rw [tfEvalDstBal, tfEvalWad]
  simp [EvalResult.bind, bind, evalBinaryOp?]

theorem tfEvalAllowSubRaw (evm : EVM.State) (I : ExecutionEnv) (hsrc : evm.executionEnv = I) :
    evalExpr? config { contract := contract, locals := tfStore I } evm
      (.binary .sub (.storage (allowanceRef (.var "src") sender)) (.var "wad")) =
      .ok (.int (Int.ofNat (evm.storage.load
        (wtfAllowSlot I (tfSrcMasked I))).toNat - Int.ofNat (tfWadWord I).toNat)) := by
  conv_lhs => unfold evalExpr?
  rw [tfEvalAllow evm I hsrc, tfEvalWad]
  simp [EvalResult.bind, bind, evalBinaryOp?]

/-! ### Threaded reads and assigns -/

theorem tfEvalSrcSubRawT {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) :
    evalExpr? config { contract := contract, locals := tfStore I } (evm₀.setStorage s)
      (.binary .sub (.storage (balanceOfRef (.var "src"))) (.var "wad")) =
      .ok (.int (Int.ofNat (s.load (wtfBalSlot (tfSrcMasked I))).toNat -
        Int.ofNat (tfWadWord I).toNat)) := by
  rw [tfEvalSrcSubRaw, storage_setStorage hex]

theorem tfEvalDstAddRawT {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) :
    evalExpr? config { contract := contract, locals := tfStore I } (evm₀.setStorage s)
      (.binary .add (.storage (balanceOfRef (.var "dst"))) (.var "wad")) =
      .ok (.int (Int.ofNat (s.load (wtfBalSlot (tfDstMasked I))).toNat +
        Int.ofNat (tfWadWord I).toNat)) := by
  rw [tfEvalDstAddRaw, storage_setStorage hex]

theorem tfEvalAllowSubRawT {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (hsrc : evm₀.executionEnv = I) :
    evalExpr? config { contract := contract, locals := tfStore I } (evm₀.setStorage s)
      (.binary .sub (.storage (allowanceRef (.var "src") sender)) (.var "wad")) =
      .ok (.int (Int.ofNat (s.load (wtfAllowSlot I (tfSrcMasked I))).toNat -
        Int.ofNat (tfWadWord I).toNat)) := by
  rw [tfEvalAllowSubRaw _ I (by rw [setStorage_executionEnv]; exact hsrc), storage_setStorage hex]

theorem tfAssignSrc {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) :
    assignStorageRef? config { contract := contract, locals := tfStore I }
      (evm₀.setStorage s)
      .storage (balanceOfRef (.var "src"))
      (.int (Int.ofNat (s.load (wtfBalSlot (tfSrcMasked I))).toNat -
        Int.ofNat (tfWadWord I).toNat)) =
      .ok ({ contract := contract, locals := tfStore I },
        evm₀.setStorage (tfSrcSlots s I)) := by
  refine assignStorageRef_storage_scalar_value (hleaf := by simp [uint256St, uint8St])
    (er := { base := "balanceOf",
             steps := [.mindex (.address (AccountAddress.ofNat (tfSrcWord I).toNat))] })
    (ty := uint256St)
    (loc := wordLoc (balanceOfSlot (.address (AccountAddress.ofNat (tfSrcWord I).toNat))))
    (hbase := tfStore_get_balanceOf I) ?_ ?_ (by rfl) (by trivial) ?_
  · simp [evalStorageRef, evalStorageRefStep, balanceOfRef, tfSrcVal, valueToKey?,
      EvalResult.bind, EvalResult.ofOption, bind, pure, evalExpr?, tfStore_index_src]
  · simp [storageTypeAt?, storageTypeStep?, contract, storageDecls, uint256St]
  · refine storageLocStore_threaded hex ?_
    rw [show wordLoc (balanceOfSlot (.address (AccountAddress.ofNat (tfSrcWord I).toNat)))
        = uint256Loc (balanceOfSlot (.address (AccountAddress.ofNat (tfSrcWord I).toNat))) from rfl,
      storageLocStore_uint256_int, tfBalSrcSlot_eq, wordOfInt_sub_natCasts]
    rfl

theorem tfAssignDst {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) :
    assignStorageRef? config { contract := contract, locals := tfStore I }
      (evm₀.setStorage s)
      .storage (balanceOfRef (.var "dst"))
      (.int (Int.ofNat (s.load (wtfBalSlot (tfDstMasked I))).toNat +
        Int.ofNat (tfWadWord I).toNat)) =
      .ok ({ contract := contract, locals := tfStore I },
        evm₀.setStorage (tfDstSlots s I)) := by
  refine assignStorageRef_storage_scalar_value (hleaf := by simp [uint256St, uint8St])
    (er := { base := "balanceOf",
             steps := [.mindex (.address (AccountAddress.ofNat (tfDstWord I).toNat))] })
    (ty := uint256St)
    (loc := wordLoc (balanceOfSlot (.address (AccountAddress.ofNat (tfDstWord I).toNat))))
    (hbase := tfStore_get_balanceOf I) ?_ ?_ (by rfl) (by trivial) ?_
  · simp [evalStorageRef, evalStorageRefStep, balanceOfRef, tfDstVal, valueToKey?,
      EvalResult.bind, EvalResult.ofOption, bind, pure, evalExpr?, tfStore_index_dst]
  · simp [storageTypeAt?, storageTypeStep?, contract, storageDecls, uint256St]
  · refine storageLocStore_threaded hex ?_
    rw [show wordLoc (balanceOfSlot (.address (AccountAddress.ofNat (tfDstWord I).toNat)))
        = uint256Loc (balanceOfSlot (.address (AccountAddress.ofNat (tfDstWord I).toNat))) from rfl,
      storageLocStore_uint256_int, tfBalDstSlot_eq, wordOfInt_add_words]
    rfl

theorem tfAssignAllow {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (hsrc : evm₀.executionEnv = I) :
    assignStorageRef? config { contract := contract, locals := tfStore I }
      (evm₀.setStorage s)
      .storage (allowanceRef (.var "src") sender)
      (.int (Int.ofNat (s.load (wtfAllowSlot I (tfSrcMasked I))).toNat -
        Int.ofNat (tfWadWord I).toNat)) =
      .ok ({ contract := contract, locals := tfStore I },
        evm₀.setStorage (tfAllowSlots s I)) := by
  refine assignStorageRef_storage_scalar_value (hleaf := by simp [uint256St, uint8St])
    (er := { base := "allowance",
             steps := [.mindex (.address (AccountAddress.ofNat (tfSrcWord I).toNat)),
                       .mindex (.address I.source)] })
    (ty := uint256St)
    (loc := wordLoc (allowanceSlot (.address (AccountAddress.ofNat (tfSrcWord I).toNat))
      (.address I.source)))
    (hbase := tfStore_get_allowance I) ?_ ?_ (by rfl) (by trivial) ?_
  · simp [evalStorageRef, evalStorageRefStep, allowanceRef, sender, envValue, hsrc, tfSrcVal,
      valueToKey?, EvalResult.bind, EvalResult.ofOption, bind, pure, evalExpr?, tfStore_index_src]
  · simp [storageTypeAt?, storageTypeStep?, contract, storageDecls, uint256St]
  · refine storageLocStore_threaded hex ?_
    rw [show wordLoc (allowanceSlot (.address (AccountAddress.ofNat (tfSrcWord I).toNat))
          (.address I.source))
        = uint256Loc (allowanceSlot (.address (AccountAddress.ofNat (tfSrcWord I).toNat))
          (.address I.source)) from rfl,
      storageLocStore_uint256_int, tfAllowSlot_eq, wordOfInt_sub_natCasts]
    rfl

/-! ### Bodies -/

/-- Body, case `src == msg.sender`: the `&&` short-circuits, no allowance spend. -/
theorem weth9TFSteleSkipSenderT {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    {I : ExecutionEnv} (hsrc₀ : evm₀.executionEnv = I) (hwv : I.weiValue = ⟨0⟩)
    (hsrcCaller : AccountAddress.ofNat (tfSrcWord I).toNat = I.source)
    (henough : (tfWadWord I).toNat ≤ (s.load (wtfBalSlot (tfSrcMasked I))).toNat) :
    (I.perm = true → ExecTransitionBody config contract (evm₀.setStorage s)
      (tfStore I) transferFromTransition.body
      (.returned { contract := contract, locals := tfStore I }
        (evm₀.setStorage (tfDstSlots (tfSrcSlots s I) I)) (some [.bool true]))) ∧
      (I.perm = false → ExecTransitionBody config contract (evm₀.setStorage s)
        (tfStore I) transferFromTransition.body .staticViolation) := by
  set evm := evm₀.setStorage s with hevm
  have hsrc : evm.executionEnv = I := by rw [hevm, setStorage_executionEnv, hsrc₀]
  have hst : evm.storage = s := storage_setStorage hex s
  have hwv' : evm.executionEnv.weiValue = ⟨0⟩ := by rw [hsrc]; exact hwv
  have hsrcSource : evm.executionEnv.source = I.source := by rw [hsrc]
  have hprefix {result : ExecResult}
      (htail : ExecBlock config { contract := contract, locals := tfStore I }
        evm (transferFromTransition.body.drop 3) result) :
      ExecBlock config { contract := contract, locals := tfStore I }
        evm transferFromTransition.body result := by
    simp only [transferFromTransition, nonpayable, List.cons_append, List.nil_append]
    refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv')) ?_
    refine ExecBlock.consNormal
      (ExecStmt.requireTrue (tfEvalSrcBalGe_true evm I (by rw [hst]; exact henough))) ?_
    refine ExecBlock.consNormal
      (ExecStmt.iteFalse
        (result := .ok { contract := contract, locals := tfStore I } evm)
        (tfEvalCond_skipSender evm I (by rw [hsrcSource]; exact hsrcCaller))
        ExecBlock.nil) ?_
    exact htail
  constructor
  · intro hperm
    have hpT : ∀ s', (evm₀.setStorage s').executionEnv.perm = true := fun s' => by
      rw [setStorage_executionEnv, hsrc₀]; exact hperm
    refine ExecFuncBody.execBlockRet (hprefix ?_)
    refine ExecBlock.consNormal
      (ExecStmt.assign (hperm := Or.inr (hpT s)) (tfEvalSrcSubRawT hex s I)
        (tfAssignSrc hex s I)) ?_
    refine ExecBlock.consNormal
      (ExecStmt.assign (hperm := Or.inr (hpT _)) (tfEvalDstAddRawT hex (tfSrcSlots s I) I)
        (tfAssignDst hex (tfSrcSlots s I) I)) ?_
    exact ExecBlock.consReturn (ExecStmt.return (evalExprs?_singleton (by simp [evalExpr?, pure])))
  · intro hperm
    exact ExecFuncBody.execBlockStatic (hprefix
      (ExecBlock.consStatic (ExecStmt.assignStatic (tfEvalSrcSubRawT hex s I)
        (tfAssignSrc hex s I) (by rw [hevm, setStorage_executionEnv, hsrc₀]; exact hperm))))

theorem weth9TFSteleSkipSenderSplit {σ σ₀ A I} {g : Sat256} {acc : Account}
    (hacc : σ.get? I.codeOwner = some acc)
    (hwv : I.weiValue = ⟨0⟩)
    (hsrcCaller : AccountAddress.ofNat (tfSrcWord I).toNat = I.source)
    (henough : (tfWadWord I).toNat ≤ (tfBalSrcWord I σ).toNat) :
    (I.perm = true → ∃ evmPost cs, ExecTransitionBody config contract (initState σ σ₀ g A I) (tfStore I)
      transferFromTransition.body (.returned cs evmPost (some [.bool true]))
      ∧ evmPost.accountMap = wtfPostMap I σ (tfSrcMasked I) (tfDstMasked I) (tfWadWord I)) ∧
      (I.perm = false → ExecTransitionBody config contract (initState σ σ₀ g A I)
        (tfStore I) transferFromTransition.body .staticViolation) := by
  have h := weth9TFSteleSkipSenderT
    (codeOwnerExists_initState (σ₀ := σ₀) (g := g) (A := A) hacc) acc.storage (I := I)
    (by simp [initState]) hwv hsrcCaller (by rw [← solcSlotWord_of_get? hacc]; exact henough)
  rw [setStorage_initState_self hacc] at h
  exact ⟨fun hp => ⟨_, _, h.1 hp, tfSkip_accountMap hacc⟩, h.2⟩

theorem weth9TFSteleSkipSender {σ σ₀ A I} {g : Sat256} {acc : Account}
    (hacc : σ.get? I.codeOwner = some acc)
    (hwv : I.weiValue = ⟨0⟩)
    (hsrcCaller : AccountAddress.ofNat (tfSrcWord I).toNat = I.source)
    (henough : (tfWadWord I).toNat ≤ (tfBalSrcWord I σ).toNat)
    (hperm : I.perm = true) :
    ∃ evmPost cs, ExecTransitionBody config contract (initState σ σ₀ g A I) (tfStore I)
      transferFromTransition.body (.returned cs evmPost (some [.bool true]))
      ∧ evmPost.accountMap = wtfPostMap I σ (tfSrcMasked I) (tfDstMasked I) (tfWadWord I)
      :=
  (weth9TFSteleSkipSenderSplit hacc hwv hsrcCaller henough).1 hperm

/-- Body, case `src ≠ msg.sender ∧ allowance == uint(-1)`: no allowance spend. -/
theorem weth9TFSteleSkipMaxT {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    {I : ExecutionEnv} (hsrc₀ : evm₀.executionEnv = I) (hwv : I.weiValue = ⟨0⟩)
    (hsrcNe : AccountAddress.ofNat (tfSrcWord I).toNat ≠ I.source)
    (hmax : (s.load (wtfAllowSlot I (tfSrcMasked I))).toNat = UInt256.size - 1)
    (henough : (tfWadWord I).toNat ≤ (s.load (wtfBalSlot (tfSrcMasked I))).toNat) :
    (I.perm = true → ExecTransitionBody config contract (evm₀.setStorage s)
      (tfStore I) transferFromTransition.body
      (.returned { contract := contract, locals := tfStore I }
        (evm₀.setStorage (tfDstSlots (tfSrcSlots s I) I)) (some [.bool true]))) ∧
      (I.perm = false → ExecTransitionBody config contract (evm₀.setStorage s)
        (tfStore I) transferFromTransition.body .staticViolation) := by
  set evm := evm₀.setStorage s with hevm
  have hsrc : evm.executionEnv = I := by rw [hevm, setStorage_executionEnv, hsrc₀]
  have hst : evm.storage = s := storage_setStorage hex s
  have hwv' : evm.executionEnv.weiValue = ⟨0⟩ := by rw [hsrc]; exact hwv
  have hsrcSource : evm.executionEnv.source = I.source := by rw [hsrc]
  have hprefix {result : ExecResult}
      (htail : ExecBlock config { contract := contract, locals := tfStore I }
        evm (transferFromTransition.body.drop 3) result) :
      ExecBlock config { contract := contract, locals := tfStore I }
        evm transferFromTransition.body result := by
    simp only [transferFromTransition, nonpayable, List.cons_append, List.nil_append]
    refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv')) ?_
    refine ExecBlock.consNormal
      (ExecStmt.requireTrue (tfEvalSrcBalGe_true evm I (by rw [hst]; exact henough))) ?_
    refine ExecBlock.consNormal
      (ExecStmt.iteFalse
        (result := .ok { contract := contract, locals := tfStore I } evm)
        (tfEvalCond_skipMax evm I hsrc
          (by rw [hsrcSource]; exact hsrcNe) (by rw [hst]; exact hmax))
        ExecBlock.nil) ?_
    exact htail
  constructor
  · intro hperm
    have hpT : ∀ s', (evm₀.setStorage s').executionEnv.perm = true := fun s' => by
      rw [setStorage_executionEnv, hsrc₀]; exact hperm
    refine ExecFuncBody.execBlockRet (hprefix ?_)
    refine ExecBlock.consNormal
      (ExecStmt.assign (hperm := Or.inr (hpT s)) (tfEvalSrcSubRawT hex s I)
        (tfAssignSrc hex s I)) ?_
    refine ExecBlock.consNormal
      (ExecStmt.assign (hperm := Or.inr (hpT _)) (tfEvalDstAddRawT hex (tfSrcSlots s I) I)
        (tfAssignDst hex (tfSrcSlots s I) I)) ?_
    exact ExecBlock.consReturn (ExecStmt.return (evalExprs?_singleton (by simp [evalExpr?, pure])))
  · intro hperm
    exact ExecFuncBody.execBlockStatic (hprefix
      (ExecBlock.consStatic (ExecStmt.assignStatic (tfEvalSrcSubRawT hex s I)
        (tfAssignSrc hex s I) (by rw [hevm, setStorage_executionEnv, hsrc₀]; exact hperm))))

theorem weth9TFSteleSkipMaxSplit {σ σ₀ A I} {g : Sat256} {acc : Account}
    (hacc : σ.get? I.codeOwner = some acc)
    (hwv : I.weiValue = ⟨0⟩)
    (hsrcNe : AccountAddress.ofNat (tfSrcWord I).toNat ≠ I.source)
    (hmax : (tfAllowWord I σ).toNat = UInt256.size - 1)
    (henough : (tfWadWord I).toNat ≤ (tfBalSrcWord I σ).toNat) :
    (I.perm = true → ∃ evmPost cs, ExecTransitionBody config contract (initState σ σ₀ g A I) (tfStore I)
      transferFromTransition.body (.returned cs evmPost (some [.bool true]))
      ∧ evmPost.accountMap = wtfPostMap I σ (tfSrcMasked I) (tfDstMasked I) (tfWadWord I)) ∧
      (I.perm = false → ExecTransitionBody config contract (initState σ σ₀ g A I)
        (tfStore I) transferFromTransition.body .staticViolation) := by
  have h := weth9TFSteleSkipMaxT
    (codeOwnerExists_initState (σ₀ := σ₀) (g := g) (A := A) hacc) acc.storage (I := I)
    (by simp [initState]) hwv hsrcNe (by rw [← solcSlotWord_of_get? hacc]; exact hmax)
    (by rw [← solcSlotWord_of_get? hacc]; exact henough)
  rw [setStorage_initState_self hacc] at h
  exact ⟨fun hp => ⟨_, _, h.1 hp, tfSkip_accountMap hacc⟩, h.2⟩

theorem weth9TFSteleSkipMax {σ σ₀ A I} {g : Sat256} {acc : Account}
    (hacc : σ.get? I.codeOwner = some acc)
    (hwv : I.weiValue = ⟨0⟩)
    (hsrcNe : AccountAddress.ofNat (tfSrcWord I).toNat ≠ I.source)
    (hmax : (tfAllowWord I σ).toNat = UInt256.size - 1)
    (henough : (tfWadWord I).toNat ≤ (tfBalSrcWord I σ).toNat)
    (hperm : I.perm = true) :
    ∃ evmPost cs, ExecTransitionBody config contract (initState σ σ₀ g A I) (tfStore I)
      transferFromTransition.body (.returned cs evmPost (some [.bool true]))
      ∧ evmPost.accountMap = wtfPostMap I σ (tfSrcMasked I) (tfDstMasked I) (tfWadWord I)
      :=
  (weth9TFSteleSkipMaxSplit hacc hwv hsrcNe hmax henough).1 hperm

/-- Body, case `src ≠ msg.sender ∧ allowance ≠ uint(-1) ∧ allowance ≥ wad`: spend the allowance. -/
theorem weth9TFSteleSpendT {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    {I : ExecutionEnv} (hsrc₀ : evm₀.executionEnv = I) (hwv : I.weiValue = ⟨0⟩)
    (hsrcNe : AccountAddress.ofNat (tfSrcWord I).toNat ≠ I.source)
    (hnotMax : (s.load (wtfAllowSlot I (tfSrcMasked I))).toNat ≠ UInt256.size - 1)
    (hallowEnough : (tfWadWord I).toNat ≤
      (s.load (wtfAllowSlot I (tfSrcMasked I))).toNat)
    (henough : (tfWadWord I).toNat ≤ (s.load (wtfBalSlot (tfSrcMasked I))).toNat) :
    (I.perm = true → ExecTransitionBody config contract (evm₀.setStorage s)
      (tfStore I) transferFromTransition.body
      (.returned { contract := contract, locals := tfStore I }
        (evm₀.setStorage (tfDstSlots (tfSrcSlots (tfAllowSlots s I) I) I))
        (some [.bool true]))) ∧
      (I.perm = false → ExecTransitionBody config contract (evm₀.setStorage s)
        (tfStore I) transferFromTransition.body .staticViolation) := by
  set evm := evm₀.setStorage s with hevm
  have hsrc : evm.executionEnv = I := by rw [hevm, setStorage_executionEnv, hsrc₀]
  have hst : evm.storage = s := storage_setStorage hex s
  have hwv' : evm.executionEnv.weiValue = ⟨0⟩ := by rw [hsrc]; exact hwv
  have hsrcSource : evm.executionEnv.source = I.source := by rw [hsrc]
  have hprefix {result : ExecResult}
      (htail : ExecBlock config { contract := contract, locals := tfStore I }
        evm (transferFromTransition.body.drop 2) result) :
      ExecBlock config { contract := contract, locals := tfStore I }
        evm transferFromTransition.body result := by
    simp only [transferFromTransition, nonpayable, List.cons_append, List.nil_append]
    refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv')) ?_
    refine ExecBlock.consNormal
      (ExecStmt.requireTrue (tfEvalSrcBalGe_true evm I (by rw [hst]; exact henough))) ?_
    exact htail
  have hcond := tfEvalCond_spend evm I hsrc
    (by rw [hsrcSource]; exact hsrcNe) (by rw [hst]; exact hnotMax)
  have hallow := tfEvalAllowGeWad_true evm I hsrc (by rw [hst]; exact hallowEnough)
  have hvalue := tfEvalAllowSubRawT hex s I hsrc₀
  have hassign := tfAssignAllow hex s I hsrc₀
  constructor
  · intro hperm
    have hpT : ∀ s', (evm₀.setStorage s').executionEnv.perm = true := fun s' => by
      rw [setStorage_executionEnv, hsrc₀]; exact hperm
    refine ExecFuncBody.execBlockRet (hprefix ?_)
    refine ExecBlock.consNormal
      (ExecStmt.iteTrue (result := .ok { contract := contract, locals := tfStore I }
        (evm₀.setStorage (tfAllowSlots s I))) hcond
        (ExecBlock.consNormal (ExecStmt.requireTrue hallow)
          (ExecBlock.consNormal (ExecStmt.assign (hperm := Or.inr (hpT s)) hvalue hassign)
            ExecBlock.nil))) ?_
    refine ExecBlock.consNormal
      (ExecStmt.assign (hperm := Or.inr (hpT _)) (tfEvalSrcSubRawT hex (tfAllowSlots s I) I)
        (tfAssignSrc hex (tfAllowSlots s I) I)) ?_
    refine ExecBlock.consNormal
      (ExecStmt.assign (hperm := Or.inr (hpT _))
        (tfEvalDstAddRawT hex (tfSrcSlots (tfAllowSlots s I) I) I)
        (tfAssignDst hex (tfSrcSlots (tfAllowSlots s I) I) I)) ?_
    exact ExecBlock.consReturn (ExecStmt.return (evalExprs?_singleton (by simp [evalExpr?, pure])))
  · intro hperm
    exact ExecFuncBody.execBlockStatic (hprefix
      (ExecBlock.consStatic (ExecStmt.iteTrue hcond
        (ExecBlock.consNormal (ExecStmt.requireTrue hallow)
          (ExecBlock.consStatic (ExecStmt.assignStatic hvalue hassign
            (by rw [hevm, setStorage_executionEnv, hsrc₀]; exact hperm)))))))

theorem weth9TFSteleSpendSplit {σ σ₀ A I} {g : Sat256} {acc : Account}
    (hacc : σ.get? I.codeOwner = some acc)
    (hwv : I.weiValue = ⟨0⟩)
    (hsrcNe : AccountAddress.ofNat (tfSrcWord I).toNat ≠ I.source)
    (hnotMax : (tfAllowWord I σ).toNat ≠ UInt256.size - 1)
    (hallowEnough : (tfWadWord I).toNat ≤ (tfAllowWord I σ).toNat)
    (henough : (tfWadWord I).toNat ≤ (tfBalSrcWord I σ).toNat) :
    (I.perm = true → ∃ evmPost cs, ExecTransitionBody config contract (initState σ σ₀ g A I) (tfStore I)
      transferFromTransition.body (.returned cs evmPost (some [.bool true]))
      ∧ evmPost.accountMap
          = wtfPostMap I (tfAllowDebitMap I σ) (tfSrcMasked I) (tfDstMasked I) (tfWadWord I)) ∧
      (I.perm = false → ExecTransitionBody config contract (initState σ σ₀ g A I)
        (tfStore I) transferFromTransition.body .staticViolation) := by
  have h := weth9TFSteleSpendT
    (codeOwnerExists_initState (σ₀ := σ₀) (g := g) (A := A) hacc) acc.storage (I := I)
    (by simp [initState]) hwv hsrcNe (by rw [← solcSlotWord_of_get? hacc]; exact hnotMax)
    (by rw [← solcSlotWord_of_get? hacc]; exact hallowEnough)
    (by rw [← solcSlotWord_of_get? hacc]; exact henough)
  rw [setStorage_initState_self hacc] at h
  exact ⟨fun hp => ⟨_, _, h.1 hp, tfSpend_accountMap hacc⟩, h.2⟩

theorem weth9TFSteleSpend {σ σ₀ A I} {g : Sat256} {acc : Account}
    (hacc : σ.get? I.codeOwner = some acc)
    (hwv : I.weiValue = ⟨0⟩)
    (hsrcNe : AccountAddress.ofNat (tfSrcWord I).toNat ≠ I.source)
    (hnotMax : (tfAllowWord I σ).toNat ≠ UInt256.size - 1)
    (hallowEnough : (tfWadWord I).toNat ≤ (tfAllowWord I σ).toNat)
    (henough : (tfWadWord I).toNat ≤ (tfBalSrcWord I σ).toNat)
    (hperm : I.perm = true) :
    ∃ evmPost cs, ExecTransitionBody config contract (initState σ σ₀ g A I) (tfStore I)
      transferFromTransition.body (.returned cs evmPost (some [.bool true]))
      ∧ evmPost.accountMap
          = wtfPostMap I (tfAllowDebitMap I σ) (tfSrcMasked I) (tfDstMasked I) (tfWadWord I)
      :=
  (weth9TFSteleSpendSplit hacc hwv hsrcNe hnotMax hallowEnough henough).1 hperm

/-- Body, revert case `balanceOf[src] < wad`. -/
theorem weth9TFSteleRevBal {σ σ₀ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hlt : (tfBalSrcWord I σ).toNat < (tfWadWord I).toNat) :
    ExecTransitionBody config contract (initState σ σ₀ g A I) (tfStore I)
      transferFromTransition.body .reverted := by
  have hsrc : (initState σ σ₀ g A I).executionEnv = I := rfl
  have hco : (initState σ σ₀ g A I).executionEnv.codeOwner = I.codeOwner := rfl
  have hwv' : (initState σ σ₀ g A I).executionEnv.weiValue = ⟨0⟩ := by rw [hsrc]; exact hwv
  have hloadSrc : (initState σ σ₀ g A I).storage.load
      (wtfBalSlot (tfSrcMasked I))
      = tfBalSrcWord I σ := storage_initState_load _ _ _ _ _ _
  refine ExecFuncBody.execBlockRevert ?_
  simp only [transferFromTransition, nonpayable, List.cons_append, List.nil_append]
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv')) ?_
  exact ExecBlock.consRevert
    (ExecStmt.requireFalse
      (tfEvalSrcBalGe_false (initState σ σ₀ g A I) I (by rw [hloadSrc]; exact hlt)))

/-- Body, revert case `src ≠ msg.sender ∧ allowance ≠ uint(-1) ∧ allowance < wad`. -/
theorem weth9TFSteleRevAllow {σ σ₀ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hsrcNe : AccountAddress.ofNat (tfSrcWord I).toNat ≠ I.source)
    (hnotMax : (tfAllowWord I σ).toNat ≠ UInt256.size - 1)
    (henough : (tfWadWord I).toNat ≤ (tfBalSrcWord I σ).toNat)
    (hallowLt : (tfAllowWord I σ).toNat < (tfWadWord I).toNat) :
    ExecTransitionBody config contract (initState σ σ₀ g A I) (tfStore I)
      transferFromTransition.body .reverted := by
  have hsrc : (initState σ σ₀ g A I).executionEnv = I := rfl
  have hco : (initState σ σ₀ g A I).executionEnv.codeOwner = I.codeOwner := rfl
  have hwv' : (initState σ σ₀ g A I).executionEnv.weiValue = ⟨0⟩ := by rw [hsrc]; exact hwv
  have hsrcSource : (initState σ σ₀ g A I).executionEnv.source = I.source := by rw [hsrc]
  have hloadSrc : (initState σ σ₀ g A I).storage.load
      (wtfBalSlot (tfSrcMasked I))
      = tfBalSrcWord I σ := storage_initState_load _ _ _ _ _ _
  have hloadAllow : (initState σ σ₀ g A I).storage.load
      (wtfAllowSlot I (tfSrcMasked I))
      = tfAllowWord I σ := storage_initState_load _ _ _ _ _ _
  refine ExecFuncBody.execBlockRevert ?_
  simp only [transferFromTransition, nonpayable, List.cons_append, List.nil_append]
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv')) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue
      (tfEvalSrcBalGe_true (initState σ σ₀ g A I) I (by rw [hloadSrc]; exact henough)))
    ?_
  exact ExecBlock.consRevert
    (ExecStmt.iteTrue (result := .reverted)
      (tfEvalCond_spend (initState σ σ₀ g A I) I hsrc
        (by rw [hsrcSource]; exact hsrcNe) (by rw [hloadAllow]; exact hnotMax))
      (ExecBlock.consRevert
        (ExecStmt.requireFalse
          (tfEvalAllowGeWad_false (initState σ σ₀ g A I) I hsrc
            (by rw [hloadAllow]; exact hallowLt)))))

end Benchmarks.WETH9
