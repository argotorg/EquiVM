import Benchmarks.WETH9.TransferFrom

/-!
# WETH9 `transfer(address,uint256)` refinement

`transfer(dst, wad)` desugars (Stele `transferTransition.body`) to
`transferFrom(msg.sender, dst, wad)` followed by returning the bool.  On the solc 0.5.16 runtime the
`transfer` dispatch (pc 644) pushes `msg.sender` for `src` and converges on the *same* internal body
at pc 1087 as public `transferFrom` — so the body always takes the `src == caller` (SkipSender)
branch: no allowance logic, only the two balance stores.  The EVM body lemmas (`weth9TF*` in
`TransferFromBody.lean`) and a direct post-state account-map equality
are reused directly; only the internal-call wrapper (`1661 → 1087`), the internal-return tail
(`1674 → 361`), and the Stele-side `transferFrom` body on the `src = .address msg.sender` bind-store
are proved here.
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000
set_option maxHeartbeats 1000000

namespace Benchmarks.WETH9

/-! ## Decoded arguments for `transfer(dst, wad)`

`dst` is the first argument (`calldata[4]`), `wad` the second (`calldata[36]`).  Note these overlap
the `transferFrom` `src`/`dst` calldata offsets, so `tfSrcWord`/`tfSrcMasked` (both `calldata[4]`)
and `tfDstWord` (`calldata[36]`) reconcile the storage slots via `tfBalSrcSlot_eq`. -/

abbrev xferDstWord (I : ExecutionEnv) : UInt256 := calldataWord I.calldata 4
abbrev xferWadWord (I : ExecutionEnv) : UInt256 := calldataWord I.calldata 36
abbrev xferDstMasked (I : ExecutionEnv) : UInt256 := UInt256.land solcAddrMask (xferDstWord I)

abbrev xferDstVal (I : ExecutionEnv) : Value := .address (AccountAddress.ofNat (xferDstWord I).toNat)
abbrev xferWadVal (I : ExecutionEnv) : Value := .int (Int.ofNat (xferWadWord I).toNat)

/-- The `transfer` public store (decoded `dst`, `wad`). -/
abbrev transferStore (I : ExecutionEnv) : Store :=
  ((∅ : Store).insert "dst" (xferDstVal I)).insert "wad" (xferWadVal I)

/-- The internal `transferFrom(msg.sender, dst, wad)` callee store (`src` bound to `msg.sender`). -/
abbrev transferCallStore (I : ExecutionEnv) : Store :=
  (((∅ : Store).insert "wad" (xferWadVal I)).insert "dst" (xferDstVal I)).insert "src"
    (.address I.source)

theorem transferCallStore_bind (I : ExecutionEnv) :
    bindParams? (transferFromTransition.params.map Param.toFunctionParam)
        [.address I.source, xferDstVal I, xferWadVal I] = some (transferCallStore I) := by
  rfl

theorem xferDecode_ok {I : ExecutionEnv} (hsz68 : 68 ≤ I.calldata.size) :
    config.externalABI.decodeCalldata? (transferTransition.params.map Param.name)
      (transitionSignature transferTransition).paramTypes I.calldata = some (transferStore I) := by
  show config.externalABI.decodeCalldata? ["dst", "wad"] [addr, uint256]
    I.calldata = _
  simpa [transferStore, xferDstVal, xferWadVal, xferDstWord, xferWadWord, calldataWord]
    using decodeCalldata_legacyAddress_uint256_ok
      (cd := I.calldata) (x := "dst") (y := "wad") hsz68

theorem xferDecode_none_short {I : ExecutionEnv}
    (hsz4 : 4 ≤ I.calldata.size) (hshort : I.calldata.size < 68) :
    config.externalABI.decodeCalldata? (transferTransition.params.map Param.name)
      (transitionSignature transferTransition).paramTypes I.calldata = none := by
  show config.externalABI.decodeCalldata? ["dst", "wad"] [addr, uint256]
    I.calldata = none
  simpa using decodeCalldata_legacyAddress_uint256_none_short
    (cd := I.calldata) (x := "dst") (y := "wad") hsz4 hshort

theorem weth9SelectorDispatchTransfer {I : ExecutionEnv} (hsel : selIs I (weth9SelBytes 8)) :
    selectorDispatchMsg contract I.calldata = some transferTransition := by
  have hcd : I.calldata.extract 0 4 = weth9SelBytes 8 := (byteArray_eq_of_beq hsel).symm
  rw [selectorDispatchMsg_eq_dispatchList contract I.calldata]
  simp only [contract, dispatchList, selectorOf, hcd,
    weth9NameSelectorBytes, weth9ApproveSelectorBytes, weth9TotalSupplySelectorBytes,
    weth9TransferFromSelectorBytes, weth9WithdrawSelectorBytes, weth9DecimalsSelectorBytes,
    weth9BalanceOfSelectorBytes, weth9SymbolSelectorBytes, weth9TransferSelectorBytes]
  native_decide

/-! ## Storage slots and reconciliations

`balanceOf[src]` (with `src = msg.sender`) lives at `callerBalSlot I = wtfBalSlot (solcSourceWord I)`;
`balanceOf[dst]` (with `dst = calldata[4]`) at `xferDstSlot I = wtfBalSlot (xferDstMasked I)`. -/

abbrev xferDstBalRef (I : ExecutionEnv) : EvaledStorageRef :=
  { base := "balanceOf", steps := [.mindex (.address (AccountAddress.ofNat (xferDstWord I).toNat))] }
def xferDstSlot (I : ExecutionEnv) : UInt256 :=
  balanceOfSlot (.address (AccountAddress.ofNat (xferDstWord I).toNat))

theorem xfer_callerBalSlot_eq (I : ExecutionEnv) :
    callerBalSlot I = solcMappingSlot ⟨3⟩ (solcSourceWord I) := by
  unfold callerBalSlot balanceOfSlot solcMappingSlot mapSlot solcSourceWord
  rw [keyValueToWord_address]
theorem xfer_dstSlot_eq (I : ExecutionEnv) : xferDstSlot I = wtfBalSlot (xferDstMasked I) := by
  unfold xferDstSlot xferDstMasked xferDstWord
  exact tfBalSrcSlot_eq I

/-! ## Stele-side store lookups -/

theorem transferCallStore_get_src (I : ExecutionEnv) :
    (transferCallStore I).get? "src" = some (.address I.source) := by
  unfold transferCallStore; simp
theorem transferCallStore_get_dst (I : ExecutionEnv) :
    (transferCallStore I).get? "dst" = some (xferDstVal I) := by
  unfold transferCallStore
  rw [store_get_ne (L := ((∅ : Store).insert "wad" (xferWadVal I)).insert "dst" (xferDstVal I))
    (k := "src") (a := "dst") (.address I.source) (by native_decide)]; simp
theorem transferCallStore_get_wad (I : ExecutionEnv) :
    (transferCallStore I).get? "wad" = some (xferWadVal I) := by
  unfold transferCallStore
  rw [store_get_ne (L := ((∅ : Store).insert "wad" (xferWadVal I)).insert "dst" (xferDstVal I))
    (k := "src") (a := "wad") (.address I.source) (by native_decide)]
  rw [store_get_ne (L := (∅ : Store).insert "wad" (xferWadVal I))
    (k := "dst") (a := "wad") (xferDstVal I) (by native_decide)]; simp
theorem transferStore_index_dst (I : ExecutionEnv) : (transferStore I)["dst"] = xferDstVal I := by
  unfold transferStore; rw [Std.HashMap.getElem_insert]; simp
theorem transferStore_index_wad (I : ExecutionEnv) : (transferStore I)["wad"] = xferWadVal I := by
  unfold transferStore; simp

/-! ## Stele-side storage-ref evaluations (`balanceOf[.var "src"/"dst"]`) -/

theorem xferCall_srcRef (evm : EVM.State) (I : ExecutionEnv) :
    evalStorageRef config { contract := contract, locals := transferCallStore I } evm
      (balanceOfRef (.var "src")) = .ok (callerBalRef I) := by
  simp only [balanceOfRef, evalStorageRef, evalStorageRefSteps, evalStorageRefStep,
    evalExpr?, EvalResult.ofOption, transferCallStore_get_src, valueToKey?, EvalResult.bind,
    bind, pure, callerBalRef]
theorem xferCall_dstRef (evm : EVM.State) (I : ExecutionEnv) :
    evalStorageRef config { contract := contract, locals := transferCallStore I } evm
      (balanceOfRef (.var "dst")) = .ok (xferDstBalRef I) := by
  simp only [balanceOfRef, evalStorageRef, evalStorageRefSteps, evalStorageRefStep,
    evalExpr?, EvalResult.ofOption, transferCallStore_get_dst, valueToKey?, EvalResult.bind,
    bind, pure, xferDstBalRef, xferDstVal]

theorem xferCall_balSrc (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? config { contract := contract, locals := transferCallStore I } evm
      (.storage (balanceOfRef (.var "src"))) =
      .ok (.int (Int.ofNat (evm.storage.load
        (callerBalSlot I)).toNat)) :=
  evalExpr_storage_scalar_value (er := callerBalRef I) (t := .int uint256Int)
    (loc := wordLoc (callerBalSlot I)) (hbase := by simp [balanceOfRef, transferCallStore])
    (xferCall_srcRef evm I)
    (by simp [storageTypeAt?, storageTypeStep?, contract, storageDecls, uint256St]) (by rfl)
    (by simpa [wordLoc, uint256Loc, uint256Int, callerBalSlot] using
      storageLocLoad_uint256 evm.storage (callerBalSlot I))
theorem xferCall_balDst (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? config { contract := contract, locals := transferCallStore I } evm
      (.storage (balanceOfRef (.var "dst"))) =
      .ok (.int (Int.ofNat (evm.storage.load
        (xferDstSlot I)).toNat)) :=
  evalExpr_storage_scalar_value (er := xferDstBalRef I) (t := .int uint256Int)
    (loc := wordLoc (xferDstSlot I)) (hbase := by simp [balanceOfRef, transferCallStore])
    (xferCall_dstRef evm I)
    (by simp [storageTypeAt?, storageTypeStep?, contract, storageDecls, uint256St]) (by rfl)
    (by simpa [wordLoc, uint256Loc, uint256Int, xferDstSlot] using
      storageLocLoad_uint256 evm.storage (xferDstSlot I))

/-! ## Stele-side require / condition / arithmetic evaluations -/

theorem xferCall_ge_true (evm : EVM.State) (I : ExecutionEnv)
    (hle : (xferWadWord I).toNat ≤
      (evm.storage.load (callerBalSlot I)).toNat) :
    evalExpr? config { contract := contract, locals := transferCallStore I } evm
      (.binary .ge (.storage (balanceOfRef (.var "src"))) (.var "wad")) = .ok (.bool true) := by
  conv_lhs => unfold evalExpr?
  rw [xferCall_balSrc evm I]
  simp only [evalExpr?, EvalResult.ofOption, transferCallStore_get_wad, EvalResult.bind, bind,
    evalBinaryOp?, xferWadVal, EvalResult.ok.injEq, Value.bool.injEq, decide_eq_true_eq]
  exact Int.ofNat_le.mpr hle
theorem xferCall_ge_false (evm : EVM.State) (I : ExecutionEnv)
    (hlt : (evm.storage.load (callerBalSlot I)).toNat <
      (xferWadWord I).toNat) :
    evalExpr? config { contract := contract, locals := transferCallStore I } evm
      (.binary .ge (.storage (balanceOfRef (.var "src"))) (.var "wad")) = .ok (.bool false) := by
  conv_lhs => unfold evalExpr?
  rw [xferCall_balSrc evm I]
  simp only [evalExpr?, EvalResult.ofOption, transferCallStore_get_wad, EvalResult.bind, bind,
    evalBinaryOp?, xferWadVal, EvalResult.ok.injEq, Value.bool.injEq, decide_eq_false_iff_not]
  exact fun h => absurd (Int.ofNat_le.mp h) (by omega)

/-- `src != msg.sender` is `false` (`transfer` binds `src = msg.sender`). -/
theorem xferCall_srcNeCaller_false (evm : EVM.State) (I : ExecutionEnv) (hsrc : evm.executionEnv = I) :
    evalExpr? config { contract := contract, locals := transferCallStore I } evm
      (.binary .ne (.var "src") sender) = .ok (.bool false) := by
  simp only [evalExpr?, EvalResult.ofOption, transferCallStore_get_src, sender, envValue, hsrc,
    EvalResult.bind, bind, pure, evalBinaryOp?, beq_self_eq_true, Bool.not_true]
/-- The whole ite guard `(src != caller) && (allowance != max)` short-circuits to `false`. -/
theorem xferCall_cond_false (evm : EVM.State) (I : ExecutionEnv) (hsrc : evm.executionEnv = I) :
    evalExpr? config { contract := contract, locals := transferCallStore I } evm
      (.binary .and (.binary .ne (.var "src") sender)
        (.binary .ne (.storage (allowanceRef (.var "src") sender)) (.intLit maxUint256)))
      = .ok (.bool false) := by
  conv_lhs => unfold evalExpr?
  rw [xferCall_srcNeCaller_false evm I hsrc]
  simp only [EvalResult.bind, bind, pure]

theorem xferCall_sub (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? config { contract := contract, locals := transferCallStore I } evm
      (.binary .sub (.storage (balanceOfRef (.var "src"))) (.var "wad")) =
      .ok (.int (Int.ofNat (evm.storage.load
        (callerBalSlot I)).toNat - Int.ofNat (xferWadWord I).toNat)) := by
  conv_lhs => unfold evalExpr?
  rw [xferCall_balSrc evm I]
  simp only [evalExpr?, EvalResult.ofOption, transferCallStore_get_wad, EvalResult.bind, bind,
    evalBinaryOp?, xferWadVal]
theorem xferCall_add (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? config { contract := contract, locals := transferCallStore I } evm
      (.binary .add (.storage (balanceOfRef (.var "dst"))) (.var "wad")) =
      .ok (.int (Int.ofNat (evm.storage.load
        (xferDstSlot I)).toNat + Int.ofNat (xferWadWord I).toNat)) := by
  conv_lhs => unfold evalExpr?
  rw [xferCall_balDst evm I]
  simp only [evalExpr?, EvalResult.ofOption, transferCallStore_get_wad, EvalResult.bind, bind,
    evalBinaryOp?, xferWadVal]

/-! ## Slot-map functions and the `accountMap` reconciliation to `wtfPostMap` -/

/-- Slot map after `balanceOf[msg.sender] -= wad`. -/
def xferSrcSlots (s : SlotMap) (I : ExecutionEnv) : SlotMap :=
  s.store (callerBalSlot I)
    (UInt256.sub (s.load (callerBalSlot I)) (xferWadWord I))

/-- Slot map after `balanceOf[dst] += wad`. -/
def xferDstSlots (s : SlotMap) (I : ExecutionEnv) : SlotMap :=
  s.store (xferDstSlot I)
    (UInt256.add (s.load (xferDstSlot I)) (xferWadWord I))

theorem xferCall_subT {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) :
    evalExpr? config { contract := contract, locals := transferCallStore I }
      (evm₀.setStorage s)
      (.binary .sub (.storage (balanceOfRef (.var "src"))) (.var "wad")) =
      .ok (.int (Int.ofNat (s.load (callerBalSlot I)).toNat -
        Int.ofNat (xferWadWord I).toNat)) := by
  rw [xferCall_sub, storage_setStorage hex]

theorem xferCall_addT {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) :
    evalExpr? config { contract := contract, locals := transferCallStore I }
      (evm₀.setStorage s)
      (.binary .add (.storage (balanceOfRef (.var "dst"))) (.var "wad")) =
      .ok (.int (Int.ofNat (s.load (xferDstSlot I)).toNat +
        Int.ofNat (xferWadWord I).toNat)) := by
  rw [xferCall_add, storage_setStorage hex]

theorem xferCall_assignSrc {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) :
    assignStorageRef? config { contract := contract, locals := transferCallStore I }
      (evm₀.setStorage s)
      .storage (balanceOfRef (.var "src"))
      (.int (Int.ofNat (s.load (callerBalSlot I)).toNat -
        Int.ofNat (xferWadWord I).toNat)) =
      .ok ({ contract := contract, locals := transferCallStore I },
        evm₀.setStorage (xferSrcSlots s I)) := by
  refine assignStorageRef_storage_scalar_value (hleaf := by simp [uint256St, uint8St]) (er := callerBalRef I) (ty := uint256St)
    (loc := wordLoc (callerBalSlot I)) (hbase := by simp [balanceOfRef, transferCallStore])
    (xferCall_srcRef _ I)
    (by simp [storageTypeAt?, storageTypeStep?, contract, storageDecls, uint256St]) (by rfl)
    (by trivial) ?_
  refine storageLocStore_threaded hex ?_
  rw [show wordLoc (callerBalSlot I) = uint256Loc (callerBalSlot I) from rfl,
    storageLocStore_uint256_int, wordOfInt_sub_natCasts]
  rfl

theorem xferCall_assignDst {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) :
    assignStorageRef? config { contract := contract, locals := transferCallStore I }
      (evm₀.setStorage s) .storage (balanceOfRef (.var "dst"))
      (.int (Int.ofNat (s.load (xferDstSlot I)).toNat +
        Int.ofNat (xferWadWord I).toNat)) =
      .ok ({ contract := contract, locals := transferCallStore I },
        evm₀.setStorage (xferDstSlots s I)) := by
  refine assignStorageRef_storage_scalar_value (hleaf := by simp [uint256St, uint8St]) (er := xferDstBalRef I) (ty := uint256St)
    (loc := wordLoc (xferDstSlot I)) (hbase := by simp [balanceOfRef, transferCallStore])
    (xferCall_dstRef _ I)
    (by simp [storageTypeAt?, storageTypeStep?, contract, storageDecls, uint256St]) (by rfl)
    (by trivial) ?_
  refine storageLocStore_threaded hex ?_
  rw [show wordLoc (xferDstSlot I) = uint256Loc (xferDstSlot I) from rfl,
    storageLocStore_uint256_int, wordOfInt_add_words]
  rfl

theorem xferSkip_accountMap {σ σ₀ A I} {g : Sat256} {acc : Account}
    (hacc : σ.get? I.codeOwner = some acc) :
    ((initState σ σ₀ g A I).setStorage
        (xferDstSlots (xferSrcSlots acc.storage I) I)).accountMap =
      wtfPostMap I σ (solcSourceWord I) (xferDstMasked I) (xferWadWord I) := by
  have hc : ∀ x, UInt256.add (xferWadWord I) x = UInt256.add x (xferWadWord I) :=
    fun x => u256_add_comm _ _
  rw [setStorage_initState_accountMap hacc]
  unfold wtfPostMap wtfSrcDebitedMap
  rw [sstoreAccountMap_of_get? hacc, solcSlotWord_of_get? hacc, sstoreAccountMap_insert_storage,
    solcSlotWord_insert_storage, hc]
  unfold xferDstSlots xferSrcSlots
  rw [xfer_callerBalSlot_eq, xfer_dstSlot_eq]

/-! ## Stele-side `transferFrom` callee body (always SkipSender / balance-revert) -/

/-- `transferFrom(msg.sender, dst, wad)` body, success: `src == caller` short-circuits the allowance
    guard, so it just does the two balance stores and returns `true`. -/
theorem weth9XferCallReturns_skipSenderT {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀)
    (s : SlotMap) {I : ExecutionEnv} (hsrc₀ : evm₀.executionEnv = I) (hwv : I.weiValue = ⟨0⟩)
    (hle : (xferWadWord I).toNat ≤ (s.load (callerBalSlot I)).toNat) :
    (I.perm = true → ExecTransitionBody config contract (evm₀.setStorage s)
      (transferCallStore I) transferFromTransition.body
      (.returned { contract := contract, locals := transferCallStore I }
        (evm₀.setStorage (xferDstSlots (xferSrcSlots s I) I)) (some [.bool true]))) ∧
      (I.perm = false → ExecTransitionBody config contract (evm₀.setStorage s)
        (transferCallStore I) transferFromTransition.body .staticViolation) := by
  set evm := evm₀.setStorage s with hevm
  have hsrc : evm.executionEnv = I := by rw [hevm, setStorage_executionEnv, hsrc₀]
  have hst : evm.storage = s := storage_setStorage hex s
  have hcv : evm.executionEnv.weiValue = ⟨0⟩ := by rw [hsrc]; exact hwv
  have hprefix {result : ExecResult}
      (htail : ExecBlock config { contract := contract, locals := transferCallStore I }
        evm (transferFromTransition.body.drop 3) result) :
      ExecBlock config { contract := contract, locals := transferCallStore I }
        evm transferFromTransition.body result := by
    simp only [transferFromTransition, nonpayable, List.cons_append, List.nil_append]
    refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hcv)) ?_
    refine ExecBlock.consNormal
      (ExecStmt.requireTrue (xferCall_ge_true evm I (by rw [hst]; exact hle))) ?_
    refine ExecBlock.consNormal
      (ExecStmt.iteFalse (result := .ok { contract := contract, locals := transferCallStore I } evm)
        (xferCall_cond_false evm I hsrc) ExecBlock.nil) ?_
    exact htail
  constructor
  · intro hperm
    have hpT : ∀ s', (evm₀.setStorage s').executionEnv.perm = true := fun s' => by
      rw [setStorage_executionEnv, hsrc₀]; exact hperm
    refine ExecFuncBody.execBlockRet (hprefix ?_)
    refine ExecBlock.consNormal
      (ExecStmt.assign (hperm := Or.inr (hpT s)) (xferCall_subT hex s I)
        (xferCall_assignSrc hex s I)) ?_
    refine ExecBlock.consNormal
      (ExecStmt.assign (hperm := Or.inr (hpT _)) (xferCall_addT hex (xferSrcSlots s I) I)
        (xferCall_assignDst hex (xferSrcSlots s I) I)) ?_
    exact ExecBlock.consReturn (ExecStmt.return (evalExprs?_singleton (by simp [evalExpr?, pure])))
  · intro hperm
    exact ExecFuncBody.execBlockStatic (hprefix
      (ExecBlock.consStatic (ExecStmt.assignStatic (xferCall_subT hex s I)
        (xferCall_assignSrc hex s I) (by rw [hevm, setStorage_executionEnv, hsrc₀]; exact hperm))))

theorem weth9XferCallReturns_skipSenderSplit {σ σ₀ A I} {g : Sat256} {acc : Account}
    (hacc : σ.get? I.codeOwner = some acc)
    (hwv : I.weiValue = ⟨0⟩)
    (hle : (xferWadWord I).toNat ≤ (solcSlotWord σ I (callerBalSlot I)).toNat) :
    (I.perm = true → ExecTransitionBody config contract (initState σ σ₀ g A I) (transferCallStore I)
      transferFromTransition.body
      (.returned { contract := contract, locals := transferCallStore I }
        ((initState σ σ₀ g A I).setStorage
          (xferDstSlots (xferSrcSlots acc.storage I) I)) (some [.bool true]))) ∧
      (I.perm = false → ExecTransitionBody config contract (initState σ σ₀ g A I)
        (transferCallStore I) transferFromTransition.body .staticViolation) := by
  have h := weth9XferCallReturns_skipSenderT
    (codeOwnerExists_initState (σ₀ := σ₀) (g := g) (A := A) hacc) acc.storage (I := I)
    (by simp [initState]) hwv (by rw [← solcSlotWord_of_get? hacc]; exact hle)
  rw [setStorage_initState_self hacc] at h
  exact h

theorem weth9XferCallReturns_skipSender {σ σ₀ A I} {g : Sat256} {acc : Account}
    (hacc : σ.get? I.codeOwner = some acc)
    (hwv : I.weiValue = ⟨0⟩)
    (hle : (xferWadWord I).toNat ≤ (solcSlotWord σ I (callerBalSlot I)).toNat)
    (hperm : I.perm = true) :
    ExecTransitionBody config contract (initState σ σ₀ g A I) (transferCallStore I)
      transferFromTransition.body
      (.returned { contract := contract, locals := transferCallStore I }
        ((initState σ σ₀ g A I).setStorage
          (xferDstSlots (xferSrcSlots acc.storage I) I)) (some [.bool true])) :=
  (weth9XferCallReturns_skipSenderSplit hacc hwv hle).1 hperm

/-- `transferFrom(msg.sender, dst, wad)` body, revert: `balanceOf[msg.sender] < wad`. -/
theorem weth9XferCallReverts_bal {σ σ₀ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hlt : (solcSlotWord σ I (callerBalSlot I)).toNat < (xferWadWord I).toNat) :
    ExecTransitionBody config contract (initState σ σ₀ g A I) (transferCallStore I)
      transferFromTransition.body .reverted := by
  set evm := initState σ σ₀ g A I with hevm
  have hsrc : evm.executionEnv = I := rfl
  have hcv : evm.executionEnv.weiValue = ⟨0⟩ := by rw [hsrc]; exact hwv
  have hload : evm.storage.load (callerBalSlot I)
      = solcSlotWord σ I (callerBalSlot I) := storage_initState_load _ _ _ _ _ _
  refine ExecFuncBody.execBlockRevert ?_
  simp only [transferFromTransition, nonpayable, List.cons_append, List.nil_append]
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hcv)) ?_
  exact ExecBlock.consRevert
    (ExecStmt.requireFalse (xferCall_ge_false evm I (by rw [hload]; exact hlt)))

/-! ## Stele-side `transfer` body (the internal `transferFrom` call + return) -/

theorem xferEvalArgs (evm : EVM.State) (I : ExecutionEnv)
    (hsrc : evm.executionEnv.source = I.source) :
    evalExprs? config { contract := contract, locals := transferStore I } evm
      [sender, .var "dst", .var "wad"] =
        .ok [.address I.source, xferDstVal I, xferWadVal I] := by
  have hsrcVal : Value.address evm.executionEnv.source = (.address I.source : Value) := by rw [hsrc]
  simp [evalExprs?, evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, pure, sender,
    envValue, transferStore_index_dst, hsrcVal]

theorem weth9TransferBodyReturns (evm evmPost : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩) (hsrc : evm.executionEnv.source = I.source)
    (hcallee : ExecTransitionBody config contract evm (transferCallStore I)
      transferFromTransition.body
      (.returned { contract := contract, locals := transferCallStore I } evmPost
        (some [.bool true]))) :
    ∃ cs, ExecTransitionBody config contract evm (transferStore I) transferTransition.body
      (.returned cs evmPost (some [.bool true])) := by
  let caller : Frame := { contract := contract, locals := transferStore I }
  let callerAfter : Frame :=
    { contract := contract, locals := (transferStore I).insert "_ok" (.bool true) }
  have hcall : ExecStmt config caller evm
      (.internalCall "transferFrom" [sender, .var "dst", .var "wad"] "_ok")
      (.ok callerAfter evmPost) := by
    simpa [caller, callerAfter] using
      internalCallTransitionReturn (cfg := config) (caller := caller) (evm := evm)
        (calleeEvm := evmPost) (name := "transferFrom")
        (args := [sender, .var "dst", .var "wad"]) (retVar := "_ok")
        (argVals := [.address I.source, xferDstVal I, xferWadVal I])
        (callee := transferFromTransition) (locals := transferCallStore I)
        (calleeStele := { contract := contract, locals := transferCallStore I })
        (value := .bool true) (xferEvalArgs evm I hsrc) rfl (transferCallStore_bind I) hcallee
  have hret : evalExprs? config callerAfter evmPost [.var "_ok"] = .ok [.bool true] := by
    simp [callerAfter, evalExprs?, evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, pure]
  refine ⟨callerAfter, ExecFuncBody.execBlockRet ?_⟩
  rw [transferTransition]
  exact ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
    ExecBlock.consNormal hcall <|
      ExecBlock.consReturn (ExecStmt.return hret)

theorem weth9TransferBodyStatic (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩) (hsrc : evm.executionEnv.source = I.source)
    (hcallee : ExecTransitionBody config contract evm (transferCallStore I)
      transferFromTransition.body .staticViolation) :
    ExecTransitionBody config contract evm (transferStore I)
      transferTransition.body .staticViolation := by
  have hcall : ExecStmt config { contract := contract, locals := transferStore I } evm
      (.internalCall "transferFrom" [sender, .var "dst", .var "wad"] "_ok")
      .staticViolation :=
    ExecStmt.internalCallStatic (xferEvalArgs evm I hsrc) rfl (transferCallStore_bind I) hcallee
  exact ExecFuncBody.execBlockStatic
    (ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv))
      (ExecBlock.consStatic hcall))

theorem weth9TransferBodyReverts (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩) (hsrc : evm.executionEnv.source = I.source)
    (hcallee : ExecTransitionBody config contract evm (transferCallStore I)
      transferFromTransition.body .reverted) :
    ExecTransitionBody config contract evm (transferStore I) transferTransition.body .reverted := by
  let caller : Frame := { contract := contract, locals := transferStore I }
  have hcall : ExecStmt config caller evm
      (.internalCall "transferFrom" [sender, .var "dst", .var "wad"] "_ok") .reverted := by
    exact internalCallTransitionRevert (cfg := config) (caller := caller) (evm := evm)
      (name := "transferFrom") (args := [sender, .var "dst", .var "wad"]) (retVar := "_ok")
      (argVals := [.address I.source, xferDstVal I, xferWadVal I])
      (callee := transferFromTransition) (locals := transferCallStore I)
      (xferEvalArgs evm I hsrc) rfl (transferCallStore_bind I) hcallee
  rw [transferTransition]
  exact ExecFuncBody.execBlockRevert <|
    ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) <|
      ExecBlock.consRevert hcall

/-! ## EVM trace: reach the shared body (pc 1087), internal-return tail, and revert reaches -/

/-- Peel the callvalue guard (pc 644), pass the 2-word length check, decode `(dst, wad)`, and run the
    `1661` wrapper (which pushes `msg.sender` for `src` and `1674` for the internal return) to reach
    the shared body at pc 1087. -/
theorem weth9TransferReachBody {σ σ₀ A I} {g : Sat256}
    (hcode : I.code = weth9Bytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I (weth9SelBytes 8)) :
    ∃ k C, RD weth9Bytecode I g (initState σ σ₀ g A I) ⟨1087⟩
      (xferWadWord I :: xferDstMasked I :: solcSourceWord I :: ⟨1674⟩ ::
        ⟨0⟩ :: xferWadWord I :: xferDstMasked I :: ⟨361⟩ :: [weth9SelWord I])
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  have hsz4 : 4 ≤ I.calldata.size := by omega
  obtain ⟨_, _, h644⟩ := weth9ReachTransfer (σ := σ)
    (σ₀ := σ₀) (A := A) (I := I) (g := g) hcode hsz4 hsize hsel
  obtain ⟨_, _, h658⟩ := solcFunctionGuardPeelOk (gt := ⟨656⟩) h644 hwv
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by jump_dest) (by native_decide) (by native_decide)
  have hlt : UInt256.lt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨64⟩ = ⟨0⟩ :=
    solcDecodeLenCheckOkUnsigned (by simpa using hsz68) hsize
  have h679 := h658.push2 ⟨361⟩ (by native_decide) (by simp)
    |>.push1 ⟨4⟩ (by native_decide) (by simp)
    |>.dup1 (by native_decide) (by simp)
    |>.calldatasize (by native_decide) (by simp)
    |>.sub (by native_decide) (by simp)
    |>.push1 ⟨64⟩ (by native_decide) (by simp)
    |>.dup2 (by native_decide) (by simp)
    |>.lt (by native_decide) (by simp)
    |>.iszero (by native_decide) (by simp)
    |>.push2 ⟨679⟩ (by native_decide) (by simp)
    |>.jumpiT (by native_decide) (by rw [hlt]; decide) (by jump_dest) (by simp)
  obtain ⟨_, _, h1661⟩ := RD.solcAddressUint256ExternalMaskAndJumpMasked (routine := ⟨1661⟩) h679
    (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by jump_dest) (by simp only [List.length_singleton]; omega)
  have h1087 := h1661.jumpdest (by native_decide) (by simp)
    |>.push1 ⟨0⟩ (by native_decide) (by simp)
    |>.push2 ⟨1674⟩ (by native_decide) (by simp)
    |>.caller (by native_decide) (by simp)
    |>.dup5 (by native_decide) (by simp)
    |>.dup5 (by native_decide) (by simp)
    |>.push2 ⟨1087⟩ (by native_decide) (by simp)
    |>.jump (by native_decide) (by jump_dest) (by simp)
  exact ⟨_, _, h1087⟩


/-- From the shared tail at pc 1282 (with the internal-return address `1674` as `ret`), run the two
    balance stores, jump back through the internal-return tail (`1674 → 361`), and encode the boolean
    return `1`. -/
theorem weth9TransferReturnTrueSplit {ee g s0 rdata σ k C} {src dst wad sel : UInt256}
    {mem : ByteArray}
    (h : RD weth9Bytecode ee g s0 ⟨1282⟩
      (⟨0⟩ :: wad :: dst :: src :: ⟨1674⟩ :: ⟨0⟩ :: wad :: dst :: ⟨361⟩ :: [sel])
      mem (UInt256.ofNat 3) rdata σ k C)
    (hsrc : src.toNat < EVM.addressModulus)
    (hdst : dst.toNat < EVM.addressModulus)
    (hmemsize : mem.size = 96) (hread64 : mem.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩) :
    (ee.perm = true ∧
      RDret weth9Bytecode g s0 (wtfPostMap ee σ src dst wad)
        (UInt256.toByteArray (⟨1⟩ : UInt256))) ∨
      (ee.perm = false ∧ RDstatic weth9Bytecode g s0) := by
  rcases weth9TFTailSplit (S := ⟨0⟩ :: wad :: dst :: ⟨361⟩ :: [sel]) h hsrc hdst
    hmemsize hread64 (by jump_dest) (by simp only [List.length_cons, List.length_nil]; omega) with
    ⟨hperm, _, _, h1674⟩ | ⟨hperm, hstatic⟩
  swap
  · exact Or.inr ⟨hperm, hstatic⟩
  refine Or.inl ⟨hperm, ?_⟩
  have h361 := h1674.jumpdest (by native_decide)
      (by simp only [List.length_cons, List.length_nil]; omega)
    |>.swap4 (by native_decide) (by simp only [List.length_cons, List.length_nil]; omega)
    |>.swap3 (by native_decide) (by simp only [List.length_cons, List.length_nil]; omega)
    |>.pop (by native_decide) (by simp only [List.length_cons, List.length_nil]; omega)
    |>.pop (by native_decide) (by simp only [List.length_cons, List.length_nil]; omega)
    |>.pop (by native_decide) (by simp only [List.length_cons, List.length_nil]; omega)
    |>.jump (by native_decide) (by jump_dest)
      (by simp only [List.length_cons, List.length_nil]; omega)
  have hM1size : (wordAt0Mem dst (twoWordHashMem src ⟨3⟩ mem)).size = 96 :=
    wordAt0Mem_size_96 dst (twoWordHashMem_size_96 src ⟨3⟩ hmemsize)
  have hM1read64 : (wordAt0Mem dst (twoWordHashMem src ⟨3⟩ mem)).readWithPadding 64 32
      = UInt256.toByteArray ⟨128⟩ := by
    rw [wordAt0Mem_read64_preserved_word dst (twoWordHashMem_size_96 src ⟨3⟩ hmemsize)]
    exact twoWordHashMem_read64 src ⟨3⟩ hmemsize hread64
  have hretWf : solcReturnBoolFromMemWf weth9Bytecode ⟨361⟩ := by
    unfold solcReturnBoolFromMemWf
    repeat' first | apply And.intro | native_decide
  have hbool : UInt256.isZero (UInt256.isZero (⟨1⟩ : UInt256)) = ⟨1⟩ := by native_decide
  have hmemoutLoad64 :
      (if (⟨64⟩ : UInt256).toNat ≥ (wtfBoolReturnMem src dst wad mem).size then ⟨0⟩
       else UInt256.ofNat (fromByteArrayBigEndian
        ((wtfBoolReturnMem src dst wad mem).readWithPadding (⟨64⟩ : UInt256).toNat 32))) = ⟨128⟩ := by
    refine mloadFreePtrValue (by
        unfold wtfBoolReturnMem
        rw [toByteArray_write32_size_of_le
          (solcScratchReturnMem (wordAt0Mem dst (twoWordHashMem src ⟨3⟩ mem)) wad)
          (UInt256.isZero (UInt256.isZero (⟨1⟩ : UInt256))) 128 160 160
          (solcScratchReturnMem_size wad hM1size)
          (by rw [solcScratchReturnMem_size wad hM1size]; decide) (by decide)]
        decide) ?_
    unfold wtfBoolReturnMem
    rw [write32_read_below _ _ 128 64 (by rw [toByteArray_size])
      (by rw [solcScratchReturnMem_size wad hM1size]; omega) (by omega)]
    exact solcScratchReturnMem_read64 wad hM1size hM1read64
  have hread128 : (wtfBoolReturnMem src dst wad mem).readWithPadding 128 32
      = UInt256.toByteArray (UInt256.isZero (UInt256.isZero (⟨1⟩ : UInt256))) := by
    unfold wtfBoolReturnMem
    exact toByteArray_write32_read_back
      (solcScratchReturnMem (wordAt0Mem dst (twoWordHashMem src ⟨3⟩ mem)) wad)
      (UInt256.isZero (UInt256.isZero (⟨1⟩ : UInt256))) 128
      (by rw [solcScratchReturnMem_size wad hM1size]; decide)
  have hret := RD.solcReturnBoolFromMem h361 hretWf
    (solcScratchReturnMem_mload64 wad hM1size hM1read64) (by rfl) hmemoutLoad64 hread128
    (by simp only [List.length_cons, List.length_nil]; omega)
  simpa [hbool] using hret

/-- `callvalue ≠ 0`: the payable guard at pc 644 reverts. -/
theorem weth9TransferGuardRev {σ σ₀ A I} {g : Sat256}
    (hcode : I.code = weth9Bytecode) (hwv : I.weiValue ≠ ⟨0⟩)
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I (weth9SelBytes 8)) :
    RDrev weth9Bytecode g (initState σ σ₀ g A I) := by
  obtain ⟨_, _, h644⟩ := weth9ReachTransfer (σ := σ)
    (σ₀ := σ₀) (A := A) (I := I) (g := g) hcode hsz4 hsize hsel
  exact solcFunctionGuardPeelRev (gt := ⟨656⟩) h644 hwv
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide)

/-- Short calldata (`< 68`, but `callvalue = 0`): the 2-word length check reverts. -/
theorem weth9TransferDecodeFailRev {σ σ₀ A I} {g : Sat256}
    (hcode : I.code = weth9Bytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsz4 : 4 ≤ I.calldata.size) (hshort : I.calldata.size < 68)
    (hsize : I.calldata.size < UInt256.size) (hsel : selIs I (weth9SelBytes 8)) :
    RDrev weth9Bytecode g (initState σ σ₀ g A I) := by
  obtain ⟨_, _, h644⟩ := weth9ReachTransfer (σ := σ)
    (σ₀ := σ₀) (A := A) (I := I) (g := g) hcode hsz4 hsize hsel
  obtain ⟨_, _, h658⟩ := solcFunctionGuardPeelOk (gt := ⟨656⟩) h644 hwv
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by jump_dest) (by native_decide) (by native_decide)
  have hltShort : UInt256.lt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨64⟩ = ⟨1⟩ := by
    apply ult_one
    rw [usub_ofNat_word_toNat (show (⟨4⟩ : UInt256).toNat ≤ I.calldata.size by simpa using hsz4)
      hsize]
    simp only [show (⟨64⟩ : UInt256).toNat = 64 from rfl, show (⟨4⟩ : UInt256).toNat = 4 from rfl]
    omega
  exact h658.push2 ⟨361⟩ (by native_decide) (by simp)
    |>.push1 ⟨4⟩ (by native_decide) (by simp)
    |>.dup1 (by native_decide) (by simp)
    |>.calldatasize (by native_decide) (by simp)
    |>.sub (by native_decide) (by simp)
    |>.push1 ⟨64⟩ (by native_decide) (by simp)
    |>.dup2 (by native_decide) (by simp)
    |>.lt (by native_decide) (by simp)
    |>.iszero (by native_decide) (by simp)
    |>.push2 ⟨679⟩ (by native_decide) (by simp)
    |>.jumpiNT (by native_decide) (by rw [hltShort]; decide) (by simp)
    |>.solcPush1Dup1Revert0 (by native_decide) (by native_decide) (by native_decide) (by simp)

/-- `transfer(address,uint256)` body refines its Stele transition. -/
theorem weth9TransferBodyCore {σ σ₀ A I} {g : UInt256}
    (hcode : I.code = weth9Bytecode) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I (weth9SelBytes 8)) (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor config contract σ σ₀ g A I := by
  obtain ⟨acc, hacc⟩ := Option.ne_none_iff_exists'.1 hexists
  have hsz4 : 4 ≤ I.calldata.size :=
    calldata_size_ge_of_selIs I (weth9SelBytes 8) (by native_decide) hsel
  have hdisp := weth9SelectorDispatchTransfer hsel
  by_cases hwv : I.weiValue = ⟨0⟩
  · by_cases hsz68 : 68 ≤ I.calldata.size
    · -- decode succeeds; reach the shared body at pc 1087 (`src = msg.sender`)
      obtain ⟨_, _, h1087⟩ := weth9TransferReachBody (σ := σ)
        (σ₀ := σ₀) (A := A) (I := I) (g := Sat256.ofUInt256 g) hcode hwv hsz68 hsize hsel
      by_cases hbal : (xferWadWord I).toNat ≤ (solcSlotWord σ I (callerBalSlot I)).toNat
      · -- success (SkipSender): the two balance stores, return `true`
        obtain ⟨_, _, h1124⟩ := weth9TFReqBalanceOk h1087 (solcSourceWord_canonical I)
          (by rw [show wtfBalSlot (solcSourceWord I) = callerBalSlot I from
              (xfer_callerBalSlot_eq I).symm]; exact hbal)
          (by simp only [List.length_cons, List.length_nil]; omega)
        obtain ⟨_, _, h1282⟩ := weth9TFBranchSkipSender h1124 (solcSourceWord_canonical I) rfl
          (by simp only [List.length_cons, List.length_nil]; omega)
        have hXSplit := weth9TransferReturnTrueSplit h1282 (solcSourceWord_canonical I)
          (tfSrcMasked_canonical I)
          (twoWordHashMem_size_96 (solcSourceWord I) ⟨3⟩ solcFreePtrMem_size)
          (wtfBalHashMem_read64 (solcSourceWord I))
        rcases hXSplit with ⟨_hperm, hX⟩ | ⟨hperm, hstatic⟩
        swap
        · exact weth9ReEquivExecStatic hcode hstatic hdisp (xferDecode_ok hsz68)
            (weth9TransferBodyStatic (initState σ σ₀ (Sat256.ofUInt256 g) A I) I
              (by simpa [initState] using hwv) rfl
              ((weth9XferCallReturns_skipSenderSplit
                (g := Sat256.ofUInt256 g) hacc hwv hbal).2 hperm))
        obtain ⟨cs, hbody⟩ := weth9TransferBodyReturns
          (initState σ σ₀ (Sat256.ofUInt256 g) A I)
          ((initState σ σ₀ (Sat256.ofUInt256 g) A I).setStorage
            (xferDstSlots (xferSrcSlots acc.storage I) I)) I
          (by simp only [initState]; exact hwv) (by simp [initState])
          (weth9XferCallReturns_skipSender (hperm := by assumption) (σ := σ) (σ₀ := σ₀)
            (A := A) (I := I) (g := Sat256.ofUInt256 g) hacc hwv hbal)
        exact weth9ReEquivExecGen (t := transferTransition) hcode hX hdisp (xferDecode_ok hsz68)
          hbody (by rw [xferSkip_accountMap hacc])
          (returnEquiv_of_encode (by simpa [boolTy] using boolTrueReturnEncoding))
      · -- balance revert: `balanceOf[msg.sender] < wad`
        have hrev := weth9TFReqBalanceRev h1087 (solcSourceWord_canonical I)
          (by rw [show wtfBalSlot (solcSourceWord I) = callerBalSlot I from
              (xfer_callerBalSlot_eq I).symm]; omega)
          (by simp only [List.length_cons, List.length_nil]; omega)
        exact weth9ReEquivExecRev hcode hrev hdisp (xferDecode_ok hsz68)
          (weth9TransferBodyReverts (initState σ σ₀ (Sat256.ofUInt256 g) A I) I
            (by simp only [initState]; exact hwv) (by simp [initState])
            (weth9XferCallReverts_bal (σ := σ) (σ₀ := σ₀)
              (A := A) (I := I) (g := Sat256.ofUInt256 g) hwv (by omega)))
    · -- calldata < 68: decode failure
      exact weth9ReEquivDecodeFailed hcode
        (weth9TransferDecodeFailRev (g := Sat256.ofUInt256 g) hcode hwv hsz4 (by omega) hsize hsel)
        hdisp (xferDecode_none_short hsz4 (by omega))
  · -- callvalue ≠ 0: the payable guard reverts
    exact weth9NonpayableRevert hcode
      (weth9TransferGuardRev (g := Sat256.ofUInt256 g) hcode hwv hsz4 hsize hsel) hdisp
      (fun callargs _ => bodyReverts_nonPayable (by simp only [initState]; exact hwv))

end Benchmarks.WETH9
