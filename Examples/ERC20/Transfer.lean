import Examples.ERC20.BalanceOf
import Examples.ERC20.Approve

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000
set_option maxHeartbeats 1000000

namespace ERC20

/-! ## ABI decode and source-level body for `transfer(address,uint256)` -/

/-- The raw ABI word for `transfer`'s `to` argument. -/
abbrev transferToWord (I : ExecutionEnv) : UInt256 :=
  uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ + ⟨0⟩ : UInt256).toNat 32)

/-- The raw ABI word for `transfer`'s `value` argument. -/
abbrev transferValueWord (I : ExecutionEnv) : UInt256 :=
  uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ + ⟨32⟩ : UInt256).toNat 32)

abbrev transferToValue (I : ExecutionEnv) : Value :=
  .address (AccountAddress.ofNat (transferToWord I).toNat)

abbrev transferValueValue (I : ExecutionEnv) : Value :=
  .int (Int.ofNat (transferValueWord I).toNat)

abbrev transferStore (I : ExecutionEnv) : Store :=
  ((∅ : Store).insert "to" (transferToValue I)).insert "value" (transferValueValue I)

def transferSenderSlotI (I : ExecutionEnv) : UInt256 :=
  erc20BalanceOfSlot (.address I.source)

def transferToSlot (I : ExecutionEnv) : UInt256 :=
  erc20BalanceOfSlot (.address (AccountAddress.ofNat (transferToWord I).toNat))

/-! Slot-map side: the storage map `s` of the executing account, with `E` its execution
environment (whose `source` is the sender). -/

def transferFromBalanceOf (s : SlotMap) (E : ExecutionEnv) : UInt256 :=
  s.load (transferSenderSlotI E)

abbrev transferFromBalanceValue (s : SlotMap) (E : ExecutionEnv) : Value :=
  .int (Int.ofNat (transferFromBalanceOf s E).toNat)

def transferDebitOf (s : SlotMap) (E I : ExecutionEnv) : UInt256 :=
  UInt256.ofNat ((transferFromBalanceOf s E).toNat - (transferValueWord I).toNat)

/-- The storage map after the sender debit. -/
def transferDebitSlots (s : SlotMap) (E I : ExecutionEnv) : SlotMap :=
  s.store (transferSenderSlotI E) (transferDebitOf s E I)

def transferToBalanceOf (s : SlotMap) (E I : ExecutionEnv) : UInt256 :=
  (transferDebitSlots s E I).load (transferToSlot I)

abbrev transferToBalanceValue (s : SlotMap) (E I : ExecutionEnv) : Value :=
  .int (Int.ofNat (transferToBalanceOf s E I).toNat)

def transferNewToNatOf (s : SlotMap) (E I : ExecutionEnv) : ℕ :=
  (transferToBalanceOf s E I).toNat + (transferValueWord I).toNat

def transferNewToWordOf (s : SlotMap) (E I : ExecutionEnv) : UInt256 :=
  UInt256.ofNat (transferNewToNatOf s E I)

abbrev transferNewToValue (s : SlotMap) (E I : ExecutionEnv) : Value :=
  .int (Int.ofNat (transferNewToNatOf s E I))

/-- The storage map after `transfer`. -/
def transferPostSlots (s : SlotMap) (E I : ExecutionEnv) : SlotMap :=
  (transferDebitSlots s E I).store (transferToSlot I) (transferNewToWordOf s E I)

theorem transferNewToWordOf_toNat (s : SlotMap) (E I : ExecutionEnv)
    (hfit : transferNewToNatOf s E I < UInt256.size) :
    (transferNewToWordOf s E I).toNat = transferNewToNatOf s E I := by
  unfold transferNewToWordOf
  exact ulit_toNat' _ hfit

/-! EVM side: the same words read from the account map `σ`. -/

def transferFromBalanceWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  solcSlotWord σ I (transferSenderSlotI I)

def transferDebitWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.ofNat ((transferFromBalanceWord σ I).toNat - (transferValueWord I).toNat)

def transferToBalanceWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  solcSlotWord (sstoreAccountMap I.codeOwner σ (transferSenderSlotI I) (transferDebitWord σ I))
    I (transferToSlot I)

def transferNewToNat (σ : AccountMap) (I : ExecutionEnv) : ℕ :=
  (transferToBalanceWord σ I).toNat + (transferValueWord I).toNat

def transferNewToWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.ofNat (transferNewToNat σ I)

theorem erc20Decode_transfer_ok {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanon : (transferToWord I).toNat < EVM.addressModulus) :
    decodeCalldata (transferTransition.params.map Param.name)
      (transitionSignature transferTransition).paramTypes I.calldata = some (transferStore I) := by
  show decodeCalldata ["to", "value"] [addr, uint256] I.calldata = _
  simpa [addr, uint256, abiUInt256, transferStore, transferToValue, transferValueValue,
    transferToWord, transferValueWord, calldataWord]
    using decodeCalldata_addr_uint256_ok
      (cd := I.calldata) (x := "to") (y := "value") hsz68 hbig hcanon

theorem erc20Decode_transfer_none_short {I : ExecutionEnv}
    (hsz4 : 4 ≤ I.calldata.size) (hshort : I.calldata.size < 68) :
    decodeCalldata (transferTransition.params.map Param.name)
      (transitionSignature transferTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["to", "value"] [addr, uint256] I.calldata = none
  simpa [addr, uint256, abiUInt256]
    using decodeCalldata_addr_uint256_none_short
      (cd := I.calldata) (x := "to") (y := "value") hsz4 hshort

theorem erc20Decode_transfer_none_noncanon {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hnc : ¬ (transferToWord I).toNat < EVM.addressModulus) :
    decodeCalldata (transferTransition.params.map Param.name)
      (transitionSignature transferTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["to", "value"] [addr, uint256] I.calldata = none
  simpa [addr, uint256, abiUInt256, calldataWord, transferToWord]
    using decodeCalldata_addr_uint256_none_noncanon
      (cd := I.calldata) (x := "to") (y := "value") hsz68 hbig hnc

theorem erc20Decode_transfer_none_huge {I : ExecutionEnv}
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size) :
    decodeCalldata (transferTransition.params.map Param.name)
      (transitionSignature transferTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["to", "value"] [addr, uint256] I.calldata = none
  simpa [addr, uint256, abiUInt256]
    using decodeCalldata_addr_uint256_none_huge
      (cd := I.calldata) (x := "to") (y := "value") hbig

theorem transferStore_to (I : ExecutionEnv) :
    (transferStore I).get? "to" = some (transferToValue I) := by
  rw [transferStore, store_get_ne _ _ (by decide), store_get_self]

theorem transferStore_value (I : ExecutionEnv) :
    (transferStore I).get? "value" = some (transferValueValue I) := by
  rw [transferStore, store_get_self]

theorem transferStore_balanceOf (I : ExecutionEnv) :
    (transferStore I).get? "balanceOf" = none := by
  rw [transferStore, store_get_ne _ _ (by decide), store_get_ne _ _ (by decide)]
  simp

theorem evalExpr_transfer_sender (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? erc20Config { contract := erc20Contract, locals := transferStore I } evm
      sender = .ok (.address evm.executionEnv.source) := by
  simp [sender, evalExpr?, envValue, pure]

theorem evalExpr_transfer_to (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? erc20Config { contract := erc20Contract, locals := transferStore I } evm
      (.var "to") = .ok (transferToValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferStore_to]

theorem evalExpr_transfer_value (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? erc20Config { contract := erc20Contract, locals := transferStore I } evm
      (.var "value") = .ok (transferValueValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferStore_value]

/-- The `Transfer(msg.sender, to, value)` event arguments evaluate at the final frame. -/
theorem evalExprs_transfer_event (evm : EVM.State) (I : ExecutionEnv) :
    evalExprs? erc20Config { contract := erc20Contract, locals := transferStore I }
      evm [sender, .var "to", .var "value"]
      = .ok [.address evm.executionEnv.source, transferToValue I, transferValueValue I] := by
  simp [evalExprs?, evalExpr_transfer_to, evalExpr_transfer_value,
    sender, evalExpr?, envValue, EvalResult.bind, bind, pure]

def transferSenderEvaledRef (evm : EVM.State) : EvaledStorageRef :=
  { base := "balanceOf", steps := [.mindex (.address evm.executionEnv.source)] }

theorem evalStorageRef_transfer_sender_balance (evm : EVM.State) (I : ExecutionEnv) :
    evalStorageRef erc20Config { contract := erc20Contract, locals := transferStore I } evm
      (balanceOfRef sender) = .ok (transferSenderEvaledRef evm) := by
  simp [evalStorageRef, evalStorageRefStep, balanceOfRef, sender, envValue,
    transferSenderEvaledRef, valueToKey?, EvalResult.seqList, EvalResult.bind,
    EvalResult.ofOption, bind, pure, evalExpr?]

def transferToEvaledRef (I : ExecutionEnv) : EvaledStorageRef :=
  { base := "balanceOf",
    steps := [.mindex (.address (AccountAddress.ofNat (transferToWord I).toNat))] }

theorem evalStorageRef_transfer_to_balance (evm : EVM.State) (I : ExecutionEnv) :
    evalStorageRef erc20Config { contract := erc20Contract, locals := transferStore I } evm
      (balanceOfRef (.var "to")) = .ok (transferToEvaledRef I) := by
  simp [evalStorageRef, evalStorageRefStep, balanceOfRef, transferToEvaledRef,
    transferToValue, valueToKey?, EvalResult.seqList, EvalResult.bind, EvalResult.ofOption,
    bind, pure, evalExpr_transfer_to]

section Threaded

variable {evm₀ : EVM.State}

theorem evalExpr_transfer_sender_balance (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) :
    evalExpr? erc20Config { contract := erc20Contract, locals := transferStore I }
      (evm₀.setStorage s) (.storage (balanceOfRef sender)) =
        .ok (transferFromBalanceValue s evm₀.executionEnv) := by
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .int uint256Int)
    (hbase := by simp [transferStore, balanceOfRef])
    (her := evalStorageRef_transfer_sender_balance (evm₀.setStorage s) I)
    (hty := by simp [storageTypeAt?, transferSenderEvaledRef, erc20Contract, erc20StorageDecls,
       uint256Storage, storageTypeStep?])
    (hloc := erc20Config_storage_balanceOf
      (.address (evm₀.setStorage s).executionEnv.source)),
    storage_setStorage hex]
  simp only [transferSenderEvaledRef, setStorage_executionEnv]
  exact congrArg EvalResult.ok (storageLocLoad_uint256 s _)

theorem evalExpr_transfer_require_from_true (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv)
    (henough : (transferValueWord I).toNat ≤ (transferFromBalanceOf s evm₀.executionEnv).toNat) :
    evalExpr? erc20Config { contract := erc20Contract, locals := transferStore I }
      (evm₀.setStorage s)
      (.binary .ge (.storage (balanceOfRef sender)) (.var "value")) = .ok (.bool true) := by
  conv_lhs => unfold evalExpr?
  rw [evalExpr_transfer_sender_balance hex s I]
  simp [evalExpr?, EvalResult.bind, bind, pure, EvalResult.ofOption,
    evalBinaryOp?, transferStore, transferFromBalanceValue, transferValueValue]
  exact henough

theorem evalExpr_transfer_require_from_false (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv)
    (hlt : (transferFromBalanceOf s evm₀.executionEnv).toNat < (transferValueWord I).toNat) :
    evalExpr? erc20Config { contract := erc20Contract, locals := transferStore I }
      (evm₀.setStorage s)
      (.binary .ge (.storage (balanceOfRef sender)) (.var "value")) = .ok (.bool false) := by
  conv_lhs => unfold evalExpr?
  rw [evalExpr_transfer_sender_balance hex s I]
  simp [evalExpr?, EvalResult.bind, bind, pure, EvalResult.ofOption,
    evalBinaryOp?, transferStore, transferFromBalanceValue, transferValueValue]
  omega

theorem evalExpr_transfer_debit (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv)
    (henough : (transferValueWord I).toNat ≤ (transferFromBalanceOf s evm₀.executionEnv).toNat) :
    evalExpr? erc20Config { contract := erc20Contract, locals := transferStore I }
      (evm₀.setStorage s)
      (.binary .sub (.storage (balanceOfRef sender)) (.var "value")) =
        .ok (.int (Int.ofNat (transferDebitOf s evm₀.executionEnv I).toNat)) := by
  have hsub :
      Int.ofNat (transferFromBalanceOf s evm₀.executionEnv).toNat -
          Int.ofNat (transferValueWord I).toNat =
        Int.ofNat ((transferFromBalanceOf s evm₀.executionEnv).toNat -
          (transferValueWord I).toNat) := by
    exact (Int.ofNat_sub henough).symm
  have htoNat : (transferDebitOf s evm₀.executionEnv I).toNat =
      (transferFromBalanceOf s evm₀.executionEnv).toNat - (transferValueWord I).toNat := by
    unfold transferDebitOf
    exact ulit_toNat' _ (lt_of_le_of_lt (Nat.sub_le _ _)
      (transferFromBalanceOf s evm₀.executionEnv).val.isLt)
  conv_lhs => unfold evalExpr?
  rw [evalExpr_transfer_sender_balance hex s I]
  simp [evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, pure,
    transferStore, evalBinaryOp?, transferFromBalanceValue,
    transferValueValue, hsub, htoNat]
  exact hsub

theorem transferAssignSender (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv) :
    assignStorageRef? erc20Config { contract := erc20Contract, locals := transferStore I }
      (evm₀.setStorage s)
      .storage (balanceOfRef sender)
      (.int (Int.ofNat (transferDebitOf s evm₀.executionEnv I).toNat)) =
        .ok ({ contract := erc20Contract, locals := transferStore I },
          evm₀.setStorage (transferDebitSlots s evm₀.executionEnv I)) := by
  simp only [balanceOfRef]
  apply assignStorageRef_storage_scalar (hbackend := rfl)
      (hleaf := Or.inl ⟨_, rfl⟩) (ty := uint256Storage)
      (hbase := by simp [transferStore, balanceOfRef])
      (her := evalStorageRef_transfer_sender_balance (evm₀.setStorage s) I)
      (hty := by simp [storageTypeAt?, transferSenderEvaledRef, erc20Contract, erc20StorageDecls,
         uint256Storage, storageTypeStep?])
      (hloc := erc20Config_storage_balanceOf
        (.address (evm₀.setStorage s).executionEnv.source))
  have := storageLocStore_threaded hex (storageLocStore_uint256 s
    (transferSenderSlotI evm₀.executionEnv) (transferDebitOf s evm₀.executionEnv I))
  simpa [transferDebitSlots, transferSenderSlotI] using this

theorem evalExpr_transfer_to_balance (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) :
    evalExpr? erc20Config { contract := erc20Contract, locals := transferStore I }
      (evm₀.setStorage (transferDebitSlots s evm₀.executionEnv I))
      (.storage (balanceOfRef (.var "to"))) =
        .ok (transferToBalanceValue s evm₀.executionEnv I) := by
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .int uint256Int)
    (hbase := by simp [transferStore, balanceOfRef])
    (her := evalStorageRef_transfer_to_balance _ I)
    (hty := by simp [storageTypeAt?, transferToEvaledRef, erc20Contract, erc20StorageDecls,
       uint256Storage, storageTypeStep?])
    (hloc := erc20Config_storage_balanceOf
      (.address (AccountAddress.ofNat (transferToWord I).toNat))),
    storage_setStorage hex]
  exact congrArg EvalResult.ok (storageLocLoad_uint256 _ _)

theorem evalExpr_transfer_newToBalance (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (hfit : transferNewToNatOf s evm₀.executionEnv I < UInt256.size) :
    evalExpr? erc20Config { contract := erc20Contract, locals := transferStore I }
      (evm₀.setStorage (transferDebitSlots s evm₀.executionEnv I))
      (valueInUInt256 (.binary .add (.storage (balanceOfRef (.var "to"))) (.var "value"))) =
        .ok (transferNewToValue s evm₀.executionEnv I) := by
  unfold transferNewToNatOf at hfit
  simp only [transferNewToValue, transferNewToNatOf]
  conv_lhs =>
    unfold valueInUInt256
    unfold evalExpr?
  simp only [evalExpr?, evalExpr_transfer_to_balance hex s I]
  simp only [evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, pure]
  rw [transferStore_value]
  unfold transferToBalanceValue
  generalize transferToBalanceOf s evm₀.executionEnv I = tb at *
  have hlt : ¬ Int.ofNat (tb.toNat + (transferValueWord I).toNat) ≥ (2 : Int) ^ 256 := by
    exact not_le.mpr (Int.ofNat_lt.mpr (by simpa [UInt256.size] using hfit))
  simp [evalBinaryOp?, transferValueValue, uint256Int, hlt]
  constructor
  · omega
  · have hfitNat : tb.toNat + (transferValueWord I).toNat < 2 ^ 256 := by
      simpa [UInt256.size] using hfit
    omega

theorem evalExpr_transfer_newToBalance_revert (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) (hover : UInt256.size ≤ transferNewToNatOf s evm₀.executionEnv I) :
    evalExpr? erc20Config { contract := erc20Contract, locals := transferStore I }
      (evm₀.setStorage (transferDebitSlots s evm₀.executionEnv I))
      (valueInUInt256 (.binary .add (.storage (balanceOfRef (.var "to"))) (.var "value"))) =
        .revert := by
  unfold transferNewToNatOf at hover
  conv_lhs =>
    unfold valueInUInt256
    unfold evalExpr?
  simp only [evalExpr?, evalExpr_transfer_to_balance hex s I]
  simp only [evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, pure]
  rw [transferStore_value]
  unfold transferToBalanceValue
  generalize transferToBalanceOf s evm₀.executionEnv I = tb at *
  have hge : Int.ofNat (tb.toNat + (transferValueWord I).toNat) ≥ (2 : Int) ^ 256 := by
    rw [UInt256.size] at hover
    exact Int.ofNat_le.mpr hover
  simp [evalBinaryOp?, transferValueValue, uint256Int]
  intro _
  simpa using hge

theorem transferAssignTo (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv)
    (hfit : transferNewToNatOf s evm₀.executionEnv I < UInt256.size) :
    assignStorageRef? erc20Config { contract := erc20Contract, locals := transferStore I }
      (evm₀.setStorage (transferDebitSlots s evm₀.executionEnv I))
      .storage (balanceOfRef (.var "to")) (transferNewToValue s evm₀.executionEnv I) =
        .ok ({ contract := erc20Contract, locals := transferStore I },
          evm₀.setStorage (transferPostSlots s evm₀.executionEnv I)) := by
  simp only [balanceOfRef]
  apply assignStorageRef_storage_scalar (hbackend := rfl)
      (hleaf := Or.inl ⟨_, rfl⟩) (ty := uint256Storage)
      (hbase := by simp [transferStore, balanceOfRef])
      (her := evalStorageRef_transfer_to_balance _ I)
      (hty := by simp [storageTypeAt?, transferToEvaledRef, erc20Contract, erc20StorageDecls,
         uint256Storage, storageTypeStep?])
      (hloc := erc20Config_storage_balanceOf
        (.address (AccountAddress.ofNat (transferToWord I).toNat)))
  rw [← transferNewToWordOf_toNat s evm₀.executionEnv I hfit]
  exact storageLocStore_threaded hex (storageLocStore_uint256 _ (transferToSlot I) _)

theorem erc20TransferBodyReturns (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (henough : (transferValueWord I).toNat ≤ (transferFromBalanceOf s evm₀.executionEnv).toNat)
    (hfit : transferNewToNatOf s evm₀.executionEnv I < UInt256.size)
    (hperm : evm₀.executionEnv.perm = true) :
    ExecTransitionBody erc20Config erc20Contract (evm₀.setStorage s) (transferStore I)
      transferTransition.body
      (.returned { contract := erc20Contract, locals := transferStore I }
        (evm₀.setStorage (transferPostSlots s evm₀.executionEnv I))
        (some [(.bool true)])) := by
  refine ExecFuncBody.execBlockRet ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalCallvalueEq_true (by simpa using hwv))) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_transfer_require_from_true hex s I henough)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign (Or.inr (by simpa using hperm)) (evalExpr_transfer_debit hex s I henough)
      (transferAssignSender hex s I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign (Or.inr (by simpa using hperm))
      (evalExpr_transfer_newToBalance hex s I hfit)
      (transferAssignTo hex s I hfit)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.emit (by simpa using hperm)
      (evalExprs_transfer_event (evm₀.setStorage (transferPostSlots s evm₀.executionEnv I)) I)) ?_
  exact ExecBlock.consReturn (ExecStmt.return (by simp [evalExprs?, evalExpr?, EvalResult.bind, bind, pure]))

/-- Static mode: the body halts at its first storage write (the sender debit). -/
theorem erc20TransferBodyStatic (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (henough : (transferValueWord I).toNat ≤ (transferFromBalanceOf s evm₀.executionEnv).toNat)
    (hperm : evm₀.executionEnv.perm = false) :
    ExecTransitionBody erc20Config erc20Contract (evm₀.setStorage s) (transferStore I)
      transferTransition.body .staticViolation := by
  refine ExecFuncBody.execBlockStatic ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalCallvalueEq_true (by simpa using hwv))) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_transfer_require_from_true hex s I henough)) ?_
  exact ExecBlock.consStatic
    (ExecStmt.assignStatic (evalExpr_transfer_debit hex s I henough)
      (transferAssignSender hex s I) (by simpa using hperm))

theorem erc20TransferBodyReverts_insufficient (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (hlt : (transferFromBalanceOf s evm₀.executionEnv).toNat < (transferValueWord I).toNat) :
    ExecTransitionBody erc20Config erc20Contract (evm₀.setStorage s) (transferStore I)
      transferTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalCallvalueEq_true (by simpa using hwv))) ?_
  exact ExecBlock.consRevert
    (ExecStmt.requireFalse (evalExpr_transfer_require_from_false hex s I hlt))

theorem erc20TransferBodyReverts_overflow (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (henough : (transferValueWord I).toNat ≤ (transferFromBalanceOf s evm₀.executionEnv).toNat)
    (hover : UInt256.size ≤ transferNewToNatOf s evm₀.executionEnv I)
    (hperm : evm₀.executionEnv.perm = true) :
    ExecTransitionBody erc20Config erc20Contract (evm₀.setStorage s) (transferStore I)
      transferTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalCallvalueEq_true (by simpa using hwv))) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_transfer_require_from_true hex s I henough)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign (Or.inr (by simpa using hperm)) (evalExpr_transfer_debit hex s I henough)
      (transferAssignSender hex s I)) ?_
  exact ExecBlock.consRevert
    (ExecStmt.assignExprRevert (evalExpr_transfer_newToBalance_revert hex s I hover))

end Threaded

/-! ## EVM scratch memory and slot facts for `transfer(address,uint256)` -/

abbrev transferSenderWord (I : ExecutionEnv) : UInt256 :=
  approveOwnerWord I

def transferTransferTopic : UInt256 :=
  ⟨0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef⟩

theorem balanceOfKeccakSlot_word (owner : UInt256)
    (hcanon : owner.toNat < EVM.addressModulus) :
    UInt256.ofNat (fromByteArrayBigEndian
        (Ethereum.KEC ((balanceOfHashMem owner).readWithPadding 0 64)))
      = erc20BalanceOfSlot (.address (AccountAddress.ofNat owner.toNat)) := by
  rw [balanceOfHashMem_read0_64]
  unfold erc20BalanceOfSlot erc20MappingSlot
  rw [keyValueToWord_address_of_canonical _ hcanon]
  exact mappingSlot_single owner ⟨0⟩

theorem transferSenderKeccakSlot (I : ExecutionEnv) :
    UInt256.ofNat (fromByteArrayBigEndian
        (Ethereum.KEC ((balanceOfHashMem (transferSenderWord I)).readWithPadding 0 64)))
      = transferSenderSlotI I := by
  rw [balanceOfKeccakSlot_word (transferSenderWord I) (approveOwnerWord_canonical I)]
  unfold transferSenderSlotI transferSenderWord
  rw [approveOwner_ofNat]

theorem transferToKeccakSlot (I : ExecutionEnv)
    (hcanonTo : (transferToWord I).toNat < EVM.addressModulus) :
    UInt256.ofNat (fromByteArrayBigEndian
        (Ethereum.KEC ((balanceOfHashMem (transferToWord I)).readWithPadding 0 64)))
      = transferToSlot I := by
  rw [balanceOfKeccakSlot_word (transferToWord I) hcanonTo]
  rfl

/-- Transfer stores a balance owner key at scratch offset `0x00` before it stores base slot `0`. -/
def transferBalanceOwnerMem (owner : UInt256) : ByteArray :=
  (UInt256.toByteArray owner).write 0 solcFreePtrMem 0 32

theorem transferBalanceOwnerMem_size (owner : UInt256) :
    (transferBalanceOwnerMem owner).size = 96 := by
  unfold transferBalanceOwnerMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by rw [solcFreePtrMem_size]; omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract,
    ByteArray.size_extract, solcFreePtrMem_size, toByteArray_size]
  omega

theorem transferBalanceOwnerMem_writeSlot (owner : UInt256) :
    (UInt256.toByteArray (⟨0⟩ : UInt256)).write 0 (transferBalanceOwnerMem owner) 32 32 =
      balanceOfHashMem owner := by
  unfold transferBalanceOwnerMem balanceOfHashMem balanceOfBaseSlotMem
  rw [write32_eq _ solcFreePtrMem 0 (by rw [toByteArray_size])
      (by rw [solcFreePtrMem_size]; omega)]
  rw [write32_eq _ _ 32 (by rw [toByteArray_size]) (by
    rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
      ByteArray.size_extract, ByteArray.size_extract, solcFreePtrMem_size, toByteArray_size]
    omega)]
  rw [write32_eq _ solcFreePtrMem 32 (by rw [toByteArray_size])
      (by rw [solcFreePtrMem_size]; omega)]
  rw [write32_eq _ _ 0 (by rw [toByteArray_size]) (by
    rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
      ByteArray.size_extract, ByteArray.size_extract, solcFreePtrMem_size, toByteArray_size]
    omega)]
  have hownerFull : (UInt256.toByteArray owner).extract 0 32 = UInt256.toByteArray owner := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray owner).size ≤ 32
      rw [toByteArray_size])
  have hzeroFull :
      (UInt256.toByteArray (⟨0⟩ : UInt256)).extract 0 32 =
        UInt256.toByteArray (⟨0⟩ : UInt256) := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray (⟨0⟩ : UInt256)).size ≤ 32
      rw [toByteArray_size])
  rw [hownerFull, hzeroFull]
  have hsolc0 : solcFreePtrMem.extract 0 0 = ByteArray.empty := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_empty_of_le (by omega)
  rw [hsolc0, ByteArray.empty_append]
  rw [show 0 + 32 = 32 from rfl, show 32 + 32 = 64 from rfl, solcFreePtrMem_size]
  have hleft0 :
      (UInt256.toByteArray owner ++ solcFreePtrMem.extract 32 96).extract 0 32 =
        UInt256.toByteArray owner := by
    rw [extract_append_left _ _ _ _ (by rw [toByteArray_size])]
    exact hownerFull
  rw [hleft0]
  have hleftTail :
      (UInt256.toByteArray owner ++ solcFreePtrMem.extract 32 96).extract 64
          (UInt256.toByteArray owner ++ solcFreePtrMem.extract 32 96).size =
        solcFreePtrMem.extract 64 96 := by
    rw [extract_append_right_window _ _ _ _ (by rw [toByteArray_size]; omega)]
    rw [ByteArray.size_append, toByteArray_size, ByteArray.size_extract, solcFreePtrMem_size]
    rw [extract_extract_BA]
    rfl
  rw [hleftTail]
  have hrightZero :
      (solcFreePtrMem.extract 0 32 ++ UInt256.toByteArray (⟨0⟩ : UInt256) ++
          solcFreePtrMem.extract 64 96).extract 0 0 = ByteArray.empty := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_empty_of_le (by omega)
  rw [hrightZero, ByteArray.empty_append]
  have hrightTail :
      (solcFreePtrMem.extract 0 32 ++ UInt256.toByteArray (⟨0⟩ : UInt256) ++
          solcFreePtrMem.extract 64 96).extract 32
        (solcFreePtrMem.extract 0 32 ++ UInt256.toByteArray (⟨0⟩ : UInt256) ++
          solcFreePtrMem.extract 64 96).size =
      UInt256.toByteArray (⟨0⟩ : UInt256) ++ solcFreePtrMem.extract 64 96 := by
    rw [ByteArray.append_assoc]
    exact extract_append_right' _ _ _ _
      (by rw [ByteArray.size_extract, solcFreePtrMem_size]; omega)
      (by
        rw [ByteArray.size_append, ByteArray.size_extract, solcFreePtrMem_size])
  rw [hrightTail]
  exact ByteArray.append_assoc

theorem balanceOfBaseSlotMem_extract32 :
    balanceOfBaseSlotMem.extract 32 balanceOfBaseSlotMem.size =
      UInt256.toByteArray (⟨0⟩ : UInt256) ++ solcFreePtrMem.extract 64 96 := by
  unfold balanceOfBaseSlotMem
  rw [write32_eq _ solcFreePtrMem 32 (by rw [toByteArray_size])
      (by rw [solcFreePtrMem_size]; omega)]
  have hzeroFull :
      (UInt256.toByteArray (⟨0⟩ : UInt256)).extract 0 32 =
        UInt256.toByteArray (⟨0⟩ : UInt256) := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray (⟨0⟩ : UInt256)).size ≤ 32
      rw [toByteArray_size])
  rw [hzeroFull, show 32 + 32 = 64 from rfl, solcFreePtrMem_size]
  have hrightTail :
      (solcFreePtrMem.extract 0 32 ++ UInt256.toByteArray (⟨0⟩ : UInt256) ++
          solcFreePtrMem.extract 64 96).extract 32
        (solcFreePtrMem.extract 0 32 ++ UInt256.toByteArray (⟨0⟩ : UInt256) ++
          solcFreePtrMem.extract 64 96).size =
      UInt256.toByteArray (⟨0⟩ : UInt256) ++ solcFreePtrMem.extract 64 96 := by
    rw [ByteArray.append_assoc]
    exact extract_append_right' _ _ _ _
      (by rw [ByteArray.size_extract, solcFreePtrMem_size]; omega)
      (by
        rw [ByteArray.size_append, ByteArray.size_extract, solcFreePtrMem_size])
  exact hrightTail

theorem balanceOfBaseSlotMem_extract64 :
    balanceOfBaseSlotMem.extract 64 balanceOfBaseSlotMem.size =
      solcFreePtrMem.extract 64 96 := by
  unfold balanceOfBaseSlotMem
  rw [write32_eq _ solcFreePtrMem 32 (by rw [toByteArray_size])
      (by rw [solcFreePtrMem_size]; omega)]
  have hzeroFull :
      (UInt256.toByteArray (⟨0⟩ : UInt256)).extract 0 32 =
        UInt256.toByteArray (⟨0⟩ : UInt256) := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray (⟨0⟩ : UInt256)).size ≤ 32
      rw [toByteArray_size])
  rw [hzeroFull, show 32 + 32 = 64 from rfl, solcFreePtrMem_size]
  exact extract_append_right' _ _ _ _
    (by
      rw [ByteArray.size_append, ByteArray.size_extract, solcFreePtrMem_size, toByteArray_size]
      omega)
    (by rw [ByteArray.size_append])

theorem balanceOfHashMem_writeOwner_self (owner : UInt256) :
    (UInt256.toByteArray owner).write 0 (balanceOfHashMem owner) 0 32 =
      balanceOfHashMem owner := by
  unfold balanceOfHashMem
  rw [write32_eq _ _ 0 (by rw [toByteArray_size])
      (by omega)]
  rw [write32_eq _ _ 0 (by rw [toByteArray_size])
      (by omega)]
  have hownerFull : (UInt256.toByteArray owner).extract 0 32 = UInt256.toByteArray owner := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray owner).size ≤ 32
      rw [toByteArray_size])
  have hbase0 : balanceOfBaseSlotMem.extract 0 0 = ByteArray.empty := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_empty_of_le (by omega)
  rw [hownerFull, hbase0, ByteArray.empty_append]
  rw [show 0 + 32 = 32 from rfl, balanceOfBaseSlotMem_size]
  have hleftTail :
      (UInt256.toByteArray owner ++ balanceOfBaseSlotMem.extract 32 96).extract 32
          (UInt256.toByteArray owner ++ balanceOfBaseSlotMem.extract 32 96).size =
        balanceOfBaseSlotMem.extract 32 96 := by
    exact extract_append_right' (UInt256.toByteArray owner)
      (balanceOfBaseSlotMem.extract 32 96) 32
      (UInt256.toByteArray owner ++ balanceOfBaseSlotMem.extract 32 96).size
      (by rw [toByteArray_size])
      (by rw [ByteArray.size_append, toByteArray_size])
  have hleftZero :
      (UInt256.toByteArray owner ++ balanceOfBaseSlotMem.extract 32 96).extract 0 0 =
        ByteArray.empty := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_empty_of_le (by omega)
  rw [hleftZero, ByteArray.empty_append, hleftTail]

theorem balanceOfHashMem_extract32 (owner : UInt256) :
    (balanceOfHashMem owner).extract 32 (balanceOfHashMem owner).size =
      balanceOfBaseSlotMem.extract 32 96 := by
  unfold balanceOfHashMem
  rw [write32_eq _ balanceOfBaseSlotMem 0 (by rw [toByteArray_size]) (by omega)]
  have hownerFull : (UInt256.toByteArray owner).extract 0 32 = UInt256.toByteArray owner := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray owner).size ≤ 32
      rw [toByteArray_size])
  have hbase0 : balanceOfBaseSlotMem.extract 0 0 = ByteArray.empty := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_empty_of_le (by omega)
  rw [hownerFull, hbase0, ByteArray.empty_append, show 0 + 32 = 32 from rfl,
    balanceOfBaseSlotMem_size]
  exact extract_append_right' (UInt256.toByteArray owner)
    (balanceOfBaseSlotMem.extract 32 96) 32
    (UInt256.toByteArray owner ++ balanceOfBaseSlotMem.extract 32 96).size
    (by rw [toByteArray_size])
    (by rw [ByteArray.size_append, toByteArray_size])

theorem balanceOfHashMem_writeOwner (old owner : UInt256) :
    (UInt256.toByteArray owner).write 0 (balanceOfHashMem old) 0 32 =
      balanceOfHashMem owner := by
  rw [write32_eq _ _ 0 (by rw [toByteArray_size]) (by omega)]
  have hownerFull : (UInt256.toByteArray owner).extract 0 32 = UInt256.toByteArray owner := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray owner).size ≤ 32
      rw [toByteArray_size])
  have hhash0 : (balanceOfHashMem old).extract 0 0 = ByteArray.empty := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_empty_of_le (by omega)
  rw [hownerFull, hhash0, ByteArray.empty_append]
  rw [show 0 + 32 = 32 from rfl, balanceOfHashMem_size]
  have htail : (balanceOfHashMem old).extract 32 96 =
      balanceOfBaseSlotMem.extract 32 96 := by
    simpa [balanceOfHashMem_size] using balanceOfHashMem_extract32 old
  rw [htail]
  unfold balanceOfHashMem
  rw [write32_eq _ balanceOfBaseSlotMem 0 (by rw [toByteArray_size]) (by omega)]
  have hbase0 : balanceOfBaseSlotMem.extract 0 0 = ByteArray.empty := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_empty_of_le (by omega)
  rw [hownerFull, hbase0, ByteArray.empty_append, show 0 + 32 = 32 from rfl,
    balanceOfBaseSlotMem_size]

theorem balanceOfHashMem_writeSlot_self (owner : UInt256) :
    (UInt256.toByteArray (⟨0⟩ : UInt256)).write 0 (balanceOfHashMem owner) 32 32 =
      balanceOfHashMem owner := by
  unfold balanceOfHashMem
  rw [write32_eq _ balanceOfBaseSlotMem 0 (by rw [toByteArray_size])
      (by omega)]
  have hownerFull : (UInt256.toByteArray owner).extract 0 32 = UInt256.toByteArray owner := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray owner).size ≤ 32
      rw [toByteArray_size])
  have hbase0 : balanceOfBaseSlotMem.extract 0 0 = ByteArray.empty := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_empty_of_le (by omega)
  rw [hownerFull, hbase0, ByteArray.empty_append]
  rw [balanceOfBaseSlotMem_size]
  rw [write32_eq _ _ 32 (by rw [toByteArray_size])
      (by
        rw [ByteArray.size_append, toByteArray_size, ByteArray.size_extract,
          balanceOfBaseSlotMem_size]
        omega)]
  have hleft0 :
      (UInt256.toByteArray owner ++ balanceOfBaseSlotMem.extract 32 96).extract 0 32 =
        UInt256.toByteArray owner := by
    rw [extract_append_left _ _ _ _ (by rw [toByteArray_size])]
    exact hownerFull
  have hleftTail :
      (UInt256.toByteArray owner ++ balanceOfBaseSlotMem.extract 32 96).extract 64
          (UInt256.toByteArray owner ++ balanceOfBaseSlotMem.extract 32 96).size =
        solcFreePtrMem.extract 64 96 := by
    rw [extract_append_right_window _ _ _ _ (by rw [toByteArray_size]; omega)]
    rw [ByteArray.size_append, toByteArray_size, ByteArray.size_extract, balanceOfBaseSlotMem_size]
    rw [extract_extract_BA,
      show 32 + (64 - 32) = 64 from rfl,
      show min (32 + (32 + (min 96 96 - 32) - 32)) 96 = 96 from rfl]
    simpa [balanceOfBaseSlotMem_size] using balanceOfBaseSlotMem_extract64
  have hzeroFull :
      (UInt256.toByteArray (⟨0⟩ : UInt256)).extract 0 32 =
        UInt256.toByteArray (⟨0⟩ : UInt256) := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (by
      change (UInt256.toByteArray (⟨0⟩ : UInt256)).size ≤ 32
      rw [toByteArray_size])
  have hbase32 :
      balanceOfBaseSlotMem.extract 32 96 =
        UInt256.toByteArray (⟨0⟩ : UInt256) ++ solcFreePtrMem.extract 64 96 := by
    simpa [balanceOfBaseSlotMem_size] using balanceOfBaseSlotMem_extract32
  rw [show 0 + 32 = 32 from rfl, hleft0, hleftTail, hzeroFull, hbase32]
  exact ByteArray.append_assoc

/-- Memory after transfer's bool-return encoder overwrites the event data word at `0x80`. -/
def transferReturnMem (toWord value : UInt256) : ByteArray :=
  (UInt256.toByteArray (⟨1⟩ : UInt256)).write 0 (balanceOfReturnMem toWord value) 128 32

theorem transferReturnMem_size (toWord value : UInt256) :
    (transferReturnMem toWord value).size = 160 := by
  unfold transferReturnMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size])
      (by rw [balanceOfReturnMem_size]; omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
    ByteArray.size_extract, ByteArray.size_extract, balanceOfReturnMem_size,
    toByteArray_size]
  omega

theorem transferReturnMem_read64 (toWord value : UInt256) :
    (transferReturnMem toWord value).readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩ := by
  unfold transferReturnMem
  rw [write32_read_below _ _ 128 64 (by rw [toByteArray_size])
      (by rw [balanceOfReturnMem_size]; omega) (by omega),
    balanceOfReturnMem_read64]

theorem transferReturnMem_mload64 (toWord value : UInt256) :
    (if (⟨64⟩ : UInt256).toNat ≥ (transferReturnMem toWord value).size then ⟨0⟩
     else UInt256.ofNat
       (fromByteArrayBigEndian
        ((transferReturnMem toWord value).readWithPadding (⟨64⟩ : UInt256).toNat 32)))
      = ⟨128⟩ :=
  mloadFreePtrValue (by rw [transferReturnMem_size]; decide)
    (transferReturnMem_read64 toWord value)

theorem transferReturnMem_read128 (toWord value : UInt256) :
    (transferReturnMem toWord value).readWithPadding 128 32 =
      UInt256.toByteArray (⟨1⟩ : UInt256) := by
  unfold transferReturnMem
  rw [write32_read_back _ _ _ (by rw [toByteArray_size])
      (by rw [balanceOfReturnMem_size]; omega)]
  apply ByteArray.ext
  rw [ByteArray.data_extract]
  exact Array.extract_eq_self_of_le (by
    change (UInt256.toByteArray (⟨1⟩ : UInt256)).size ≤ 32
    rw [toByteArray_size])

/-- The standard Solidity panic selector word used by checked arithmetic reverts. -/
def transferPanicSelector : UInt256 :=
  ⟨35408467139433450592217433187231851964531694900788300625387963629091585785856⟩

def transferPanicMem0 (mem : ByteArray) : ByteArray :=
  (UInt256.toByteArray transferPanicSelector).write 0 mem 0 32

def transferPanicMem (mem : ByteArray) : ByteArray :=
  (UInt256.toByteArray (⟨17⟩ : UInt256)).write 0 (transferPanicMem0 mem) 4 32

/-- `Error(string)` selector word (`0x08c379a0`) used by Solidity `require` reverts. -/
def transferErrorSelector : UInt256 :=
  ⟨3963877391197344453575983046348115674221700746820753546331534351508065746944⟩

/-- Padded word for `"ERC20: insufficient balance"`. -/
def transferInsufficientBalanceWord : UInt256 :=
  ⟨31354931781638678538084197150757782427756587561755285162078044387127265853440⟩

def transferInsufficientSelectorMem (owner : UInt256) : ByteArray :=
  (UInt256.toByteArray transferErrorSelector).write 0 (balanceOfHashMem owner) 128 32

def transferInsufficientOffsetMem (owner : UInt256) : ByteArray :=
  (UInt256.toByteArray (⟨32⟩ : UInt256)).write 0
    (transferInsufficientSelectorMem owner) 132 32

def transferInsufficientLengthMem (owner : UInt256) : ByteArray :=
  (UInt256.toByteArray (⟨27⟩ : UInt256)).write 0
    (transferInsufficientOffsetMem owner) 164 32

def transferInsufficientStringMem (owner : UInt256) : ByteArray :=
  (UInt256.toByteArray transferInsufficientBalanceWord).write 0
    (transferInsufficientLengthMem owner) 196 32

theorem transferInsufficientSelectorMem_size (owner : UInt256) :
    (transferInsufficientSelectorMem owner).size = 160 := by
  unfold transferInsufficientSelectorMem
  rw [toByteArray_write_eq _ _ _ (by rw [balanceOfHashMem_size]; omega)
      (by rw [balanceOfHashMem_size]; exact lt_usize _ (by norm_num)),
    ByteArray.size_append, ByteArray.size_append, balanceOfHashMem_size, ByteArray_zeroes_size,
    show 128 - 96 = 32 from by norm_num,
    toByteArray_size]

theorem transferInsufficientOffsetMem_size (owner : UInt256) :
    (transferInsufficientOffsetMem owner).size = 164 := by
  unfold transferInsufficientOffsetMem
  rw [write32_eq _ _ 132 (by rw [toByteArray_size])
      (by rw [transferInsufficientSelectorMem_size]; omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
    ByteArray.size_extract, ByteArray.size_extract, transferInsufficientSelectorMem_size,
    toByteArray_size]
  omega

theorem transferInsufficientLengthMem_size (owner : UInt256) :
    (transferInsufficientLengthMem owner).size = 196 := by
  unfold transferInsufficientLengthMem
  rw [write32_eq _ _ 164 (by rw [toByteArray_size])
      (by rw [transferInsufficientOffsetMem_size]),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
    ByteArray.size_extract, ByteArray.size_extract, transferInsufficientOffsetMem_size,
    toByteArray_size]
  omega

theorem transferInsufficientStringMem_size (owner : UInt256) :
    (transferInsufficientStringMem owner).size = 228 := by
  unfold transferInsufficientStringMem
  rw [write32_eq _ _ 196 (by rw [toByteArray_size])
      (by rw [transferInsufficientLengthMem_size]),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
    ByteArray.size_extract, ByteArray.size_extract, transferInsufficientLengthMem_size,
    toByteArray_size]
  omega

theorem transferInsufficientSelectorMem_read64 (owner : UInt256) :
    (transferInsufficientSelectorMem owner).readWithPadding 64 32 =
      UInt256.toByteArray ⟨128⟩ := by
  unfold transferInsufficientSelectorMem
  rw [toByteArray_write_eq _ _ _ (by rw [balanceOfHashMem_size]; omega)
      (by rw [balanceOfHashMem_size]; exact lt_usize _ (by norm_num))]
  rw [readWithPadding_eq_extract _ 64 (by
      rw [ByteArray.size_append, ByteArray.size_append, balanceOfHashMem_size,
        ByteArray_zeroes_size,
        show 128 - 96 = 32 from by norm_num,
        toByteArray_size]
      norm_num)]
  rw [extract_append_left _ _ _ _ (by
    rw [ByteArray.size_append, balanceOfHashMem_size, ByteArray_zeroes_size,
      show 128 - 96 = 32 from by norm_num]
    omega)]
  rw [extract_append_left _ _ _ _ (by rw [balanceOfHashMem_size])]
  rw [← readWithPadding_eq_extract _ 64 (by rw [balanceOfHashMem_size])]
  exact balanceOfHashMem_read64 owner

theorem transferInsufficientOffsetMem_read64 (owner : UInt256) :
    (transferInsufficientOffsetMem owner).readWithPadding 64 32 =
      UInt256.toByteArray ⟨128⟩ := by
  unfold transferInsufficientOffsetMem
  rw [write32_read_below _ _ 132 64 (by rw [toByteArray_size])
      (by rw [transferInsufficientSelectorMem_size]; omega) (by omega),
    transferInsufficientSelectorMem_read64]

theorem transferInsufficientLengthMem_read64 (owner : UInt256) :
    (transferInsufficientLengthMem owner).readWithPadding 64 32 =
      UInt256.toByteArray ⟨128⟩ := by
  unfold transferInsufficientLengthMem
  rw [write32_read_below _ _ 164 64 (by rw [toByteArray_size])
      (by rw [transferInsufficientOffsetMem_size]) (by omega),
    transferInsufficientOffsetMem_read64]

theorem transferInsufficientStringMem_read64 (owner : UInt256) :
    (transferInsufficientStringMem owner).readWithPadding 64 32 =
      UInt256.toByteArray ⟨128⟩ := by
  unfold transferInsufficientStringMem
  rw [write32_read_below _ _ 196 64 (by rw [toByteArray_size])
      (by rw [transferInsufficientLengthMem_size]) (by omega),
    transferInsufficientLengthMem_read64]

theorem transferInsufficientStringMem_mload64 (owner : UInt256) :
    (if (⟨64⟩ : UInt256).toNat ≥ (transferInsufficientStringMem owner).size then ⟨0⟩
     else UInt256.ofNat
       (fromByteArrayBigEndian
        ((transferInsufficientStringMem owner).readWithPadding (⟨64⟩ : UInt256).toNat 32)))
      = ⟨128⟩ :=
  mloadFreePtrValue (by rw [transferInsufficientStringMem_size]; decide)
    (transferInsufficientStringMem_read64 owner)

end ERC20

namespace Reasoning.Reach

theorem RD.erc20PanicOverflowRevert {g : Sat256} {s0 : State} {ee : ExecutionEnv} {k C : ℕ}
    {R : List UInt256} {mem : ByteArray} {rdata : ByteArray}
    {acc : AccountMap}
    (h : RD erc20Bytecode ee g s0 ⟨2507⟩ R mem (UInt256.ofNat 3) rdata acc k C)
    (hov : R.length + 2 ≤ 1024) :
    RDrev erc20Bytecode g s0 := by
  have rd2508 := evm_run h with [ jumpdest ]
  have rd2541 := rd2508.pushConst ERC20.transferPanicSelector
    (width := 32) (op := .PUSH32) (by decide) (by decide) (by evm_ov)
  have rd2543 := evm_run rd2541 with [
    push0,
    raw mstore 0 (ERC20.transferPanicMem0 mem) (UInt256.ofNat 3)
      (by decide) mem_cost
      (by rfl) (by decide) (by evm_ov),
    push1 ⟨17⟩, push1 ⟨4⟩ ]
  have rd2548 := evm_run rd2543 with [
    raw mstore 0 (ERC20.transferPanicMem mem) (UInt256.ofNat 3)
      (by decide) mem_cost
      (by rfl) (by decide) (by evm_ov),
    push1 ⟨36⟩, push0 ]
  exact rd2548.rev 0 (by decide) mem_cost (by evm_ov)

end Reasoning.Reach

namespace ERC20

/-! ## EVM trace for `transfer(address,uint256)` -/

/-- Wrapper pc 274 sets up calldata bounds for `transfer(address,uint256)` and jumps to the
    shared `(address,uint256)` tuple decoder at pc 1945. -/
theorem erc20TransferX_toDecoder {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hreach : ∃ k C, RD erc20Bytecode I g (initState σ σ₀ g A I) ⟨274⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD erc20Bytecode I g (initState σ σ₀ g A I) ⟨1945⟩
        [⟨4⟩, UInt256.ofNat I.calldata.size, ⟨295⟩, ⟨300⟩, sel]
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨k, C, rd⟩ := hreach
  have rd' := evm_run rd with [
    jumpdest, push2 ⟨300⟩, push1 ⟨4⟩, dup1, calldatasize, sub, dup2, add, swap1,
    push2 ⟨295⟩, swap2, swap1, push2 ⟨1945⟩, jump erc20_jd ]
  rw [uadd_word_usub_ofNat_word (c := (⟨4⟩ : UInt256))
    (by rw [show (⟨4⟩ : UInt256).toNat = 4 from by decide]; exact hsz4) hsize] at rd'
  exact ⟨_, _, rd'⟩

theorem erc20TransferX_dec1874_to {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hreach : ∃ k C, RD erc20Bytecode I g (initState σ σ₀ g A I) ⟨274⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD erc20Bytecode I g (initState σ σ₀ g A I) ⟨1874⟩
        [⟨4⟩ + ⟨0⟩, UInt256.ofNat I.calldata.size, ⟨1980⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩,
          ⟨4⟩, UInt256.ofNat I.calldata.size, ⟨295⟩, ⟨300⟩, sel]
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  have hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨64⟩ = ⟨0⟩ :=
    solcDecodeLenCheckOk_4_64 hsz68 hszhi hsize
  obtain ⟨k, C, rd⟩ := erc20TransferX_toDecoder
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g) (sel := sel) (by omega) hsize hreach
  exact ⟨_, _, evm_run rd with [
    jumpdest, push0, push0, push1 ⟨64⟩, dup4, dup6, sub, slt, iszero,
    push2 ⟨1967⟩, jumpiT (by rw [hslt]; decide) erc20_jd,
    jumpdest, push0, push2 ⟨1980⟩, dup6, dup3, dup7, add, push2 ⟨1874⟩,
    jump erc20_jd ]⟩

/-- The `to` address decode (success): one application of the shared `RD.erc20DecodeAddrOk`
    routine, replacing the former `dec1852`/`dec1835`/`dec1861`/`dec1980` chain. -/
theorem erc20TransferX_dec1980 {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonTo : (transferToWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD erc20Bytecode I g (initState σ σ₀ g A I) ⟨274⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD erc20Bytecode I g (initState σ σ₀ g A I) ⟨1980⟩
        [transferToWord I, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨4⟩, UInt256.ofNat I.calldata.size,
          ⟨295⟩, ⟨300⟩, sel]
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨k, C, rd⟩ := erc20TransferX_dec1874_to
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g) (sel := sel) hsz68 hsize hszhi hreach
  exact RD.erc20DecodeAddrOk rd hcanonTo (by jump_dest) (by evm_ov)

theorem erc20TransferX_dec1925_value {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonTo : (transferToWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD erc20Bytecode I g (initState σ σ₀ g A I) ⟨274⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD erc20Bytecode I g (initState σ σ₀ g A I) ⟨1925⟩
        [⟨4⟩ + ⟨32⟩, UInt256.ofNat I.calldata.size, ⟨1997⟩, ⟨32⟩, ⟨0⟩,
          transferToWord I, ⟨4⟩, UInt256.ofNat I.calldata.size, ⟨295⟩, ⟨300⟩, sel]
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨k, C, rd⟩ := erc20TransferX_dec1980
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g) (sel := sel)
    hsz68 hsize hszhi hcanonTo hreach
  exact ⟨_, _, evm_run rd with [
    jumpdest, swap3, pop, pop, push1 ⟨32⟩, push2 ⟨1997⟩, dup6, dup3, dup7,
    add, push2 ⟨1925⟩, jump erc20_jd ]⟩

theorem erc20TransferX_dec1903_value {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonTo : (transferToWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD erc20Bytecode I g (initState σ σ₀ g A I) ⟨274⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD erc20Bytecode I g (initState σ σ₀ g A I) ⟨1903⟩
        [transferValueWord I, ⟨1939⟩, transferValueWord I, ⟨4⟩ + ⟨32⟩,
          UInt256.ofNat I.calldata.size, ⟨1997⟩, ⟨32⟩, ⟨0⟩, transferToWord I,
          ⟨4⟩, UInt256.ofNat I.calldata.size, ⟨295⟩, ⟨300⟩, sel]
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨k, C, rd⟩ := erc20TransferX_dec1925_value
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g) (sel := sel)
    hsz68 hsize hszhi hcanonTo hreach
  exact ⟨_, _, evm_run rd with [
    jumpdest, push0, dup2, calldataload, swap1, pop, push2 ⟨1939⟩, dup2,
    push2 ⟨1903⟩, jump erc20_jd ]⟩

theorem erc20TransferX_decoded {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonTo : (transferToWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD erc20Bytecode I g (initState σ σ₀ g A I) ⟨274⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD erc20Bytecode I g (initState σ σ₀ g A I) ⟨1365⟩
        [transferValueWord I, transferToWord I, ⟨300⟩, sel]
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨k, C, rd1903⟩ := erc20TransferX_dec1903_value
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g) (sel := sel)
    hsz68 hsize hszhi hcanonTo hreach
  have rd1894 := evm_run rd1903 with [
    jumpdest, push2 ⟨1912⟩, dup2, push2 ⟨1894⟩, jump erc20_jd ]
  have rd1912 := rd1894.erc20Routine0766 erc20_jd (by evm_ov)
  have hclean : UInt256.eq (transferValueWord I) (transferValueWord I) = ⟨1⟩ :=
    uInt256_eq_self (transferValueWord I)
  have rd1939 := evm_run rd1912 with [
    jumpdest, dup2, eq, push2 ⟨1922⟩, jumpiT (by rw [hclean]; decide) erc20_jd,
    jumpdest, pop, jump erc20_jd ]
  exact ⟨_, _, evm_run rd1939 with [
    jumpdest, swap3, swap2, pop, pop, jump erc20_jd,
    jumpdest, swap2, pop, pop, swap3, pop, swap3, swap1, pop, jump erc20_jd,
    jumpdest, push2 ⟨1365⟩, jump erc20_jd ]⟩

/-- The transfer body computes `balanceOf[msg.sender]`, checks `value <= fromBalance`, and
    reaches the success branch with the scratch false return word still on the stack. -/
theorem erc20TransferX_afterRequire {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonTo : (transferToWord I).toNat < EVM.addressModulus)
    (henough : (transferValueWord I).toNat ≤
      (transferFromBalanceWord σ I).toNat)
    (hreach : ∃ k C, RD erc20Bytecode I g (initState σ σ₀ g A I) ⟨274⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD erc20Bytecode I g (initState σ σ₀ g A I) ⟨1493⟩
        [⟨0⟩, transferValueWord I, transferToWord I, ⟨300⟩, sel]
        (balanceOfHashMem (transferSenderWord I)) (UInt256.ofNat 3)
        ByteArray.empty σ k C := by
  obtain ⟨k, C, rd1365⟩ := erc20TransferX_decoded
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g) (sel := sel)
    hsz68 hsize hszhi hcanonTo hreach
  have hsenderCleanL : UInt256.land erc20AddrMask (transferSenderWord I) = transferSenderWord I :=
    solcAddrMask_clean_left (approveOwnerWord_canonical I)
  have hslot := transferSenderKeccakSlot I
  have rd1415₀ := evm_run rd1365 with [
    jumpdest, push0, dup2, push0, push0, caller, push20 erc20AddrMask, and,
    push20 erc20AddrMask, and ]
  have rd1415 := rd1415₀
  rw [hsenderCleanL, hsenderCleanL] at rd1415
  obtain ⟨_, _, rd1428⟩ := RD.erc20MappingHashSuffix rd1415 erc20_mapping_hash_wf
    (by rfl) (transferBalanceOwnerMem_writeSlot (transferSenderWord I)) hslot (by evm_ov)
  obtain ⟨k1, C1, rd1429₀⟩ := rd1428.sload (by decide) (by evm_ov)
  have rd1429 : RD erc20Bytecode I g (initState σ σ₀ g A I) ⟨1429⟩
      [transferFromBalanceWord σ I, transferValueWord I,
        ⟨0⟩, transferValueWord I, transferToWord I, ⟨300⟩, sel]
      (balanceOfHashMem (transferSenderWord I)) (UInt256.ofNat 3) ByteArray.empty σ
      k1 C1 := by
    exact rd1429₀
  have hlt : UInt256.lt (transferFromBalanceWord σ I)
      (transferValueWord I) = ⟨0⟩ := ult_zero henough
  exact ⟨_, _, evm_run rd1429 with [
    lt, iszero, push2 ⟨1493⟩, jumpiT (by rw [hlt]; decide) erc20_jd ]⟩

theorem erc20TransferX_insufficient {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonTo : (transferToWord I).toNat < EVM.addressModulus)
    (hlt : (transferFromBalanceWord σ I).toNat <
      (transferValueWord I).toNat)
    (hreach : ∃ k C, RD erc20Bytecode I g (initState σ σ₀ g A I) ⟨274⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev erc20Bytecode g (initState σ σ₀ g A I) := by
  obtain ⟨k, C, rd1365⟩ := erc20TransferX_decoded
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g) (sel := sel)
    hsz68 hsize hszhi hcanonTo hreach
  have hsenderCleanL : UInt256.land erc20AddrMask (transferSenderWord I) = transferSenderWord I :=
    solcAddrMask_clean_left (approveOwnerWord_canonical I)
  have hslot := transferSenderKeccakSlot I
  have rd1415₀ := evm_run rd1365 with [
    jumpdest, push0, dup2, push0, push0, caller, push20 erc20AddrMask, and,
    push20 erc20AddrMask, and ]
  have rd1415 := rd1415₀
  rw [hsenderCleanL, hsenderCleanL] at rd1415
  obtain ⟨_, _, rd1428⟩ := RD.erc20MappingHashSuffix rd1415 erc20_mapping_hash_wf
    (by rfl) (transferBalanceOwnerMem_writeSlot (transferSenderWord I)) hslot (by evm_ov)
  obtain ⟨k1, C1, rd1429₀⟩ := rd1428.sload (by decide) (by evm_ov)
  have rd1429 : RD erc20Bytecode I g (initState σ σ₀ g A I) ⟨1429⟩
      [transferFromBalanceWord σ I, transferValueWord I,
        ⟨0⟩, transferValueWord I, transferToWord I, ⟨300⟩, sel]
      (balanceOfHashMem (transferSenderWord I)) (UInt256.ofNat 3) ByteArray.empty σ
      k1 C1 := by
    exact rd1429₀
  have hltw : UInt256.lt (transferFromBalanceWord σ I)
      (transferValueWord I) = ⟨1⟩ := ult_one hlt
  have rd1430₀ := evm_run rd1429 with [ lt ]
  have rd1430 := rd1430₀
  rw [hltw] at rd1430
  have rd1431₀ := evm_run rd1430 with [ iszero ]
  have rd1431 := rd1431₀
  rw [show UInt256.isZero (⟨1⟩ : UInt256) = ⟨0⟩ from by decide] at rd1431
  have rd1435 := evm_run rd1431 with [
    push2 ⟨1493⟩, jumpiNT (by decide) ]
  have rd1438 := evm_run rd1435 with [
    push1 ⟨64⟩,
    raw mload 0 ⟨128⟩ (UInt256.ofNat 3) (by decide)
      mem_cost
      (balanceOfHashMem_mload64 (transferSenderWord I))
      (by decide) (by evm_ov) ]
  have rd1471 := rd1438.pushConst transferErrorSelector (width := 32) (op := .PUSH32)
    (by decide) (by decide) (by evm_ov)
  have rd1473 := evm_run rd1471 with [
    dup2,
    raw mstore 6 (transferInsufficientSelectorMem (transferSenderWord I)) (UInt256.ofNat 5)
      (by decide) mem_cost
      (by rfl) (by decide) (by evm_ov) ]
  have rd2477 := evm_run rd1473 with [
    push1 ⟨4⟩, add, push2 ⟨1484⟩, swap1, push2 ⟨2477⟩, jump erc20_jd ]
  have rd2492 := evm_run rd2477 with [
    jumpdest, push0, push1 ⟨32⟩, dup3, add, swap1, pop, dup2, dup2, sub,
    push0, dup4, add,
    raw mstore 3 (transferInsufficientOffsetMem (transferSenderWord I)) (UInt256.ofNat 6)
      (by decide) mem_cost
      (by rfl) (by decide) (by evm_ov) ]
  have rd2443 := evm_run rd2492 with [
    push2 ⟨2500⟩, dup2, push2 ⟨2443⟩, jump erc20_jd ]
  have rd2283 := evm_run rd2443 with [
    jumpdest, push0, push2 ⟨2455⟩, push1 ⟨27⟩, dup4, push2 ⟨2283⟩,
    jump erc20_jd ]
  have rd2455 := evm_run rd2283 with [
    jumpdest, push0, dup3, dup3,
    raw mstore 3 (transferInsufficientLengthMem (transferSenderWord I)) (UInt256.ofNat 7)
      (by decide) mem_cost
      (by rfl) (by decide) (by evm_ov),
    push1 ⟨32⟩, dup3, add, swap1, pop, swap3, swap2, pop, pop,
    jump erc20_jd ]
  have rd2403 := evm_run rd2455 with [
    jumpdest, swap2, pop, push2 ⟨2466⟩, dup3, push2 ⟨2403⟩, jump erc20_jd ]
  have rd2404 := evm_run rd2403 with [ jumpdest ]
  have rd2437 := rd2404.pushConst transferInsufficientBalanceWord
    (width := 32) (op := .PUSH32) (by decide) (by decide) (by evm_ov)
  have rd2466 := evm_run rd2437 with [
    push0, dup3, add,
    raw mstore 3 (transferInsufficientStringMem (transferSenderWord I)) (UInt256.ofNat 8)
      (by decide) mem_cost
      (by rfl) (by decide) (by evm_ov),
    pop, jump erc20_jd ]
  have rd2500 := evm_run rd2466 with [
    jumpdest, push1 ⟨32⟩, dup3, add, swap1, pop, swap2, swap1, pop,
    jump erc20_jd ]
  have rd1484 := evm_run rd2500 with [
    jumpdest, swap1, pop, swap2, swap1, pop, jump erc20_jd ]
  have rd1492 := evm_run rd1484 with [
    jumpdest, push1 ⟨64⟩,
    raw mload 0 ⟨128⟩ (UInt256.ofNat 8) (by decide)
      mem_cost
      (transferInsufficientStringMem_mload64 (transferSenderWord I))
      (by decide) (by evm_ov),
    dup1, swap2, sub, swap1 ]
  exact rd1492.rev 0 (by decide) mem_cost (by evm_ov)

theorem erc20RoutineCheckedSub {g : Sat256} {s0 : State} {ee : ExecutionEnv} {k C : ℕ}
    {a b ret : UInt256} {R : List UInt256} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {acc : AccountMap}
    (h : RD erc20Bytecode ee g s0 ⟨2552⟩ (a :: b :: ret :: R) mem aw rdata acc k C)
    (hle : b.toNat ≤ a.toNat)
    (hret : (D_J erc20Bytecode 0).contains ret = true) (hov : R.length + 9 ≤ 1024) :
    ∃ k' C', RD erc20Bytecode ee g s0 ret (UInt256.sub a b :: R) mem aw rdata acc k' C' := by
  have rd2562₀ := evm_run h with [
    jumpdest, push0, push2 ⟨2562⟩, dup3, push2 ⟨1894⟩, jump erc20_jd ]
  have rd2562 := rd2562₀.erc20Routine0766 erc20_jd (by evm_ov)
  have rd2573₀ := evm_run rd2562 with [
    jumpdest, swap2, pop, push2 ⟨2573⟩, dup4, push2 ⟨1894⟩, jump erc20_jd ]
  have rd2573 := rd2573₀.erc20Routine0766 erc20_jd (by evm_ov)
  have hsubNat : (UInt256.sub a b).toNat = a.toNat - b.toNat := usub_toNat hle
  have hgt : UInt256.gt (UInt256.sub a b) a = ⟨0⟩ :=
    Reasoning.Theory.ugt_zero (by rw [hsubNat]; omega)
  have rd2583 := evm_run rd2573 with [
    jumpdest, swap3, pop, dup3, dup3, sub, swap1, pop, dup2, dup2 ]
  have rd2584₀ := evm_run rd2583 with [ gt ]
  have rd2584 := rd2584₀
  rw [hgt] at rd2584
  have rd2585₀ := evm_run rd2584 with [ iszero ]
  have rd2585 := rd2585₀
  rw [show UInt256.isZero (⟨0⟩ : UInt256) = ⟨1⟩ from by decide] at rd2585
  have rd2597 := evm_run rd2585 with [
    push2 ⟨2597⟩, jumpiT one_ne_zero_uint erc20_jd ]
  exact ⟨_, _, evm_run rd2597 with [
    jumpdest, swap3, swap2, pop, pop, jump hret ]⟩

theorem erc20RoutineCheckedSub_underflow {g : Sat256} {s0 : State} {ee : ExecutionEnv} {k C : ℕ}
    {a b ret : UInt256} {R : List UInt256} {mem : ByteArray}
    {rdata : ByteArray} {acc : AccountMap}
    (h : RD erc20Bytecode ee g s0 ⟨2552⟩ (a :: b :: ret :: R) mem (UInt256.ofNat 3)
      rdata acc k C)
    (hlt : a.toNat < b.toNat) (hov : R.length + 9 ≤ 1024) :
    RDrev erc20Bytecode g s0 := by
  have rd2562₀ := evm_run h with [
    jumpdest, push0, push2 ⟨2562⟩, dup3, push2 ⟨1894⟩, jump erc20_jd ]
  have rd2562 := rd2562₀.erc20Routine0766 erc20_jd (by evm_ov)
  have rd2573₀ := evm_run rd2562 with [
    jumpdest, swap2, pop, push2 ⟨2573⟩, dup4, push2 ⟨1894⟩, jump erc20_jd ]
  have rd2573 := rd2573₀.erc20Routine0766 erc20_jd (by evm_ov)
  have hsubNat : (UInt256.sub a b).toNat = UInt256.size + a.toNat - b.toNat :=
    usub_toNat_underflow hlt
  have hgt : UInt256.gt (UInt256.sub a b) a = ⟨1⟩ := by
    show UInt256.fromBool (decide (UInt256.sub a b > a)) = ⟨1⟩
    rw [decide_eq_true]
    · rfl
    · show (UInt256.sub a b).toNat > a.toNat
      rw [hsubNat]
      have hb : b.toNat < UInt256.size := b.val.isLt
      omega
  have rd2583 := evm_run rd2573 with [
    jumpdest, swap3, pop, dup3, dup3, sub, swap1, pop, dup2, dup2 ]
  have rd2584₀ := evm_run rd2583 with [ gt ]
  have rd2584 := rd2584₀
  rw [hgt] at rd2584
  have rd2585₀ := evm_run rd2584 with [ iszero ]
  have rd2585 := rd2585₀
  rw [show UInt256.isZero (⟨1⟩ : UInt256) = ⟨0⟩ from by decide] at rd2585
  have rd2589 := evm_run rd2585 with [
    push2 ⟨2597⟩, jumpiNT (by decide) ]
  have rd2507 := evm_run rd2589 with [
    push2 ⟨2596⟩, push2 ⟨2507⟩, jump erc20_jd ]
  exact rd2507.erc20PanicOverflowRevert (by evm_ov)

theorem erc20RoutineCheckedAdd {g : Sat256} {s0 : State} {ee : ExecutionEnv} {k C : ℕ}
    {a b ret : UInt256} {R : List UInt256} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {acc : AccountMap}
    (h : RD erc20Bytecode ee g s0 ⟨2603⟩ (a :: b :: ret :: R) mem aw rdata acc k C)
    (hfit : a.toNat + b.toNat < UInt256.size)
    (hret : (D_J erc20Bytecode 0).contains ret = true) (hov : R.length + 9 ≤ 1024) :
    ∃ k' C', RD erc20Bytecode ee g s0 ret ((a + b) :: R) mem aw rdata acc k' C' := by
  have rd2613₀ := evm_run h with [
    jumpdest, push0, push2 ⟨2613⟩, dup3, push2 ⟨1894⟩, jump erc20_jd ]
  have rd2613 := rd2613₀.erc20Routine0766 erc20_jd (by evm_ov)
  have rd2624₀ := evm_run rd2613 with [
    jumpdest, swap2, pop, push2 ⟨2624⟩, dup4, push2 ⟨1894⟩, jump erc20_jd ]
  have rd2624 := rd2624₀.erc20Routine0766 erc20_jd (by evm_ov)
  have haddNat : (a + b).toNat = a.toNat + b.toNat := by
    rw [uadd_toNat, Nat.mod_eq_of_lt hfit]
  have hgt : UInt256.gt a (a + b) = ⟨0⟩ :=
    Reasoning.Theory.ugt_zero (by rw [haddNat]; omega)
  have rd2634 := evm_run rd2624 with [
    jumpdest, swap3, pop, dup3, dup3, add, swap1, pop, dup1, dup3 ]
  have rd2635₀ := evm_run rd2634 with [ gt ]
  have rd2635 := rd2635₀
  rw [hgt] at rd2635
  have rd2636₀ := evm_run rd2635 with [ iszero ]
  have rd2636 := rd2636₀
  rw [show UInt256.isZero (⟨0⟩ : UInt256) = ⟨1⟩ from by decide] at rd2636
  have rd2648 := evm_run rd2636 with [
    push2 ⟨2648⟩, jumpiT one_ne_zero_uint erc20_jd ]
  exact ⟨_, _, evm_run rd2648 with [
    jumpdest, swap3, swap2, pop, pop, jump hret ]⟩

theorem erc20RoutineCheckedAdd_overflow {g : Sat256} {s0 : State} {ee : ExecutionEnv} {k C : ℕ}
    {a b ret : UInt256} {R : List UInt256} {mem : ByteArray}
    {rdata : ByteArray} {acc : AccountMap}
    (h : RD erc20Bytecode ee g s0 ⟨2603⟩ (a :: b :: ret :: R) mem (UInt256.ofNat 3)
      rdata acc k C)
    (hover : UInt256.size ≤ a.toNat + b.toNat) (hov : R.length + 9 ≤ 1024) :
    RDrev erc20Bytecode g s0 := by
  have rd2613₀ := evm_run h with [
    jumpdest, push0, push2 ⟨2613⟩, dup3, push2 ⟨1894⟩, jump erc20_jd ]
  have rd2613 := rd2613₀.erc20Routine0766 erc20_jd (by evm_ov)
  have rd2624₀ := evm_run rd2613 with [
    jumpdest, swap2, pop, push2 ⟨2624⟩, dup4, push2 ⟨1894⟩, jump erc20_jd ]
  have rd2624 := rd2624₀.erc20Routine0766 erc20_jd (by evm_ov)
  have hsum_lt2 : a.toNat + b.toNat < 2 * UInt256.size := by
    have ha : a.toNat < UInt256.size := a.val.isLt
    have hb : b.toNat < UInt256.size := b.val.isLt
    omega
  have hmod : (a.toNat + b.toNat) % UInt256.size =
      a.toNat + b.toNat - UInt256.size := by
    rw [Nat.mod_eq_sub_mod hover]
    rw [Nat.mod_eq_of_lt (by omega)]
  have haddNat : (a + b).toNat = a.toNat + b.toNat - UInt256.size := by
    rw [uadd_toNat, hmod]
  have hgt : UInt256.gt a (a + b) = ⟨1⟩ := by
    show UInt256.fromBool (decide (a > a + b)) = ⟨1⟩
    rw [decide_eq_true]
    · rfl
    · show a.toNat > (a + b).toNat
      rw [haddNat]
      have hb : b.toNat < UInt256.size := b.val.isLt
      omega
  have rd2634 := evm_run rd2624 with [
    jumpdest, swap3, pop, dup3, dup3, add, swap1, pop, dup1, dup3 ]
  have rd2635₀ := evm_run rd2634 with [ gt ]
  have rd2635 := rd2635₀
  rw [hgt] at rd2635
  have rd2636₀ := evm_run rd2635 with [ iszero ]
  have rd2636 := rd2636₀
  rw [show UInt256.isZero (⟨1⟩ : UInt256) = ⟨0⟩ from by decide] at rd2636
  have rd2640 := evm_run rd2636 with [
    push2 ⟨2648⟩, jumpiNT (by decide) ]
  have rd2507 := evm_run rd2640 with [
    push2 ⟨2647⟩, push2 ⟨2507⟩, jump erc20_jd ]
  exact rd2507.erc20PanicOverflowRevert (by evm_ov)

/-- Up to and through the sender-debit `SSTORE` (the path's first forbidden opcode): with write
    permission the store happens; in static mode the run halts there. -/
theorem erc20TransferX_afterDebit {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hcanonTo : (transferToWord I).toNat < EVM.addressModulus)
    (henough : (transferValueWord I).toNat ≤
      (transferFromBalanceWord σ I).toNat)
    (hreach : ∃ k C, RD erc20Bytecode I g (initState σ σ₀ g A I) ⟨274⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    (I.perm = true ∧ ∃ k C, RD erc20Bytecode I g (initState σ σ₀ g A I) ⟨1576⟩
        [⟨0⟩, transferValueWord I, transferToWord I, ⟨300⟩, sel]
        (balanceOfHashMem (transferSenderWord I)) (UInt256.ofNat 3)
        ByteArray.empty
        (sstoreAccountMap I.codeOwner σ (transferSenderSlotI I)
          (transferDebitWord σ I)) k C)
    ∨ (I.perm = false ∧ RDstatic erc20Bytecode g (initState σ σ₀ g A I)) := by
  obtain ⟨k, C, rd1493⟩ := erc20TransferX_afterRequire
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g) (sel := sel)
    hsz68 hsize hszhi hcanonTo henough hreach
  have hsenderCleanL : UInt256.land erc20AddrMask (transferSenderWord I) = transferSenderWord I :=
    solcAddrMask_clean_left (approveOwnerWord_canonical I)
  have hslot := transferSenderKeccakSlot I
  have rd1517₀ := evm_run rd1493 with [
    jumpdest, dup2, push0, push0, caller, push20 erc20AddrMask, and,
    push20 erc20AddrMask, and ]
  have rd1517 := rd1517₀
  rw [hsenderCleanL, hsenderCleanL] at rd1517
  obtain ⟨_, _, rd1530₀⟩ := RD.erc20MappingHashSuffix rd1517 erc20_mapping_hash_wf
    (balanceOfHashMem_writeOwner_self (transferSenderWord I))
    (balanceOfHashMem_writeSlot_self (transferSenderWord I)) hslot (by evm_ov)
  have rd1530 := evm_run rd1530₀ with [ push0, dup3, dup3 ]
  obtain ⟨k1, C1, rd1559₀⟩ := rd1530.sload (by decide) (by evm_ov)
  have rd1559 : RD erc20Bytecode I g (initState σ σ₀ g A I) ⟨1559⟩
      [transferFromBalanceWord σ I, transferValueWord I,
        ⟨0⟩, transferSenderSlotI I, transferValueWord I, ⟨0⟩, transferValueWord I,
        transferToWord I, ⟨300⟩, sel]
      (balanceOfHashMem (transferSenderWord I)) (UInt256.ofNat 3) ByteArray.empty σ
      k1 C1 := by
    exact rd1559₀
  have rd2552 := evm_run rd1559 with [
    push2 ⟨1568⟩, swap2, swap1, push2 ⟨2552⟩, jump erc20_jd ]
  obtain ⟨k2, C2, rd1568₀⟩ := erc20RoutineCheckedSub rd2552 henough erc20_jd
    (by simp only [List.length_cons, List.length_nil]; omega)
  have hdebit :
      UInt256.sub (transferFromBalanceWord σ I)
          (transferValueWord I) =
        transferDebitWord σ I := by
    apply u256_inj
    rw [usub_toNat henough]
    unfold transferDebitWord
    rw [ulit_toNat' _ (lt_of_le_of_lt
      (Nat.sub_le (transferFromBalanceWord σ I).toNat
        (transferValueWord I).toNat)
      (transferFromBalanceWord σ I).val.isLt)]
  have rd1568 := rd1568₀
  rw [hdebit] at rd1568
  have rd1575 := evm_run rd1568 with [
    jumpdest, swap3, pop, pop, dup2, swap1 ]
  by_cases hp : I.perm = true
  · obtain ⟨k3, C3, rd1575s⟩ := rd1575.sstore hp (by decide) (by evm_ov)
    exact Or.inl ⟨hp, _, _, evm_run rd1575s with [ pop ]⟩
  · have hpf : I.perm = false := by simpa using hp
    exact Or.inr ⟨hpf, rd1575.sstoreStatic hpf (by decide) (by evm_ov)⟩

theorem erc20TransferX_afterCredit {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hperm : I.perm = true)
    (hcanonTo : (transferToWord I).toNat < EVM.addressModulus)
    (henough : (transferValueWord I).toNat ≤
      (transferFromBalanceWord σ I).toNat)
    (hfit : transferNewToNat σ I < UInt256.size)
    (hreach : ∃ k C, RD erc20Bytecode I g (initState σ σ₀ g A I) ⟨274⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD erc20Bytecode I g (initState σ σ₀ g A I) ⟨1658⟩
        [⟨0⟩, transferValueWord I, transferToWord I, ⟨300⟩, sel]
        (balanceOfHashMem (transferToWord I)) (UInt256.ofNat 3)
        ByteArray.empty
        (sstoreAccountMap I.codeOwner
          (sstoreAccountMap I.codeOwner σ (transferSenderSlotI I)
            (transferDebitWord σ I))
          (transferToSlot I) (transferNewToWord σ I)) k C := by
  obtain ⟨k, C, rd1576⟩ := permSplit_true hperm (erc20TransferX_afterDebit
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g) (sel := sel)
    hsz68 hsize hszhi hcanonTo henough hreach)
  have htoCleanL : UInt256.land erc20AddrMask (transferToWord I) = transferToWord I :=
    solcAddrMask_clean_left hcanonTo
  have hslot := transferToKeccakSlot I hcanonTo
  have rd1624₀ := evm_run rd1576 with [
    dup2, push0, push0, dup6, push20 erc20AddrMask, and,
    push20 erc20AddrMask, and ]
  have rd1624 := rd1624₀
  rw [htoCleanL, htoCleanL] at rd1624
  obtain ⟨_, _, rd1640₀⟩ := RD.erc20MappingHashSuffix rd1624 erc20_mapping_hash_wf
    (balanceOfHashMem_writeOwner (transferSenderWord I) (transferToWord I))
    (balanceOfHashMem_writeSlot_self (transferToWord I)) hslot (by evm_ov)
  have rd1640 := evm_run rd1640₀ with [ push0, dup3, dup3 ]
  obtain ⟨k1, C1, rd1641₀⟩ := rd1640.sload (by decide) (by evm_ov)
  have rd1641 : RD erc20Bytecode I g (initState σ σ₀ g A I) ⟨1641⟩
      [transferToBalanceWord σ I, transferValueWord I,
        ⟨0⟩, transferToSlot I, transferValueWord I, ⟨0⟩, transferValueWord I,
        transferToWord I, ⟨300⟩, sel]
      (balanceOfHashMem (transferToWord I)) (UInt256.ofNat 3) ByteArray.empty
      (sstoreAccountMap I.codeOwner σ (transferSenderSlotI I)
        (transferDebitWord σ I)) k1 C1 := by
    exact rd1641₀
  have rd2603 := evm_run rd1641 with [
    push2 ⟨1650⟩, swap2, swap1, push2 ⟨2603⟩, jump erc20_jd ]
  obtain ⟨k2, C2, rd1650₀⟩ := erc20RoutineCheckedAdd rd2603
    (by simpa [transferNewToNat] using hfit)
    erc20_jd (by simp only [List.length_cons, List.length_nil]; omega)
  have hnew :
      transferToBalanceWord σ I + transferValueWord I =
        transferNewToWord σ I := by
    apply u256_inj
    rw [uadd_toNat, Nat.mod_eq_of_lt (by simpa [transferNewToNat] using hfit)]
    unfold transferNewToWord
    rw [ulit_toNat' _ hfit]
    rfl
  have rd1650 := rd1650₀
  rw [hnew] at rd1650
  have rd1656 := evm_run rd1650 with [
    jumpdest, swap3, pop, pop, dup2, swap1 ]
  obtain ⟨k3, C3, rd1656s⟩ := rd1656.sstore hperm (by decide) (by evm_ov)
  exact ⟨_, _, evm_run rd1656s with [ pop ]⟩

theorem erc20TransferX_overflow {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hperm : I.perm = true)
    (hcanonTo : (transferToWord I).toNat < EVM.addressModulus)
    (henough : (transferValueWord I).toNat ≤
      (transferFromBalanceWord σ I).toNat)
    (hover : UInt256.size ≤ transferNewToNat σ I)
    (hreach : ∃ k C, RD erc20Bytecode I g (initState σ σ₀ g A I) ⟨274⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev erc20Bytecode g (initState σ σ₀ g A I) := by
  obtain ⟨k, C, rd1576⟩ := permSplit_true hperm (erc20TransferX_afterDebit
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g) (sel := sel)
    hsz68 hsize hszhi hcanonTo henough hreach)
  have htoCleanL : UInt256.land erc20AddrMask (transferToWord I) = transferToWord I :=
    solcAddrMask_clean_left hcanonTo
  have hslot := transferToKeccakSlot I hcanonTo
  have rd1624₀ := evm_run rd1576 with [
    dup2, push0, push0, dup6, push20 erc20AddrMask, and,
    push20 erc20AddrMask, and ]
  have rd1624 := rd1624₀
  rw [htoCleanL, htoCleanL] at rd1624
  obtain ⟨_, _, rd1640₀⟩ := RD.erc20MappingHashSuffix rd1624 erc20_mapping_hash_wf
    (balanceOfHashMem_writeOwner (transferSenderWord I) (transferToWord I))
    (balanceOfHashMem_writeSlot_self (transferToWord I)) hslot (by evm_ov)
  have rd1640 := evm_run rd1640₀ with [ push0, dup3, dup3 ]
  obtain ⟨k1, C1, rd1641₀⟩ := rd1640.sload (by decide) (by evm_ov)
  have rd1641 : RD erc20Bytecode I g (initState σ σ₀ g A I) ⟨1641⟩
      [transferToBalanceWord σ I, transferValueWord I,
        ⟨0⟩, transferToSlot I, transferValueWord I, ⟨0⟩, transferValueWord I,
        transferToWord I, ⟨300⟩, sel]
      (balanceOfHashMem (transferToWord I)) (UInt256.ofNat 3) ByteArray.empty
      (sstoreAccountMap I.codeOwner σ (transferSenderSlotI I)
        (transferDebitWord σ I)) k1 C1 := by
    exact rd1641₀
  have rd2603 := evm_run rd1641 with [
    push2 ⟨1650⟩, swap2, swap1, push2 ⟨2603⟩, jump erc20_jd ]
  exact erc20RoutineCheckedAdd_overflow rd2603
    (by simpa [transferNewToNat] using hover)
    (by simp only [List.length_cons, List.length_nil]; omega)

theorem erc20X_transfer {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hperm : I.perm = true)
    (hcanonTo : (transferToWord I).toNat < EVM.addressModulus)
    (henough : (transferValueWord I).toNat ≤
      (transferFromBalanceWord σ I).toNat)
    (hfit : transferNewToNat σ I < UInt256.size)
    (hreach : ∃ k C, RD erc20Bytecode I g (initState σ σ₀ g A I) ⟨274⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDret erc20Bytecode g (initState σ σ₀ g A I)
      (sstoreAccountMap I.codeOwner
        (sstoreAccountMap I.codeOwner σ (transferSenderSlotI I)
          (transferDebitWord σ I))
        (transferToSlot I) (transferNewToWord σ I))
      (UInt256.toByteArray (⟨1⟩ : UInt256)) := by
  obtain ⟨k, C, rd1658⟩ := erc20TransferX_afterCredit
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g) (sel := sel)
    hsz68 hsize hszhi hperm hcanonTo henough hfit hreach
  have hsenderCleanL : UInt256.land erc20AddrMask (transferSenderWord I) = transferSenderWord I :=
    solcAddrMask_clean_left (approveOwnerWord_canonical I)
  have htoCleanL : UInt256.land erc20AddrMask (transferToWord I) = transferToWord I :=
    solcAddrMask_clean_left hcanonTo
  have rd1704₀ := evm_run rd1658 with [
    dup3, push20 erc20AddrMask, and, caller, push20 erc20AddrMask, and ]
  have rd1704 := rd1704₀
  rw [htoCleanL, hsenderCleanL] at rd1704
  have rd1737₀ := rd1704.pushConst transferTransferTopic (width := 32) (op := .PUSH32)
    (by decide) (by decide) (by evm_ov)
  have rd2073 := evm_run rd1737₀ with [
    dup5, push1 ⟨64⟩,
    raw mload 0 ⟨128⟩ (UInt256.ofNat 3) (by decide)
      mem_cost
      (balanceOfHashMem_mload64 (transferToWord I))
      (by decide) (by evm_ov),
    push2 ⟨1750⟩, swap2, swap1, push2 ⟨2073⟩, jump erc20_jd ]
  obtain ⟨k1, C1, rd1750⟩ := erc20RoutineEncodeUint256FromMem
    (val := transferValueWord I) (ret := ⟨1750⟩)
    (R := [transferTransferTopic, transferSenderWord I, transferToWord I, ⟨0⟩,
      transferValueWord I, transferToWord I, ⟨300⟩, sel])
    rd2073 (by rfl) erc20_jd (by simp only [List.length_cons, List.length_nil]; omega)
  have rd1758 := evm_run rd1750 with [
    jumpdest, push1 ⟨64⟩,
    raw mload 0 ⟨128⟩ (UInt256.ofNat 5) (by decide)
      mem_cost
      (balanceOfReturnMem_mload64 (transferToWord I) (transferValueWord I))
      (by decide) (by evm_ov),
    dup1, swap2, sub, swap1 ]
  have rd1759 := rd1758.log3 0 (UInt256.ofNat 5) (by decide) hperm mem_cost
    (by decide) (by evm_ov)
  have rd300 := evm_run rd1759 with [
    push1 ⟨1⟩, swap1, pop, swap3, swap2, pop, pop, jump erc20_jd ]
  have rd2033 := evm_run rd300 with [
    jumpdest, push1 ⟨64⟩,
    raw mload 0 ⟨128⟩ (UInt256.ofNat 5) (by decide)
      mem_cost
      (balanceOfReturnMem_mload64 (transferToWord I) (transferValueWord I))
      (by decide) (by evm_ov),
    push2 ⟨313⟩, swap2, swap1, push2 ⟨2033⟩, jump erc20_jd ]
  obtain ⟨k2, C2, rd313⟩ := erc20RoutineEncodeBoolFromMem
    (val := (⟨1⟩ : UInt256)) (ret := ⟨313⟩) (R := [sel])
    rd2033
    (by
      rw [show UInt256.isZero (UInt256.isZero (⟨1⟩ : UInt256)) = ⟨1⟩ from by decide])
    erc20_jd (by simp only [List.length_cons, List.length_nil]; omega)
  exact evm_run rd313 with [
    jumpdest, push1 ⟨64⟩,
    raw mload 0 ⟨128⟩ (UInt256.ofNat 5) (by decide)
      mem_cost
      (transferReturnMem_mload64 (transferToWord I) (transferValueWord I))
      (by decide) (by evm_ov),
    dup1, swap2, sub, swap1,
    raw ret 0 (UInt256.toByteArray (⟨1⟩ : UInt256)) (by decide)
      mem_cost
      (by
        rw [show (⟨128⟩ : UInt256).toNat = 128 from by decide, erc20SubRet32_toNat]
        exact transferReturnMem_read128 (transferToWord I) (transferValueWord I))
      (by evm_ov) ]

theorem erc20TransferX_shortarg {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hshort : I.calldata.size < 68)
    (hreach : ∃ k C, RD erc20Bytecode I g (initState σ σ₀ g A I) ⟨274⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev erc20Bytecode g (initState σ σ₀ g A I) := by
  have hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨64⟩ = ⟨1⟩ :=
    solcDecodeLenCheckShort_4_64 hsz4 hshort hsize
  obtain ⟨k, C, rd⟩ := erc20TransferX_toDecoder
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g) (sel := sel) hsz4 hsize hreach
  exact evm_run rd with [
    jumpdest, push0, push0, push1 ⟨64⟩, dup4, dup6, sub, slt, iszero,
    push2 ⟨1967⟩, jumpiNT (by rw [hslt]; decide),
    push2 ⟨1966⟩, push2 ⟨1800⟩, jump erc20_jd,
    jumpdest, raw revertStub (by decide) (by decide) (by decide) (by evm_ov) ]

theorem erc20TransferX_hugearg {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size)
    (hreach : ∃ k C, RD erc20Bytecode I g (initState σ σ₀ g A I) ⟨274⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev erc20Bytecode g (initState σ σ₀ g A I) := by
  have hslt : UInt256.slt (UInt256.sub (UInt256.ofNat I.calldata.size) ⟨4⟩) ⟨64⟩ = ⟨1⟩ :=
    solcDecodeLenCheckHuge_4_64 hbig hsize
  obtain ⟨k, C, rd⟩ := erc20TransferX_toDecoder
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g) (sel := sel) hsz4 hsize hreach
  exact evm_run rd with [
    jumpdest, push0, push0, push1 ⟨64⟩, dup4, dup6, sub, slt, iszero,
    push2 ⟨1967⟩, jumpiNT (by rw [hslt]; decide),
    push2 ⟨1966⟩, push2 ⟨1800⟩, jump erc20_jd,
    jumpdest, raw revertStub (by decide) (by decide) (by decide) (by evm_ov) ]

theorem erc20TransferX_noncanon_to {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hszhi : I.calldata.size < 2 ^ 255 + 4)
    (hnc : UInt256.eq (transferToWord I)
      (UInt256.land (transferToWord I) erc20AddrMask) = ⟨0⟩)
    (hreach : ∃ k C, RD erc20Bytecode I g (initState σ σ₀ g A I) ⟨274⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev erc20Bytecode g (initState σ σ₀ g A I) := by
  obtain ⟨k, C, rd⟩ := erc20TransferX_dec1874_to
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g) (sel := sel) hsz68 hsize hszhi hreach
  exact RD.erc20DecodeAddrRevert rd hnc (by evm_ov)

theorem erc20TransferSelector_size {I : ExecutionEnv}
    (hsel : ((⟨#[0xa9, 0x05, 0x9c, 0xbb]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (⟨#[0xa9, 0x05, 0x9c, 0xbb]⟩ : ByteArray).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem erc20Dispatch_transfer {cd : ByteArray}
    (hsel : ((⟨#[0xa9, 0x05, 0x9c, 0xbb]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg erc20Contract cd = some transferTransition := by
  refine dispatchMsg_eq_some_of_split
    (pre := [])
    (post := [approveTransition, transferFromTransition, balanceOfTransition,
      allowanceTransition, totalSupplyTransition])
    rfl rfl ?_ (by rw [selectorOf, erc20TransferSelectorBytes]; exact hsel)
  intro t ht
  simp at ht

section Boundary

variable {σ : AccountMap} {I : ExecutionEnv} {acc : Account}

theorem transferFromBalanceWord_of_get? (hacc : σ.get? I.codeOwner = some acc) :
    transferFromBalanceWord σ I = transferFromBalanceOf acc.storage I :=
  solcSlotWord_of_get? hacc _

theorem transferDebitWord_of_get? (hacc : σ.get? I.codeOwner = some acc) :
    transferDebitWord σ I = transferDebitOf acc.storage I I := by
  unfold transferDebitWord transferDebitOf
  rw [transferFromBalanceWord_of_get? hacc]

theorem transferToBalanceWord_of_get? (hacc : σ.get? I.codeOwner = some acc) :
    transferToBalanceWord σ I = transferToBalanceOf acc.storage I I := by
  unfold transferToBalanceWord transferToBalanceOf transferDebitSlots
  rw [transferDebitWord_of_get? hacc, sstoreAccountMap_of_get? hacc, solcSlotWord_insert_storage]

theorem transferNewToNat_of_get? (hacc : σ.get? I.codeOwner = some acc) :
    transferNewToNat σ I = transferNewToNatOf acc.storage I I := by
  unfold transferNewToNat transferNewToNatOf
  rw [transferToBalanceWord_of_get? hacc]

theorem transferNewToWord_of_get? (hacc : σ.get? I.codeOwner = some acc) :
    transferNewToWord σ I = transferNewToWordOf acc.storage I I := by
  unfold transferNewToWord transferNewToWordOf
  rw [transferNewToNat_of_get? hacc]

theorem transferFinalMap_eq (hacc : σ.get? I.codeOwner = some acc) :
    sstoreAccountMap I.codeOwner
        (sstoreAccountMap I.codeOwner σ (transferSenderSlotI I) (transferDebitWord σ I))
        (transferToSlot I) (transferNewToWord σ I) =
      σ.insert I.codeOwner { acc with storage := transferPostSlots acc.storage I I } := by
  rw [transferDebitWord_of_get? hacc, transferNewToWord_of_get? hacc,
    sstoreAccountMap_of_get? hacc, sstoreAccountMap_insert_storage]
  rfl

end Boundary

theorem erc20TransferBodyCore
    {σ σ₀ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = erc20Bytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : ((⟨#[0xa9, 0x05, 0x9c, 0xbb]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hreach : ∃ k C, RD erc20Bytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨274⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor erc20Config erc20Contract
      σ σ₀ g A I := by
  obtain ⟨acc, hacc⟩ := Option.ne_none_iff_exists'.1 hexists
  have hex := codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hself := setStorage_initState_self (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hsz4 := erc20TransferSelector_size hsel
  have hd := erc20Dispatch_transfer (cd := I.calldata) hsel
  by_cases hsz68 : 68 ≤ I.calldata.size
  · by_cases hbig : I.calldata.size < 2 ^ 255 + 4
    · by_cases hcanonTo : (transferToWord I).toNat < EVM.addressModulus
      · have hdec := erc20Decode_transfer_ok (I := I) hsz68 hbig hcanonTo
        by_cases henough : (transferValueWord I).toNat ≤ (transferFromBalanceWord σ I).toNat
        · have henoughS : (transferValueWord I).toNat ≤
              (transferFromBalanceOf acc.storage I).toNat := by
            rwa [transferFromBalanceWord_of_get? hacc] at henough
          by_cases hperm : I.perm = true
          swap
          · -- static mode: both sides halt at the sender debit
            have hpf : I.perm = false := by simpa using hperm
            have hbody := erc20TransferBodyStatic hex acc.storage I
              (by simp only [initState]; exact hwv) henoughS
              (by simp only [initState]; exact hpf)
            rw [hself] at hbody
            exact (permSplit_false hpf (erc20TransferX_afterDebit (g := Sat256.ofUInt256 g)
                hsz68 hsize hbig hcanonTo henough hreach))
              |>.reEquivStaticHalt hcode hd hdec hbody
          by_cases hfit : transferNewToNat σ I < UInt256.size
          · have hfitS : transferNewToNatOf acc.storage I I < UInt256.size := by
              rwa [transferNewToNat_of_get? hacc] at hfit
            have hbody := erc20TransferBodyReturns hex acc.storage I
              (by simp only [initState]; exact hwv) henoughS hfitS
              (by simpa [initState] using hperm)
            rw [hself] at hbody
            exact (erc20X_transfer (g := Sat256.ofUInt256 g)
                hsz68 hsize hbig hperm hcanonTo henough hfit hreach)
              |>.reEquivExecutionGen hcode hd hdec hbody
                (by
                  rw [transferFinalMap_eq hacc, setStorage_initState_accountMap hacc]
                  rfl)
                (returnEquiv_of_encode boolTrueReturnEncoding)
          · have hover : UInt256.size ≤ transferNewToNat σ I := by omega
            have hoverS : UInt256.size ≤ transferNewToNatOf acc.storage I I := by
              rwa [transferNewToNat_of_get? hacc] at hover
            have hbody := erc20TransferBodyReverts_overflow hex acc.storage I
              (by simp only [initState]; exact hwv) henoughS hoverS
              (by simpa [initState] using hperm)
            rw [hself] at hbody
            exact (erc20TransferX_overflow (g := Sat256.ofUInt256 g)
                hsz68 hsize hbig hperm hcanonTo henough hover hreach)
              |>.reEquivExecutionRevert hcode hd hdec hbody
        · have hlt : (transferFromBalanceWord σ I).toNat < (transferValueWord I).toNat := by
            omega
          have hltS : (transferFromBalanceOf acc.storage I).toNat <
              (transferValueWord I).toNat := by
            rwa [transferFromBalanceWord_of_get? hacc] at hlt
          have hbody := erc20TransferBodyReverts_insufficient hex acc.storage I
            (by simp only [initState]; exact hwv) hltS
          rw [hself] at hbody
          exact (erc20TransferX_insufficient (g := Sat256.ofUInt256 g)
              hsz68 hsize hbig hcanonTo hlt hreach)
            |>.reEquivExecutionRevert hcode hd hdec hbody
      · have hdec := erc20Decode_transfer_none_noncanon (I := I) hsz68 hbig hcanonTo
        have hnc : UInt256.eq (transferToWord I)
            (UInt256.land (transferToWord I) erc20AddrMask) = ⟨0⟩ :=
          uInt256_eq_zero_of_ne (fun he => hcanonTo (solcAddrCanonical_of_clean he))
        exact (erc20TransferX_noncanon_to (g := Sat256.ofUInt256 g)
            hsz68 hsize hbig hnc hreach)
          |>.reEquivDecodingFailed hcode hd hdec
    · have hbigge : 2 ^ 255 + 4 ≤ I.calldata.size := by omega
      have hdec := erc20Decode_transfer_none_huge (I := I) hbigge
      exact (erc20TransferX_hugearg (g := Sat256.ofUInt256 g) hsz4 hsize hbigge hreach)
        |>.reEquivDecodingFailed hcode hd hdec
  · have hshort : I.calldata.size < 68 := by omega
    have hdec := erc20Decode_transfer_none_short (I := I) hsz4 hshort
    exact (erc20TransferX_shortarg (g := Sat256.ofUInt256 g) hsz4 hsize hshort hreach)
      |>.reEquivDecodingFailed hcode hd hdec

end ERC20
