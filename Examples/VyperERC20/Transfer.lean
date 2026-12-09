import Reasoning.WordArithmetic
import Examples.VyperERC20.Approve
import Reasoning.Initcode

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace VyperERC20

/-! ## Source side for `transfer(address,uint256)` under the Vyper storage layout -/

abbrev transferToWord (I : ExecutionEnv) : UInt256 :=
  calldataWord I.calldata 4

abbrev transferValueWord (I : ExecutionEnv) : UInt256 :=
  calldataWord I.calldata 36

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

abbrev transferFromBalanceValue (fb : UInt256) : Value :=
  .int (Int.ofNat fb.toNat)

/-- The locals after `let fromBalance = balanceOf[msg.sender]`. -/
abbrev transferStoreFromBalance (fb : UInt256) (I : ExecutionEnv) : Store :=
  (transferStore I).insert "fromBalance" (transferFromBalanceValue fb)

def transferDebitOf (s : SlotMap) (E I : ExecutionEnv) : UInt256 :=
  UInt256.ofNat ((transferFromBalanceOf s E).toNat - (transferValueWord I).toNat)

/-- The storage map after the sender debit. -/
def transferDebitSlots (s : SlotMap) (E I : ExecutionEnv) : SlotMap :=
  s.store (transferSenderSlotI E) (transferDebitOf s E I)

def transferToBalanceOf (s : SlotMap) (E I : ExecutionEnv) : UInt256 :=
  (transferDebitSlots s E I).load (transferToSlot I)

abbrev transferToBalanceValue (tb : UInt256) : Value :=
  .int (Int.ofNat tb.toNat)

/-- The locals after `let toBalance = balanceOf[to]`. -/
abbrev transferStoreToBalance (fb tb : UInt256) (I : ExecutionEnv) : Store :=
  (transferStoreFromBalance fb I).insert "toBalance" (transferToBalanceValue tb)

def transferNewToNatOf (s : SlotMap) (E I : ExecutionEnv) : ℕ :=
  (transferToBalanceOf s E I).toNat + (transferValueWord I).toNat

def transferNewToWordOf (s : SlotMap) (E I : ExecutionEnv) : UInt256 :=
  UInt256.ofNat (transferNewToNatOf s E I)

abbrev transferNewToValue (nn : ℕ) : Value :=
  .int (Int.ofNat nn)

/-- The locals after `let newToBalance = toBalance + value`. -/
abbrev transferStoreNewToBalance (fb tb : UInt256) (nn : ℕ) (I : ExecutionEnv) : Store :=
  (transferStoreToBalance fb tb I).insert "newToBalance" (transferNewToValue nn)

/-- The locals before the sender debit, for the entry storage map `s`. -/
abbrev transferLocalsFrom (s : SlotMap) (E I : ExecutionEnv) : Store :=
  transferStoreFromBalance (transferFromBalanceOf s E) I

abbrev transferLocalsTo (s : SlotMap) (E I : ExecutionEnv) : Store :=
  transferStoreToBalance (transferFromBalanceOf s E) (transferToBalanceOf s E I) I

abbrev transferLocalsNew (s : SlotMap) (E I : ExecutionEnv) : Store :=
  transferStoreNewToBalance (transferFromBalanceOf s E) (transferToBalanceOf s E I)
    (transferNewToNatOf s E I) I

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

theorem transferNewToWord_toNat (σ : AccountMap) (I : ExecutionEnv)
    (hfit : transferNewToNat σ I < UInt256.size) :
    (transferNewToWord σ I).toNat = transferNewToNat σ I := by
  unfold transferNewToWord
  exact ulit_toNat' _ hfit

theorem erc20Decode_transfer_ok {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size)
    (hcanon : (transferToWord I).toNat < EVM.addressModulus) :
    decodeCalldataWithMode DecodeMode.vyper (transferTransition.params.map Param.name)
      (transitionSignature transferTransition).paramTypes I.calldata = some (transferStore I) := by
  show decodeCalldataWithMode DecodeMode.vyper ["to", "value"] [addr, uint256] I.calldata = _
  simpa [addr, uint256, abiUInt256, transferStore, transferToValue, transferValueValue,
    transferToWord, transferValueWord, calldataWord]
    using decodeCalldataWithMode_vyper_addr_uint256_ok
      (cd := I.calldata) (x := "to") (y := "value") hsz68 hcanon

theorem erc20Decode_transfer_none_short {I : ExecutionEnv}
    (hsz4 : 4 ≤ I.calldata.size) (hshort : I.calldata.size < 68) :
    decodeCalldataWithMode DecodeMode.vyper (transferTransition.params.map Param.name)
      (transitionSignature transferTransition).paramTypes I.calldata = none := by
  show decodeCalldataWithMode DecodeMode.vyper ["to", "value"] [addr, uint256] I.calldata = none
  simpa [addr, uint256, abiUInt256]
    using decodeCalldataWithMode_vyper_addr_uint256_none_short
      (cd := I.calldata) (x := "to") (y := "value") hsz4 hshort

theorem erc20Decode_transfer_none_noncanon {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size)
    (hnc : ¬ (transferToWord I).toNat < EVM.addressModulus) :
    decodeCalldataWithMode DecodeMode.vyper (transferTransition.params.map Param.name)
      (transitionSignature transferTransition).paramTypes I.calldata = none := by
  show decodeCalldataWithMode DecodeMode.vyper ["to", "value"] [addr, uint256] I.calldata = none
  simpa [addr, uint256, abiUInt256, calldataWord, transferToWord]
    using decodeCalldataWithMode_vyper_addr_uint256_none_noncanon
      (cd := I.calldata) (x := "to") (y := "value") hsz68 hnc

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

theorem transferStoreFromBalance_fromBalance (fb : UInt256) (I : ExecutionEnv) :
    (transferStoreFromBalance fb I).get? "fromBalance" =
      some (transferFromBalanceValue fb) := by
  rw [transferStoreFromBalance, store_get_self]

theorem transferStoreFromBalance_value (fb : UInt256) (I : ExecutionEnv) :
    (transferStoreFromBalance fb I).get? "value" = some (transferValueValue I) := by
  rw [transferStoreFromBalance, store_get_ne _ _ (by decide), transferStore_value]

theorem transferStoreFromBalance_to (fb : UInt256) (I : ExecutionEnv) :
    (transferStoreFromBalance fb I).get? "to" = some (transferToValue I) := by
  rw [transferStoreFromBalance, store_get_ne _ _ (by decide), transferStore_to]

theorem transferStoreFromBalance_balanceOf (fb : UInt256) (I : ExecutionEnv) :
    (transferStoreFromBalance fb I).get? "balanceOf" = none := by
  rw [transferStoreFromBalance, store_get_ne _ _ (by decide), transferStore_balanceOf]

theorem transferStoreToBalance_toBalance (fb tb : UInt256) (I : ExecutionEnv) :
    (transferStoreToBalance fb tb I).get? "toBalance" =
      some (transferToBalanceValue tb) := by
  rw [transferStoreToBalance, store_get_self]

theorem transferStoreToBalance_value (fb tb : UInt256) (I : ExecutionEnv) :
    (transferStoreToBalance fb tb I).get? "value" = some (transferValueValue I) := by
  rw [transferStoreToBalance, store_get_ne _ _ (by decide), transferStoreFromBalance_value]

theorem transferStoreNewToBalance_newToBalance (fb tb : UInt256) (nn : ℕ) (I : ExecutionEnv) :
    (transferStoreNewToBalance fb tb nn I).get? "newToBalance" =
      some (transferNewToValue nn) := by
  rw [transferStoreNewToBalance, store_get_self]

theorem transferStoreNewToBalance_to (fb tb : UInt256) (nn : ℕ) (I : ExecutionEnv) :
    (transferStoreNewToBalance fb tb nn I).get? "to" = some (transferToValue I) := by
  rw [transferStoreNewToBalance, store_get_ne _ _ (by decide), transferStoreToBalance,
    store_get_ne _ _ (by decide), transferStoreFromBalance_to]

theorem transferStoreNewToBalance_value (fb tb : UInt256) (nn : ℕ) (I : ExecutionEnv) :
    (transferStoreNewToBalance fb tb nn I).get? "value" = some (transferValueValue I) := by
  rw [transferStoreNewToBalance, store_get_ne _ _ (by decide), transferStoreToBalance_value]

theorem transferStoreNewToBalance_balanceOf (fb tb : UInt256) (nn : ℕ) (I : ExecutionEnv) :
    (transferStoreNewToBalance fb tb nn I).get? "balanceOf" = none := by
  rw [transferStoreNewToBalance, store_get_ne _ _ (by decide), transferStoreToBalance,
    store_get_ne _ _ (by decide), transferStoreFromBalance_balanceOf]

theorem evalExpr_transfer_sender (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? vyperERC20Config { contract := erc20Contract, locals := transferStore I } evm
      sender = .ok (.address evm.executionEnv.source) := by
  simp [sender, ERC20.sender, evalExpr?, envValue, pure]

theorem evalExpr_transfer_to (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? vyperERC20Config { contract := erc20Contract, locals := transferStore I } evm
      (.var "to") = .ok (transferToValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferStore_to]

theorem evalExpr_transfer_to_fromBalance (fb : UInt256) (evm' : EVM.State) (I : ExecutionEnv) :
    evalExpr? vyperERC20Config
      { contract := erc20Contract, locals := transferStoreFromBalance fb I } evm'
      (.var "to") = .ok (transferToValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferStoreFromBalance_to]

theorem evalExpr_transfer_to_newToBalance (fb tb : UInt256) (nn : ℕ) (evm' : EVM.State)
    (I : ExecutionEnv) :
    evalExpr? vyperERC20Config
      { contract := erc20Contract, locals := transferStoreNewToBalance fb tb nn I } evm'
      (.var "to") = .ok (transferToValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferStoreNewToBalance_to]

theorem evalExpr_transfer_value (evm : EVM.State) (I : ExecutionEnv) :
    evalExpr? vyperERC20Config { contract := erc20Contract, locals := transferStore I } evm
      (.var "value") = .ok (transferValueValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferStore_value]

theorem evalExpr_transfer_value_newToBalance (fb tb : UInt256) (nn : ℕ) (evm' : EVM.State)
    (I : ExecutionEnv) :
    evalExpr? vyperERC20Config
      { contract := erc20Contract, locals := transferStoreNewToBalance fb tb nn I } evm'
      (.var "value") = .ok (transferValueValue I) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferStoreNewToBalance_value]

/-- The `Transfer(msg.sender, to, value)` event arguments of the shared ERC20 spec. -/
theorem evalExprs_transfer_event (fb tb : UInt256) (nn : ℕ) (evm' : EVM.State)
    (I : ExecutionEnv) :
    evalExprs? vyperERC20Config
      { contract := erc20Contract, locals := transferStoreNewToBalance fb tb nn I } evm'
      [ERC20.sender, .var "to", .var "value"]
      = .ok [.address evm'.executionEnv.source, transferToValue I, transferValueValue I] := by
  simp [evalExprs?, evalExpr_transfer_to_newToBalance, evalExpr_transfer_value_newToBalance,
    ERC20.sender, evalExpr?, envValue, EvalResult.bind, bind, pure]

def transferSenderEvaledRef (evm : EVM.State) : EvaledStorageRef :=
  { base := "balanceOf", steps := [.mindex (.address evm.executionEnv.source)] }

theorem evalStorageRef_transfer_sender_balance (evm : EVM.State) (I : ExecutionEnv) :
    evalStorageRef vyperERC20Config { contract := erc20Contract, locals := transferStore I } evm
      (balanceOfRef sender) = .ok (transferSenderEvaledRef evm) := by
  simp [evalStorageRef, evalStorageRefStep, balanceOfRef, ERC20.balanceOfRef, sender, ERC20.sender,
    envValue, transferSenderEvaledRef, valueToKey?, EvalResult.seqList, EvalResult.bind,
    EvalResult.ofOption, bind, pure, evalExpr?]

theorem evalStorageRef_transfer_sender_balance_fromBalance
    (fb : UInt256) (evm : EVM.State) (I : ExecutionEnv) :
    evalStorageRef vyperERC20Config
      { contract := erc20Contract, locals := transferStoreFromBalance fb I } evm
      (balanceOfRef sender) = .ok (transferSenderEvaledRef evm) := by
  simp [evalStorageRef, evalStorageRefStep, balanceOfRef, ERC20.balanceOfRef, sender, ERC20.sender,
    envValue, transferSenderEvaledRef, valueToKey?, EvalResult.seqList, EvalResult.bind,
    EvalResult.ofOption, bind, pure, evalExpr?]

def transferToEvaledRef (I : ExecutionEnv) : EvaledStorageRef :=
  { base := "balanceOf",
    steps := [.mindex (.address (AccountAddress.ofNat (transferToWord I).toNat))] }

theorem evalStorageRef_transfer_to_balance_fromBalance
    (fb : UInt256) (evm' : EVM.State) (I : ExecutionEnv) :
    evalStorageRef vyperERC20Config
      { contract := erc20Contract, locals := transferStoreFromBalance fb I } evm'
      (balanceOfRef (.var "to")) = .ok (transferToEvaledRef I) := by
  simp [evalStorageRef, evalStorageRefStep, balanceOfRef, ERC20.balanceOfRef, transferToEvaledRef,
    transferToValue, valueToKey?, EvalResult.seqList, EvalResult.bind, EvalResult.ofOption,
    bind, pure, evalExpr_transfer_to_fromBalance]

theorem evalStorageRef_transfer_to_balance_newToBalance
    (fb tb : UInt256) (nn : ℕ) (evm' : EVM.State) (I : ExecutionEnv) :
    evalStorageRef vyperERC20Config
      { contract := erc20Contract, locals := transferStoreNewToBalance fb tb nn I } evm'
      (balanceOfRef (.var "to")) = .ok (transferToEvaledRef I) := by
  simp [evalStorageRef, evalStorageRefStep, balanceOfRef, ERC20.balanceOfRef, transferToEvaledRef,
    transferToValue, valueToKey?, EvalResult.seqList, EvalResult.bind, EvalResult.ofOption,
    bind, pure, evalExpr_transfer_to_newToBalance]

theorem evalExpr_transfer_require_from_true (fb : UInt256) (evm' : EVM.State) (I : ExecutionEnv)
    (henough : (transferValueWord I).toNat ≤ fb.toNat) :
    evalExpr? vyperERC20Config
      { contract := erc20Contract, locals := transferStoreFromBalance fb I } evm'
      (.binary .ge (.var "fromBalance") (.var "value")) = .ok (.bool true) := by
  simp only [evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, pure]
  rw [transferStoreFromBalance_fromBalance, transferStoreFromBalance_value]
  simp [evalBinaryOp?, transferFromBalanceValue, transferValueValue]
  exact henough

theorem evalExpr_transfer_require_from_false (fb : UInt256) (evm' : EVM.State) (I : ExecutionEnv)
    (hlt : fb.toNat < (transferValueWord I).toNat) :
    evalExpr? vyperERC20Config
      { contract := erc20Contract, locals := transferStoreFromBalance fb I } evm'
      (.binary .ge (.var "fromBalance") (.var "value")) = .ok (.bool false) := by
  simp only [evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, pure]
  rw [transferStoreFromBalance_fromBalance, transferStoreFromBalance_value]
  simp [evalBinaryOp?, transferFromBalanceValue, transferValueValue]
  omega

theorem evalExpr_transfer_debit (s : SlotMap) (E I : ExecutionEnv) (evm' : EVM.State)
    (henough : (transferValueWord I).toNat ≤ (transferFromBalanceOf s E).toNat) :
    evalExpr? vyperERC20Config
      { contract := erc20Contract, locals := transferLocalsFrom s E I } evm'
      (.binary .sub (.var "fromBalance") (.var "value")) =
        .ok (.int (Int.ofNat (transferDebitOf s E I).toNat)) := by
  have hsub :
      Int.ofNat (transferFromBalanceOf s E).toNat -
          Int.ofNat (transferValueWord I).toNat =
        Int.ofNat ((transferFromBalanceOf s E).toNat - (transferValueWord I).toNat) := by
    exact (Int.ofNat_sub henough).symm
  have htoNat : (transferDebitOf s E I).toNat =
      (transferFromBalanceOf s E).toNat - (transferValueWord I).toNat := by
    unfold transferDebitOf
    exact ulit_toNat' _ (lt_of_le_of_lt (Nat.sub_le _ _) (transferFromBalanceOf s E).val.isLt)
  simp only [evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, pure]
  rw [transferStoreFromBalance_fromBalance, transferStoreFromBalance_value]
  simp [evalBinaryOp?, transferFromBalanceValue, transferValueValue, hsub, htoNat]
  exact hsub

section Threaded

variable {evm₀ : EVM.State}

theorem evalExpr_transfer_sender_balance (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) :
    evalExpr? vyperERC20Config { contract := erc20Contract, locals := transferStore I }
      (evm₀.setStorage s) (.storage (balanceOfRef sender)) =
        .ok (transferFromBalanceValue (transferFromBalanceOf s evm₀.executionEnv)) := by
  rw [evalExpr_storage_vyper_scalar (hbackend := rfl) (hcheck := by rfl) (t := .int uint256Int)
    (hbase := transferStore_balanceOf I)
    (her := evalStorageRef_transfer_sender_balance (evm₀.setStorage s) I)
    (hty := by simp [storageTypeAt?, transferSenderEvaledRef, erc20Contract,
       ERC20.erc20StorageDecls, uint256Storage, ERC20.uint256Storage, storageTypeStep?])
    (hloc := vyperERC20Config_storage_balanceOf
      (.address (evm₀.setStorage s).executionEnv.source)),
    storage_setStorage hex]
  simp only [transferSenderEvaledRef, setStorage_executionEnv]
  exact congrArg EvalResult.ok (storageLocLoad_uint256 s _)

theorem transferAssignSender (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv) :
    assignStorageRef? vyperERC20Config
      { contract := erc20Contract, locals := transferLocalsFrom s evm₀.executionEnv I }
      (evm₀.setStorage s)
      .storage (balanceOfRef sender)
      (.int (Int.ofNat (transferDebitOf s evm₀.executionEnv I).toNat)) =
        .ok ({ contract := erc20Contract, locals := transferLocalsFrom s evm₀.executionEnv I },
          evm₀.setStorage (transferDebitSlots s evm₀.executionEnv I)) := by
  simp only [balanceOfRef]
  apply assignStorageRef_storage_vyper_scalar (hbackend := rfl) (hcheck := by rfl)
      (hleaf := Or.inl ⟨_, rfl⟩) (ty := uint256Storage)
      (hbase := transferStoreFromBalance_balanceOf _ I)
      (her := evalStorageRef_transfer_sender_balance_fromBalance _
        (evm₀.setStorage s) I)
      (hty := by simp [storageTypeAt?, transferSenderEvaledRef, erc20Contract,
         ERC20.erc20StorageDecls, uint256Storage, ERC20.uint256Storage, storageTypeStep?])
      (hloc := vyperERC20Config_storage_balanceOf
        (.address (evm₀.setStorage s).executionEnv.source))
  have hst := storageLocStore_threaded hex (storageLocStore_uint256 s
    (transferSenderSlotI evm₀.executionEnv) (transferDebitOf s evm₀.executionEnv I))
  simpa [transferDebitSlots, transferSenderSlotI] using hst

theorem evalExpr_transfer_to_balance (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv) :
    evalExpr? vyperERC20Config
      { contract := erc20Contract, locals := transferLocalsFrom s evm₀.executionEnv I }
      (evm₀.setStorage (transferDebitSlots s evm₀.executionEnv I))
      (.storage (balanceOfRef (.var "to"))) =
        .ok (transferToBalanceValue (transferToBalanceOf s evm₀.executionEnv I)) := by
  rw [evalExpr_storage_vyper_scalar (hbackend := rfl) (hcheck := by rfl) (t := .int uint256Int)
    (hbase := transferStoreFromBalance_balanceOf _ I)
    (her := evalStorageRef_transfer_to_balance_fromBalance _ _ I)
    (hty := by simp [storageTypeAt?, transferToEvaledRef, erc20Contract,
       ERC20.erc20StorageDecls, uint256Storage, ERC20.uint256Storage, storageTypeStep?])
    (hloc := vyperERC20Config_storage_balanceOf
      (.address (AccountAddress.ofNat (transferToWord I).toNat))),
    storage_setStorage hex]
  exact congrArg EvalResult.ok (storageLocLoad_uint256 _ _)

theorem evalExpr_transfer_newToBalance (s : SlotMap) (E I : ExecutionEnv) (evm' : EVM.State)
    (hfit : transferNewToNatOf s E I < UInt256.size) :
    evalExpr? vyperERC20Config
      { contract := erc20Contract, locals := transferLocalsTo s E I } evm'
      (ERC20.valueInUInt256 (.binary .add (.var "toBalance") (.var "value"))) =
        .ok (transferNewToValue (transferNewToNatOf s E I)) := by
  unfold transferNewToNatOf at hfit ⊢
  simp only [ERC20.valueInUInt256, evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, pure]
  rw [transferStoreToBalance_toBalance, transferStoreToBalance_value]
  generalize transferToBalanceOf s E I = tb at *
  have hlt : ¬ Int.ofNat (tb.toNat + (transferValueWord I).toNat) ≥ (2 : Int) ^ 256 := by
    exact not_le.mpr (Int.ofNat_lt.mpr (by simpa [UInt256.size] using hfit))
  have hnonneg : ¬ Int.ofNat (tb.toNat + (transferValueWord I).toNat) < 0 := by
    exact not_lt_of_ge (Int.ofNat_nonneg _)
  simp [evalBinaryOp?, transferToBalanceValue, transferValueValue, transferNewToValue,
    uint256Int, ERC20.uint256Int, hlt, hnonneg]
  constructor
  · exact Int.add_nonneg (Int.ofNat_nonneg _) (Int.ofNat_nonneg _)
  · have hfitNat : tb.toNat + (transferValueWord I).toNat < 2 ^ 256 := by
      simpa [UInt256.size] using hfit
    exact Int.ofNat_lt.mpr hfitNat

theorem evalExpr_transfer_newToBalance_revert (s : SlotMap) (E I : ExecutionEnv)
    (evm' : EVM.State) (hover : UInt256.size ≤ transferNewToNatOf s E I) :
    evalExpr? vyperERC20Config
      { contract := erc20Contract, locals := transferLocalsTo s E I } evm'
      (ERC20.valueInUInt256 (.binary .add (.var "toBalance") (.var "value"))) = .revert := by
  unfold transferNewToNatOf at hover
  simp only [ERC20.valueInUInt256, evalExpr?, EvalResult.ofOption, EvalResult.bind, bind, pure]
  rw [transferStoreToBalance_toBalance, transferStoreToBalance_value]
  generalize transferToBalanceOf s E I = tb at *
  have hge : Int.ofNat (tb.toNat + (transferValueWord I).toNat) ≥ (2 : Int) ^ 256 := by
    rw [UInt256.size] at hover
    exact Int.ofNat_le.mpr hover
  simp [evalBinaryOp?, transferToBalanceValue, transferValueValue,
    uint256Int, ERC20.uint256Int]
  intro _
  simpa using hge

theorem evalExpr_transfer_newToBalance_var (fb tb : UInt256) (nn : ℕ) (evm' : EVM.State)
    (I : ExecutionEnv) :
    evalExpr? vyperERC20Config
      { contract := erc20Contract, locals := transferStoreNewToBalance fb tb nn I } evm'
      (.var "newToBalance") = .ok (transferNewToValue nn) := by
  simp only [evalExpr?, EvalResult.ofOption]
  rw [transferStoreNewToBalance_newToBalance]

theorem transferAssignTo (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv)
    (hfit : transferNewToNatOf s evm₀.executionEnv I < UInt256.size) :
    assignStorageRef? vyperERC20Config
      { contract := erc20Contract, locals := transferLocalsNew s evm₀.executionEnv I }
      (evm₀.setStorage (transferDebitSlots s evm₀.executionEnv I))
      .storage (balanceOfRef (.var "to"))
      (transferNewToValue (transferNewToNatOf s evm₀.executionEnv I)) =
        .ok ({ contract := erc20Contract, locals := transferLocalsNew s evm₀.executionEnv I },
          evm₀.setStorage (transferPostSlots s evm₀.executionEnv I)) := by
  have hbase := transferStoreNewToBalance_balanceOf (transferFromBalanceOf s evm₀.executionEnv)
    (transferToBalanceOf s evm₀.executionEnv I) (transferNewToNatOf s evm₀.executionEnv I) I
  have her :=
    evalStorageRef_transfer_to_balance_newToBalance (transferFromBalanceOf s evm₀.executionEnv)
      (transferToBalanceOf s evm₀.executionEnv I) (transferNewToNatOf s evm₀.executionEnv I)
      (evm₀.setStorage (transferDebitSlots s evm₀.executionEnv I)) I
  have hty :
      storageTypeAt? erc20Contract.storage (transferToEvaledRef I) =
        some (.elem (.int uint256Int)) := by
    simp [storageTypeAt?, transferToEvaledRef, erc20Contract,
      ERC20.erc20StorageDecls, uint256Storage, ERC20.uint256Storage, storageTypeStep?]
  have hloc :
      vyperERC20Config.storageBackend.locate? (transferToEvaledRef I)
        = some (.leaf (vyperUint256Loc (transferToSlot I))) := by
    simpa [transferToEvaledRef, transferToSlot] using
      vyperERC20Config_storage_balanceOf
        (.address (AccountAddress.ofNat (transferToWord I).toNat))
  simp only [balanceOfRef]
  refine assignStorageRef_storage_vyper_scalar
    (cfg := vyperERC20Config)
    (stele := { contract := erc20Contract, locals := transferLocalsNew s evm₀.executionEnv I })
    (evm := evm₀.setStorage (transferDebitSlots s evm₀.executionEnv I))
    (evm' := evm₀.setStorage (transferPostSlots s evm₀.executionEnv I))
    (slot := { base := "balanceOf", steps := [.mindex (.var "to")] })
    (er := transferToEvaledRef I)
    (ty := uint256Storage)
    (loc := vyperUint256Loc (transferToSlot I))
    (hbackend := rfl) (hcheck := by rfl)
    (n := Int.ofNat (transferNewToNatOf s evm₀.executionEnv I))
    hbase her hty hloc (Or.inl ⟨_, rfl⟩) ?_
  rw [← transferNewToWordOf_toNat s evm₀.executionEnv I hfit]
  exact storageLocStore_threaded hex (storageLocStore_uint256 _ (transferToSlot I) _)

theorem erc20TransferBodyReturns (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (henough : (transferValueWord I).toNat ≤ (transferFromBalanceOf s evm₀.executionEnv).toNat)
    (hfit : transferNewToNatOf s evm₀.executionEnv I < UInt256.size)
    (hperm : evm₀.executionEnv.perm = true) :
    ExecTransitionBody vyperERC20Config erc20Contract (evm₀.setStorage s)
      (transferStore I) transferTransition.body
      (.returned { contract := erc20Contract, locals := transferLocalsNew s evm₀.executionEnv I }
        (evm₀.setStorage (transferPostSlots s evm₀.executionEnv I))
        (some [(.bool true)])) := by
  refine ExecFuncBody.execBlockRet ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalCallvalueEq_true (by simpa using hwv))) ?_
  refine ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_transfer_sender_balance hex s I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_transfer_require_from_true _ _ I henough)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa using hperm))
      (evalExpr_transfer_debit s evm₀.executionEnv I _ henough)
      (transferAssignSender hex s I)) ?_
  refine ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_transfer_to_balance hex s I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.letDecl (evalExpr_transfer_newToBalance s evm₀.executionEnv I _ hfit)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa using hperm))
      (evalExpr_transfer_newToBalance_var _ _ _ _ I)
      (transferAssignTo hex s I hfit)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.emit
      (hperm := by simpa using hperm)
      (evalExprs_transfer_event _ _ _ _ I)) ?_
  exact ExecBlock.consReturn (ExecStmt.return (by simp [evalExprs?, evalExpr?, EvalResult.bind, bind, pure]))

/-- Static mode: the body halts at its first storage write (the sender debit). -/
theorem erc20TransferBodyStatic (hex : CodeOwnerExists evm₀) (s : SlotMap) (I : ExecutionEnv)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (henough : (transferValueWord I).toNat ≤ (transferFromBalanceOf s evm₀.executionEnv).toNat)
    (hperm : evm₀.executionEnv.perm = false) :
    ExecTransitionBody vyperERC20Config erc20Contract (evm₀.setStorage s)
      (transferStore I) transferTransition.body .staticViolation := by
  refine ExecFuncBody.execBlockStatic ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalCallvalueEq_true (by simpa using hwv))) ?_
  refine ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_transfer_sender_balance hex s I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_transfer_require_from_true _ _ I henough)) ?_
  exact ExecBlock.consStatic
    (ExecStmt.assignStatic (evalExpr_transfer_debit s evm₀.executionEnv I _ henough)
      (transferAssignSender hex s I) (by simpa using hperm))

theorem erc20TransferBodyReverts_insufficient (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (hlt : (transferFromBalanceOf s evm₀.executionEnv).toNat < (transferValueWord I).toNat) :
    ExecTransitionBody vyperERC20Config erc20Contract (evm₀.setStorage s)
      (transferStore I) transferTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalCallvalueEq_true (by simpa using hwv))) ?_
  refine ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_transfer_sender_balance hex s I)) ?_
  exact ExecBlock.consRevert
    (ExecStmt.requireFalse (evalExpr_transfer_require_from_false _ _ I hlt))

theorem erc20TransferBodyReverts_overflow (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (I : ExecutionEnv)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (henough : (transferValueWord I).toNat ≤ (transferFromBalanceOf s evm₀.executionEnv).toNat)
    (hover : UInt256.size ≤ transferNewToNatOf s evm₀.executionEnv I)
    (hperm : evm₀.executionEnv.perm = true) :
    ExecTransitionBody vyperERC20Config erc20Contract (evm₀.setStorage s)
      (transferStore I) transferTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalCallvalueEq_true (by simpa using hwv))) ?_
  refine ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_transfer_sender_balance hex s I)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_transfer_require_from_true _ _ I henough)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa using hperm))
      (evalExpr_transfer_debit s evm₀.executionEnv I _ henough)
      (transferAssignSender hex s I)) ?_
  refine ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_transfer_to_balance hex s I)) ?_
  exact ExecBlock.consRevert
    (ExecStmt.letDeclRevert (evalExpr_transfer_newToBalance_revert s evm₀.executionEnv I _ hover))

end Threaded

/-! ## Vyper bytecode memory for the `transfer` success path -/

def transferSelectorWord : UInt256 :=
  ⟨0xa9059cbb⟩

def transferEventTopic : UInt256 :=
  ⟨0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef⟩

def transferDispatchMem : ByteArray :=
  vyperERC20Bytecode.write 811 ByteArray.empty 30 2

theorem transferDispatchMem_size : transferDispatchMem.size = 32 := by
  native_decide

def transferToArgMem (dst : UInt256) : ByteArray :=
  (UInt256.toByteArray dst).write 0 transferDispatchMem 64 32

def transferSenderKeyMem (dst owner : UInt256) : ByteArray :=
  wordAt32Mem owner (transferToArgMem dst)

def transferSenderHashMem (dst owner : UInt256) : ByteArray :=
  wordAt0Mem ⟨0⟩ (transferSenderKeyMem dst owner)

def transferSenderKeyMemAgain (dst owner : UInt256) : ByteArray :=
  wordAt32Mem owner (transferSenderHashMem dst owner)

def transferSenderHashMemAgain (dst owner : UInt256) : ByteArray :=
  wordAt0Mem ⟨0⟩ (transferSenderKeyMemAgain dst owner)

def transferToKeyMem (dst owner : UInt256) : ByteArray :=
  wordAt32Mem dst (transferSenderHashMemAgain dst owner)

def transferToHashMem (dst owner : UInt256) : ByteArray :=
  wordAt0Mem ⟨0⟩ (transferToKeyMem dst owner)

def transferLogMem (dst owner val : UInt256) : ByteArray :=
  (UInt256.toByteArray val).write 0 (transferToHashMem dst owner) 96 32

def transferReturnMem (dst owner val : UInt256) : ByteArray :=
  (UInt256.toByteArray (⟨1⟩ : UInt256)).write 0 (transferLogMem dst owner val) 96 32

theorem transferToArgMem_size (dst : UInt256) :
    (transferToArgMem dst).size = 96 := by
  unfold transferToArgMem
  rw [toByteArray_write_eq _ _ _ (by rw [transferDispatchMem_size]; omega)
      (by rw [transferDispatchMem_size]; exact lt_usize 32 (by norm_num)),
    ByteArray.size_append, ByteArray.size_append, transferDispatchMem_size, ByteArray_zeroes_size,
    toByteArray_size]

theorem transferSenderKeyMem_size (dst owner : UInt256) :
    (transferSenderKeyMem dst owner).size = 96 := by
  unfold transferSenderKeyMem
  exact wordAt32Mem_size_96 owner (transferToArgMem_size dst)

theorem transferSenderHashMem_size (dst owner : UInt256) :
    (transferSenderHashMem dst owner).size = 96 := by
  unfold transferSenderHashMem
  exact wordAt0Mem_size_96 ⟨0⟩ (transferSenderKeyMem_size dst owner)

theorem transferSenderKeyMemAgain_size (dst owner : UInt256) :
    (transferSenderKeyMemAgain dst owner).size = 96 := by
  unfold transferSenderKeyMemAgain
  exact wordAt32Mem_size_96 owner (transferSenderHashMem_size dst owner)

theorem transferSenderHashMemAgain_size (dst owner : UInt256) :
    (transferSenderHashMemAgain dst owner).size = 96 := by
  unfold transferSenderHashMemAgain
  exact wordAt0Mem_size_96 ⟨0⟩ (transferSenderKeyMemAgain_size dst owner)

theorem transferToKeyMem_size (dst owner : UInt256) :
    (transferToKeyMem dst owner).size = 96 := by
  unfold transferToKeyMem
  exact wordAt32Mem_size_96 dst (transferSenderHashMemAgain_size dst owner)

theorem transferToHashMem_size (dst owner : UInt256) :
    (transferToHashMem dst owner).size = 96 := by
  unfold transferToHashMem
  exact wordAt0Mem_size_96 ⟨0⟩ (transferToKeyMem_size dst owner)

theorem transferLogMem_size (dst owner val : UInt256) :
    (transferLogMem dst owner val).size = 128 := by
  unfold transferLogMem
  simpa [transferToHashMem_size] using
    write_end_size_from (UInt256.toByteArray val) (transferToHashMem dst owner) 0 32
      (by decide)
      (by rw [toByteArray_size])

theorem transferToArgMem_read64 (dst : UInt256) :
    (transferToArgMem dst).readWithPadding 64 32 = UInt256.toByteArray dst := by
  unfold transferToArgMem
  exact toByteArray_write_read_back_of_gap dst transferDispatchMem 64
    (by rw [transferDispatchMem_size]; exact lt_usize 32 (by norm_num))

theorem transferSenderKeyMem_read32 (dst owner : UInt256) :
    (transferSenderKeyMem dst owner).readWithPadding 32 32 = UInt256.toByteArray owner := by
  unfold transferSenderKeyMem wordAt32Mem
  rw [write32_read_back _ _ _ (by rw [toByteArray_size])
    (by rw [transferToArgMem_size dst]; omega)]
  apply ByteArray.ext
  rw [ByteArray.data_extract]
  exact Array.extract_eq_self_of_le (by
    change (UInt256.toByteArray owner).size ≤ 32
    rw [toByteArray_size])

theorem transferSenderHashMem_read0 (dst owner : UInt256) :
    (transferSenderHashMem dst owner).readWithPadding 0 32 =
      UInt256.toByteArray (⟨0⟩ : UInt256) := by
  unfold transferSenderHashMem
  exact wordAt0Mem_read0 ⟨0⟩ (transferSenderKeyMem dst owner)

theorem transferSenderHashMem_read32 (dst owner : UInt256) :
    (transferSenderHashMem dst owner).readWithPadding 32 32 = UInt256.toByteArray owner := by
  unfold transferSenderHashMem wordAt0Mem
  rw [write32_read_above _ _ 0 32 (by rw [toByteArray_size])
    (by rw [transferSenderKeyMem_size dst owner]; omega)
    (by omega)
    (by rw [transferSenderKeyMem_size dst owner]; omega)]
  exact transferSenderKeyMem_read32 dst owner

theorem transferSenderHashMem_read64 (dst owner : UInt256) :
    (transferSenderHashMem dst owner).readWithPadding 64 32 = UInt256.toByteArray dst := by
  unfold transferSenderHashMem wordAt0Mem
  rw [write32_read_above _ _ 0 64 (by rw [toByteArray_size])
    (by rw [transferSenderKeyMem_size dst owner]; omega)
    (by omega)
    (by rw [transferSenderKeyMem_size dst owner])]
  unfold transferSenderKeyMem wordAt32Mem
  rw [write32_read_above _ _ 32 64 (by rw [toByteArray_size])
    (by rw [transferToArgMem_size dst]; omega)
    (by omega)
    (by rw [transferToArgMem_size dst])]
  exact transferToArgMem_read64 dst

theorem transferSenderKeyMemAgain_read64 (dst owner : UInt256) :
    (transferSenderKeyMemAgain dst owner).readWithPadding 64 32 = UInt256.toByteArray dst := by
  unfold transferSenderKeyMemAgain wordAt32Mem
  rw [write32_read_above _ _ 32 64 (by rw [toByteArray_size])
    (by rw [transferSenderHashMem_size dst owner]; omega)
    (by omega)
    (by rw [transferSenderHashMem_size dst owner])]
  exact transferSenderHashMem_read64 dst owner

theorem transferSenderHashMemAgain_read0 (dst owner : UInt256) :
    (transferSenderHashMemAgain dst owner).readWithPadding 0 32 =
      UInt256.toByteArray (⟨0⟩ : UInt256) := by
  unfold transferSenderHashMemAgain
  exact wordAt0Mem_read0 ⟨0⟩ (transferSenderKeyMemAgain dst owner)

theorem transferSenderHashMemAgain_read32 (dst owner : UInt256) :
    (transferSenderHashMemAgain dst owner).readWithPadding 32 32 = UInt256.toByteArray owner := by
  unfold transferSenderHashMemAgain wordAt0Mem
  rw [write32_read_above _ _ 0 32 (by rw [toByteArray_size])
    (by rw [transferSenderKeyMemAgain_size dst owner]; omega)
    (by omega)
    (by rw [transferSenderKeyMemAgain_size dst owner]; omega)]
  unfold transferSenderKeyMemAgain wordAt32Mem
  rw [write32_read_back _ _ _ (by rw [toByteArray_size])
    (by rw [transferSenderHashMem_size dst owner]; omega)]
  apply ByteArray.ext
  rw [ByteArray.data_extract]
  exact Array.extract_eq_self_of_le (by
    change (UInt256.toByteArray owner).size ≤ 32
    rw [toByteArray_size])

theorem transferSenderHashMemAgain_read64 (dst owner : UInt256) :
    (transferSenderHashMemAgain dst owner).readWithPadding 64 32 = UInt256.toByteArray dst := by
  unfold transferSenderHashMemAgain wordAt0Mem
  rw [write32_read_above _ _ 0 64 (by rw [toByteArray_size])
    (by rw [transferSenderKeyMemAgain_size dst owner]; omega)
    (by omega)
    (by rw [transferSenderKeyMemAgain_size dst owner])]
  exact transferSenderKeyMemAgain_read64 dst owner

theorem transferSenderHashMem_read0_64 (dst owner : UInt256) :
    (transferSenderHashMem dst owner).readWithPadding 0 64 =
      UInt256.toByteArray (⟨0⟩ : UInt256) ++ UInt256.toByteArray owner := by
  rw [readWithPadding_eq_extract' _ 0 64 (by norm_num) (by norm_num)
      (by rw [transferSenderHashMem_size dst owner]; omega)]
  have hleft :
      (transferSenderHashMem dst owner).extract 0 32 =
        UInt256.toByteArray (⟨0⟩ : UInt256) := by
    rw [← readWithPadding_eq_extract _ 0
        (by rw [transferSenderHashMem_size dst owner]; omega),
      transferSenderHashMem_read0 dst owner]
  have hright :
      (transferSenderHashMem dst owner).extract 32 64 = UInt256.toByteArray owner := by
    rw [← readWithPadding_eq_extract _ 32
        (by rw [transferSenderHashMem_size dst owner]; omega),
      transferSenderHashMem_read32 dst owner]
  rw [show (transferSenderHashMem dst owner).extract 0 64 =
      (transferSenderHashMem dst owner).extract 0 32 ++
        (transferSenderHashMem dst owner).extract 32 64 by
      rw [ByteArray.extract_append_extract]
      norm_num]
  rw [hleft, hright]

theorem transferSenderHashMemAgain_read0_64 (dst owner : UInt256) :
    (transferSenderHashMemAgain dst owner).readWithPadding 0 64 =
      UInt256.toByteArray (⟨0⟩ : UInt256) ++ UInt256.toByteArray owner := by
  rw [readWithPadding_eq_extract' _ 0 64 (by norm_num) (by norm_num)
      (by rw [transferSenderHashMemAgain_size dst owner]; omega)]
  have hleft :
      (transferSenderHashMemAgain dst owner).extract 0 32 =
        UInt256.toByteArray (⟨0⟩ : UInt256) := by
    rw [← readWithPadding_eq_extract _ 0
        (by rw [transferSenderHashMemAgain_size dst owner]; omega),
      transferSenderHashMemAgain_read0 dst owner]
  have hright :
      (transferSenderHashMemAgain dst owner).extract 32 64 = UInt256.toByteArray owner := by
    rw [← readWithPadding_eq_extract _ 32
        (by rw [transferSenderHashMemAgain_size dst owner]; omega),
      transferSenderHashMemAgain_read32 dst owner]
  rw [show (transferSenderHashMemAgain dst owner).extract 0 64 =
      (transferSenderHashMemAgain dst owner).extract 0 32 ++
        (transferSenderHashMemAgain dst owner).extract 32 64 by
      rw [ByteArray.extract_append_extract]
      norm_num]
  rw [hleft, hright]

theorem transferSenderKeccakSlot (I : ExecutionEnv) :
    UInt256.ofNat (fromByteArrayBigEndian
        (KEC ((transferSenderHashMem (transferToWord I) (approveOwnerWord I))
          |>.readWithPadding 0 64)))
      = transferSenderSlotI I := by
  rw [transferSenderHashMem_read0_64]
  unfold transferSenderSlotI erc20BalanceOfSlot vyperMappingSlot
  rw [keyValueToWord_address]
  unfold approveOwnerWord
  exact keccakSlot_eq _

theorem transferSenderKeccakSlotAgain (I : ExecutionEnv) :
    UInt256.ofNat (fromByteArrayBigEndian
        (KEC ((transferSenderHashMemAgain (transferToWord I) (approveOwnerWord I))
          |>.readWithPadding 0 64)))
      = transferSenderSlotI I := by
  rw [transferSenderHashMemAgain_read0_64]
  unfold transferSenderSlotI erc20BalanceOfSlot vyperMappingSlot
  rw [keyValueToWord_address]
  unfold approveOwnerWord
  exact keccakSlot_eq _

theorem transferToKeyMem_read32 (dst owner : UInt256) :
    (transferToKeyMem dst owner).readWithPadding 32 32 = UInt256.toByteArray dst := by
  unfold transferToKeyMem wordAt32Mem
  rw [write32_read_back _ _ _ (by rw [toByteArray_size])
    (by rw [transferSenderHashMemAgain_size dst owner]; omega)]
  apply ByteArray.ext
  rw [ByteArray.data_extract]
  exact Array.extract_eq_self_of_le (by
    change (UInt256.toByteArray dst).size ≤ 32
    rw [toByteArray_size])

theorem transferToHashMem_read0 (dst owner : UInt256) :
    (transferToHashMem dst owner).readWithPadding 0 32 =
      UInt256.toByteArray (⟨0⟩ : UInt256) := by
  unfold transferToHashMem
  exact wordAt0Mem_read0 ⟨0⟩ (transferToKeyMem dst owner)

theorem transferToHashMem_read32 (dst owner : UInt256) :
    (transferToHashMem dst owner).readWithPadding 32 32 = UInt256.toByteArray dst := by
  unfold transferToHashMem wordAt0Mem
  rw [write32_read_above _ _ 0 32 (by rw [toByteArray_size])
    (by rw [transferToKeyMem_size dst owner]; omega)
    (by omega)
    (by rw [transferToKeyMem_size dst owner]; omega)]
  exact transferToKeyMem_read32 dst owner

theorem transferToHashMem_read64 (dst owner : UInt256) :
    (transferToHashMem dst owner).readWithPadding 64 32 = UInt256.toByteArray dst := by
  unfold transferToHashMem wordAt0Mem
  rw [write32_read_above _ _ 0 64 (by rw [toByteArray_size])
    (by rw [transferToKeyMem_size dst owner]; omega)
    (by omega)
    (by rw [transferToKeyMem_size dst owner])]
  unfold transferToKeyMem wordAt32Mem
  rw [write32_read_above _ _ 32 64 (by rw [toByteArray_size])
    (by rw [transferSenderHashMemAgain_size dst owner]; omega)
    (by omega)
    (by rw [transferSenderHashMemAgain_size dst owner])]
  exact transferSenderHashMemAgain_read64 dst owner

theorem transferToHashMem_read0_64 (dst owner : UInt256) :
    (transferToHashMem dst owner).readWithPadding 0 64 =
      UInt256.toByteArray (⟨0⟩ : UInt256) ++ UInt256.toByteArray dst := by
  rw [readWithPadding_eq_extract' _ 0 64 (by norm_num) (by norm_num)
      (by rw [transferToHashMem_size dst owner]; omega)]
  have hleft :
      (transferToHashMem dst owner).extract 0 32 =
        UInt256.toByteArray (⟨0⟩ : UInt256) := by
    rw [← readWithPadding_eq_extract _ 0
        (by rw [transferToHashMem_size dst owner]; omega),
      transferToHashMem_read0 dst owner]
  have hright :
      (transferToHashMem dst owner).extract 32 64 = UInt256.toByteArray dst := by
    rw [← readWithPadding_eq_extract _ 32
        (by rw [transferToHashMem_size dst owner]; omega),
      transferToHashMem_read32 dst owner]
  rw [show (transferToHashMem dst owner).extract 0 64 =
      (transferToHashMem dst owner).extract 0 32 ++
        (transferToHashMem dst owner).extract 32 64 by
      rw [ByteArray.extract_append_extract]
      norm_num]
  rw [hleft, hright]

theorem transferToKeccakSlot (I : ExecutionEnv)
    (hcanonTo : (transferToWord I).toNat < EVM.addressModulus) :
    UInt256.ofNat (fromByteArrayBigEndian
        (KEC ((transferToHashMem (transferToWord I) (approveOwnerWord I))
          |>.readWithPadding 0 64)))
      = transferToSlot I := by
  rw [transferToHashMem_read0_64]
  unfold transferToSlot erc20BalanceOfSlot vyperMappingSlot
  rw [keyValueToWord_address_of_canonical _ hcanonTo]
  exact keccakSlot_eq _

theorem transferLogMem_read96 (dst owner val : UInt256) :
    (transferLogMem dst owner val).readWithPadding 96 32 = UInt256.toByteArray val := by
  unfold transferLogMem
  exact toByteArray_write_read_back_of_gap val (transferToHashMem dst owner) 96
    (by rw [transferToHashMem_size]; exact lt_usize 0 (by norm_num))

theorem transferReturnMem_read96 (dst owner val : UInt256) :
    (transferReturnMem dst owner val).readWithPadding 96 32 =
      UInt256.toByteArray (⟨1⟩ : UInt256) := by
  unfold transferReturnMem
  rw [write32_read_back _ _ _ (by rw [toByteArray_size])
    (by rw [transferLogMem_size dst owner val]; omega)]
  apply ByteArray.ext
  rw [ByteArray.data_extract]
  exact Array.extract_eq_self_of_le (by
    change (UInt256.toByteArray (⟨1⟩ : UInt256)).size ≤ 32
    rw [toByteArray_size])

theorem transferDispatchMem_mload0 :
    (if (⟨0⟩ : UInt256).toNat ≥ transferDispatchMem.size
      then ⟨0⟩
      else UInt256.ofNat
        (fromByteArrayBigEndian (transferDispatchMem.readWithPadding (⟨0⟩ : UInt256).toNat 32)))
      = (⟨24⟩ : UInt256) := by
  native_decide

def transferSenderBalanceRaw (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  Option.option (⟨0⟩ : UInt256)
    (fun ac => ac.storage.getD (transferSenderSlotI I) ⟨0⟩)
    (σ.get? I.codeOwner)

def transferToBalanceRawAfterDebit (σ : AccountMap) (I : ExecutionEnv) (debit : UInt256) :
    UInt256 :=
  Option.option (⟨0⟩ : UInt256)
    (fun ac => ac.storage.getD (transferToSlot I) ⟨0⟩)
    ((sstoreAccountMap I.codeOwner σ (transferSenderSlotI I) debit).get? I.codeOwner)

theorem transferSenderBalanceRaw_eq (σ : AccountMap) (I : ExecutionEnv) :
    transferSenderBalanceRaw σ I = transferFromBalanceWord σ I := rfl

theorem transferToBalanceRawAfterDebit_eq (σ : AccountMap) (I : ExecutionEnv) :
    transferToBalanceRawAfterDebit σ I (transferDebitWord σ I) = transferToBalanceWord σ I := rfl

macro "vyper_erc20_transfer_decode" : tactic =>
  `(tactic| native_decide)

theorem transferRevertStub {σ σ₀ A I} {g : Sat256}
    {pc stk mem aw rdata acc k C}
    (hreach : RD vyperERC20Bytecode I g (initState σ σ₀ g A I) pc
      stk mem aw rdata acc k C)
    (hpc : pc = ⟨801⟩)
    (hov : stk.length + 2 ≤ 1024) :
    RDrev vyperERC20Bytecode g (initState σ σ₀ g A I) := by
  subst pc
  have rd804 := evm_run hreach with [
    jumpdest,
    push0,
    dup1]
  exact rd804.rev 0 (by vyper_erc20_transfer_decode)
    (by simp [M, MachineState.M, u256_ofNat_toNat]) (by omega)


theorem erc20X_transferAfterBalanceGuard {σ σ₀ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hsz68 : 68 ≤ I.calldata.size)
    (hsize : I.calldata.size < UInt256.size)
    (hcanonTo : (transferToWord I).toNat < EVM.addressModulus)
    (henough : (transferValueWord I).toNat ≤
      (transferFromBalanceWord σ I).toNat)
    (hreach : ∃ k C, RD vyperERC20Bytecode I g (initState σ σ₀ g A I) ⟨24⟩
      [transferSelectorWord] transferDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    ∃ k C, RD vyperERC20Bytecode I g (initState σ σ₀ g A I) ⟨80⟩
      [transferSelectorWord]
      (transferSenderHashMem (transferToWord I) (approveOwnerWord I))
      (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨k, C, rd24⟩ := hreach
  let evm0 := initState σ σ₀ g A I
  have hslotFrom := transferSenderKeccakSlot I
  have hsizeGuard := calldataSizeGuard68 (n := I.calldata.size) hsz68 hsize
  have hcanonToGuard : UInt256.shiftRight (transferToWord I) ⟨160⟩ = ⟨0⟩ :=
    u256_shiftRight160_zero_of_lt (transferToWord I) hcanonTo
  have hbalanceGuard :
      UInt256.lt (transferFromBalanceWord σ I) (transferValueWord I) = ⟨0⟩ := by
    exact ult_zero (by simpa [evm0] using henough)
  have hbalanceGuardRaw :
      UInt256.lt
        (Option.option (⟨0⟩ : UInt256)
          (fun ac => ac.storage.getD (transferSenderSlotI I) ⟨0⟩)
          (σ.get? I.codeOwner))
        (transferValueWord I) = ⟨0⟩ := by
    exact hbalanceGuard
  have rdBeforeSenderLoad := evm_run rd24 with [
    jumpdest,
    raw push4 transferSelectorWord (by vyper_erc20_transfer_decode) (by evm_ov),
    dup2, xor, push2 ⟨797⟩, jumpiNT (by native_decide),
    push1 ⟨68⟩, calldatasize, lt, callvalue, or, push2 ⟨801⟩,
    jumpiNT (by rw [hsizeGuard, hwv]; decide),
    push1 ⟨4⟩, calldataload, dup1, push1 ⟨160⟩, shr, push2 ⟨801⟩,
    jumpiNT (by simpa [transferToWord, calldataWord] using hcanonToGuard),
    push1 ⟨64⟩,
    raw mstore 6 (transferToArgMem (transferToWord I)) (UInt256.ofNat 3)
      (by vyper_erc20_transfer_decode) mem_cost rfl (by decide) (by evm_ov),
    push1 ⟨36⟩, calldataload,
    push0, caller, push1 ⟨32⟩,
    raw mstore 0 (transferSenderKeyMem (transferToWord I) (approveOwnerWord I))
      (UInt256.ofNat 3)
      (by vyper_erc20_transfer_decode) mem_cost rfl (by decide) (by evm_ov),
    push0,
    raw mstore 0 (transferSenderHashMem (transferToWord I) (approveOwnerWord I))
      (UInt256.ofNat 3)
      (by vyper_erc20_transfer_decode) mem_cost rfl (by decide) (by evm_ov),
    push1 ⟨64⟩, push0,
    raw keccak256 0 (transferSenderSlotI I)
      (UInt256.ofNat 3)
      (by vyper_erc20_transfer_decode) mem_cost hslotFrom (by decide) (by evm_ov)]
  obtain ⟨k1, C1, rdAfterSenderLoad⟩ := rdBeforeSenderLoad.sload
    (by vyper_erc20_transfer_decode) (by evm_ov)
  have rdAfterBalanceGuard := evm_run rdAfterSenderLoad with [
    lt, push2 ⟨801⟩,
    jumpiNT (by simpa [transferValueWord] using hbalanceGuardRaw)]
  exact ⟨_, _, by simpa [evm0] using rdAfterBalanceGuard⟩

theorem erc20X_transferBeforeSecondSenderLoad {σ σ₀ A I} {g : Sat256}
    (hreach : ∃ k C, RD vyperERC20Bytecode I g (initState σ σ₀ g A I) ⟨80⟩
      [transferSelectorWord]
      (transferSenderHashMem (transferToWord I) (approveOwnerWord I))
      (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD vyperERC20Bytecode I g (initState σ σ₀ g A I) ⟨92⟩
      [transferSenderSlotI I, transferSenderSlotI I, transferSelectorWord]
      (transferSenderHashMemAgain (transferToWord I) (approveOwnerWord I))
      (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨k, C, rd80⟩ := hreach
  have hslotFrom := transferSenderKeccakSlotAgain I
  have rdBeforeSenderStore := evm_run rd80 with [
    push0, caller, push1 ⟨32⟩,
    raw mstore 0 (transferSenderKeyMemAgain (transferToWord I) (approveOwnerWord I))
      (UInt256.ofNat 3)
      (by vyper_erc20_transfer_decode) mem_cost
      (by unfold transferSenderKeyMemAgain wordAt32Mem approveOwnerWord; rfl)
      (by decide) (by evm_ov),
    push0,
    raw mstore 0 (transferSenderHashMemAgain (transferToWord I) (approveOwnerWord I))
      (UInt256.ofNat 3)
      (by vyper_erc20_transfer_decode) mem_cost
      (by unfold transferSenderHashMemAgain wordAt0Mem; rfl)
      (by decide) (by evm_ov),
    push1 ⟨64⟩, push0,
    raw keccak256 0 (transferSenderSlotI I)
      (UInt256.ofNat 3)
      (by vyper_erc20_transfer_decode) mem_cost hslotFrom (by decide) (by evm_ov),
    dup1]
  exact ⟨_, _, rdBeforeSenderStore⟩

theorem erc20X_transferAfterSecondSenderLoad {σ σ₀ A I} {g : Sat256}
    (hreach : ∃ k C, RD vyperERC20Bytecode I g (initState σ σ₀ g A I) ⟨92⟩
      [transferSenderSlotI I, transferSenderSlotI I, transferSelectorWord]
      (transferSenderHashMemAgain (transferToWord I) (approveOwnerWord I))
      (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD vyperERC20Bytecode I g (initState σ σ₀ g A I) ⟨93⟩
      [transferSenderBalanceRaw σ I, transferSenderSlotI I, transferSelectorWord]
      (transferSenderHashMemAgain (transferToWord I) (approveOwnerWord I))
      (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨k, C, rd92⟩ := hreach
  obtain ⟨k1, C1, rdAfterSenderLoad⟩ := rd92.sload
    (by vyper_erc20_transfer_decode) (by evm_ov)
  exact ⟨_, _, by simpa [transferSenderBalanceRaw] using rdAfterSenderLoad⟩

theorem erc20X_transferBeforeSenderStore {σ σ₀ A I} {g : Sat256}
    (henough : (transferValueWord I).toNat ≤
      (transferFromBalanceWord σ I).toNat)
    (hreach : ∃ k C, RD vyperERC20Bytecode I g (initState σ σ₀ g A I) ⟨93⟩
      [transferSenderBalanceRaw σ I, transferSenderSlotI I, transferSelectorWord]
      (transferSenderHashMemAgain (transferToWord I) (approveOwnerWord I))
      (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD vyperERC20Bytecode I g (initState σ σ₀ g A I) ⟨111⟩
      [transferSenderSlotI I,
        transferDebitWord σ I,
        transferSenderSlotI I, transferSelectorWord]
      (transferSenderHashMemAgain (transferToWord I) (approveOwnerWord I))
      (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨k, C, rd93⟩ := hreach
  let evm0 := initState σ σ₀ g A I
  have hsenderLoadRaw :
      transferSenderBalanceRaw σ I = transferFromBalanceWord σ I := by
    simpa [evm0] using
      (transferSenderBalanceRaw_eq σ I)
  have hsenderEnoughRaw :
      (transferValueWord I).toNat ≤ (transferSenderBalanceRaw σ I).toNat := by
    rw [hsenderLoadRaw]
    simpa [evm0] using henough
  have hdebitNat :
      (transferDebitWord σ I).toNat =
        (transferFromBalanceWord σ I).toNat - (transferValueWord I).toNat := by
    unfold transferDebitWord
    exact ulit_toNat' _ (lt_of_le_of_lt (Nat.sub_le _ _) (transferFromBalanceWord σ I).val.isLt)
  have hdebitWordRaw :
      UInt256.sub (transferSenderBalanceRaw σ I) (transferValueWord I) =
        transferDebitWord σ I := by
    apply u256_inj
    rw [usub_toNat hsenderEnoughRaw, hsenderLoadRaw, hdebitNat]
  have hdebitGuardRaw :
      UInt256.gt
          (UInt256.sub (transferSenderBalanceRaw σ I) (transferValueWord I))
          (transferSenderBalanceRaw σ I) = ⟨0⟩ := by
    exact ugt_zero (by
      rw [usub_toNat hsenderEnoughRaw]
      exact Nat.sub_le _ _)
  have rdBeforeSenderStore := evm_run rd93 with [
    push1 ⟨36⟩, calldataload,
    dup1, dup3, sub, dup3, dup2, gt, push2 ⟨801⟩,
    jumpiNT (by simpa [transferValueWord] using hdebitGuardRaw),
    swap1, pop, swap1, pop, dup2]
  have hdebitWordRaw' :
      UInt256.sub (transferSenderBalanceRaw σ I)
          (uInt256OfByteArray (I.calldata.readBytes (⟨36⟩ : UInt256).toNat 32)) =
        transferDebitWord σ I := by
    simpa [transferValueWord] using hdebitWordRaw
  have hpc111 :
      (⟨93⟩ : UInt256) + UInt256.ofNat 2 + ⟨1⟩ + ⟨1⟩ + ⟨1⟩ + ⟨1⟩ + ⟨1⟩ +
                  ⟨1⟩ + ⟨1⟩ + UInt256.ofNat 3 + ⟨1⟩ + ⟨1⟩ + ⟨1⟩ + ⟨1⟩ +
                ⟨1⟩ + ⟨1⟩ =
        (⟨111⟩ : UInt256) := by
    native_decide
  exact ⟨_, _, by simpa [evm0, hdebitWordRaw', hpc111] using rdBeforeSenderStore⟩

theorem erc20X_transferAfterSenderStore {σ σ₀ A I} {g : Sat256}
    (hreach : ∃ k C, RD vyperERC20Bytecode I g (initState σ σ₀ g A I) ⟨111⟩
      [transferSenderSlotI I,
        transferDebitWord σ I,
        transferSenderSlotI I, transferSelectorWord]
      (transferSenderHashMemAgain (transferToWord I) (approveOwnerWord I))
      (UInt256.ofNat 3) ByteArray.empty σ k C) :
    (I.perm = true ∧ ∃ k C, RD vyperERC20Bytecode I g (initState σ σ₀ g A I) ⟨113⟩
      [transferSelectorWord]
      (transferSenderHashMemAgain (transferToWord I) (approveOwnerWord I))
      (UInt256.ofNat 3) ByteArray.empty
      (sstoreAccountMap I.codeOwner σ (transferSenderSlotI I)
        (transferDebitWord σ I)) k C)
    ∨ (I.perm = false ∧ RDstatic vyperERC20Bytecode g (initState σ σ₀ g A I)) := by
  obtain ⟨k, C, rd111⟩ := hreach
  by_cases hp : I.perm = true
  · obtain ⟨k1, C1, rdAfterStore⟩ :=
      rd111.sstore hp (by vyper_erc20_transfer_decode) (by evm_ov)
    exact Or.inl ⟨hp, _, _, evm_run rdAfterStore with [pop]⟩
  · have hpf : I.perm = false := by simpa using hp
    exact Or.inr ⟨hpf, rd111.sstoreStatic hpf (by vyper_erc20_transfer_decode) (by evm_ov)⟩

theorem erc20X_transferBeforeToLoad {σ σ₀ A I} {g : Sat256}
    (hcanonTo : (transferToWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD vyperERC20Bytecode I g (initState σ σ₀ g A I) ⟨113⟩
      [transferSelectorWord]
      (transferSenderHashMemAgain (transferToWord I) (approveOwnerWord I))
      (UInt256.ofNat 3) ByteArray.empty
      (sstoreAccountMap I.codeOwner σ (transferSenderSlotI I)
        (transferDebitWord σ I)) k C) :
    ∃ k C, RD vyperERC20Bytecode I g (initState σ σ₀ g A I) ⟨127⟩
      [transferToSlot I, transferToSlot I, transferSelectorWord]
      (transferToHashMem (transferToWord I) (approveOwnerWord I))
      (UInt256.ofNat 3) ByteArray.empty
      (sstoreAccountMap I.codeOwner σ (transferSenderSlotI I)
        (transferDebitWord σ I)) k C := by
  obtain ⟨k, C, rd113⟩ := hreach
  have hslotTo := transferToKeccakSlot I hcanonTo
  have rdBeforeToLoad := evm_run rd113 with [
    push0, push1 ⟨64⟩,
    raw mload 0 (transferToWord I) (UInt256.ofNat 3)
      (by vyper_erc20_transfer_decode) mem_cost
      (by
        exact mloadWordValue_of_readWithPadding
          (mem := transferSenderHashMemAgain (transferToWord I) (approveOwnerWord I)) (off := ⟨64⟩) (v := transferToWord I)
          (by rw [transferSenderHashMemAgain_size]; decide)
          (transferSenderHashMemAgain_read64 (transferToWord I) (approveOwnerWord I)))
      (by decide) (by evm_ov),
    push1 ⟨32⟩,
    raw mstore 0 (transferToKeyMem (transferToWord I) (approveOwnerWord I))
      (UInt256.ofNat 3)
      (by vyper_erc20_transfer_decode) mem_cost
      (by unfold transferToKeyMem wordAt32Mem; rfl)
      (by decide) (by evm_ov),
    push0,
    raw mstore 0 (transferToHashMem (transferToWord I) (approveOwnerWord I))
      (UInt256.ofNat 3)
      (by vyper_erc20_transfer_decode) mem_cost
      (by unfold transferToHashMem wordAt0Mem; rfl)
      (by decide) (by evm_ov),
    push1 ⟨64⟩, push0,
    raw keccak256 0 (transferToSlot I)
      (UInt256.ofNat 3)
      (by vyper_erc20_transfer_decode) mem_cost hslotTo (by decide) (by evm_ov),
    dup1]
  exact ⟨_, _, rdBeforeToLoad⟩

theorem erc20X_transferAfterToLoad {σ σ₀ A I} {g : Sat256}
    (hreach : ∃ k C, RD vyperERC20Bytecode I g (initState σ σ₀ g A I) ⟨127⟩
      [transferToSlot I, transferToSlot I, transferSelectorWord]
      (transferToHashMem (transferToWord I) (approveOwnerWord I))
      (UInt256.ofNat 3) ByteArray.empty
      (sstoreAccountMap I.codeOwner σ (transferSenderSlotI I)
        (transferDebitWord σ I)) k C) :
    ∃ k C, RD vyperERC20Bytecode I g (initState σ σ₀ g A I) ⟨128⟩
      [transferToBalanceRawAfterDebit σ I
        (transferDebitWord σ I),
        transferToSlot I, transferSelectorWord]
      (transferToHashMem (transferToWord I) (approveOwnerWord I))
      (UInt256.ofNat 3) ByteArray.empty
      (sstoreAccountMap I.codeOwner σ (transferSenderSlotI I)
        (transferDebitWord σ I)) k C := by
  obtain ⟨k, C, rd127⟩ := hreach
  obtain ⟨k1, C1, rdAfterToLoad⟩ := rd127.sload
    (by vyper_erc20_transfer_decode) (by evm_ov)
  exact ⟨_, _, by simpa [transferToBalanceRawAfterDebit] using rdAfterToLoad⟩

theorem erc20X_transferBeforeToStore {σ σ₀ A I} {g : Sat256}
    (hfit : transferNewToNat σ I < UInt256.size)
    (hreach : ∃ k C, RD vyperERC20Bytecode I g (initState σ σ₀ g A I) ⟨128⟩
      [transferToBalanceRawAfterDebit σ I
        (transferDebitWord σ I),
        transferToSlot I, transferSelectorWord]
      (transferToHashMem (transferToWord I) (approveOwnerWord I))
      (UInt256.ofNat 3) ByteArray.empty
      (sstoreAccountMap I.codeOwner σ (transferSenderSlotI I)
        (transferDebitWord σ I)) k C) :
    ∃ k C, RD vyperERC20Bytecode I g (initState σ σ₀ g A I) ⟨146⟩
      [transferToSlot I,
        transferNewToWord σ I,
        transferToSlot I, transferSelectorWord]
      (transferToHashMem (transferToWord I) (approveOwnerWord I))
      (UInt256.ofNat 3) ByteArray.empty
      (sstoreAccountMap I.codeOwner σ (transferSenderSlotI I)
        (transferDebitWord σ I)) k C := by
  obtain ⟨k, C, rd128⟩ := hreach
  let evm0 := initState σ σ₀ g A I
  let debit := transferDebitWord σ I
  have htoLoadRaw :
      transferToBalanceRawAfterDebit σ I debit = transferToBalanceWord σ I := by
    simpa [evm0, debit] using
      (transferToBalanceRawAfterDebit_eq σ I)
  have hnewRaw :
      transferToBalanceRawAfterDebit σ I debit + transferValueWord I =
        transferNewToWord σ I := by
    apply u256_inj
    rw [uadd_toNat, Nat.mod_eq_of_lt (by
      rw [htoLoadRaw]
      simpa [evm0, transferNewToNat] using hfit)]
    rw [transferNewToWord_toNat σ I hfit, transferNewToNat, htoLoadRaw]
  have hcreditGuardRaw :
      UInt256.lt
          (transferToBalanceRawAfterDebit σ I debit + transferValueWord I)
          (transferToBalanceRawAfterDebit σ I debit) = ⟨0⟩ := by
    exact ult_zero (by
      rw [uadd_toNat, Nat.mod_eq_of_lt (by
        rw [htoLoadRaw]
        simpa [evm0, transferNewToNat] using hfit), htoLoadRaw]
      rw [transferNewToNat] at hfit
      exact Nat.le_add_right _ _)
  have rdBeforeToStore := evm_run rd128 with [
    push1 ⟨36⟩, calldataload,
    dup1, dup3, add, dup3, dup2, lt, push2 ⟨801⟩,
    jumpiNT (by simpa [transferValueWord] using hcreditGuardRaw),
    swap1, pop, swap1, pop, dup2]
  have hnewRaw' :
      transferToBalanceRawAfterDebit σ I debit +
          uInt256OfByteArray (I.calldata.readBytes (⟨36⟩ : UInt256).toNat 32) =
        transferNewToWord σ I := by
    simpa [transferValueWord] using hnewRaw
  have hpc146 :
      (⟨128⟩ : UInt256) + UInt256.ofNat 2 + ⟨1⟩ + ⟨1⟩ + ⟨1⟩ + ⟨1⟩ + ⟨1⟩ +
                  ⟨1⟩ + ⟨1⟩ + UInt256.ofNat 3 + ⟨1⟩ + ⟨1⟩ + ⟨1⟩ + ⟨1⟩ +
                ⟨1⟩ + ⟨1⟩ =
        (⟨146⟩ : UInt256) := by
    native_decide
  exact ⟨_, _, by simpa [evm0, debit, hnewRaw', hpc146] using rdBeforeToStore⟩

theorem erc20X_transferAfterToStore {σ σ₀ A I} {g : Sat256}
    (hperm : I.perm = true)
    (hreach : ∃ k C, RD vyperERC20Bytecode I g (initState σ σ₀ g A I) ⟨146⟩
      [transferToSlot I,
        transferNewToWord σ I,
        transferToSlot I, transferSelectorWord]
      (transferToHashMem (transferToWord I) (approveOwnerWord I))
      (UInt256.ofNat 3) ByteArray.empty
      (sstoreAccountMap I.codeOwner σ (transferSenderSlotI I)
        (transferDebitWord σ I)) k C) :
    ∃ k C, RD vyperERC20Bytecode I g (initState σ σ₀ g A I) ⟨148⟩
      [transferSelectorWord]
      (transferToHashMem (transferToWord I) (approveOwnerWord I))
      (UInt256.ofNat 3) ByteArray.empty
      (sstoreAccountMap I.codeOwner
        (sstoreAccountMap I.codeOwner σ (transferSenderSlotI I)
          (transferDebitWord σ I))
        (transferToSlot I) (transferNewToWord σ I)) k C := by
  obtain ⟨k, C, rd146⟩ := hreach
  obtain ⟨k1, C1, rdAfterStore⟩ :=
    rd146.sstore hperm (by vyper_erc20_transfer_decode) (by evm_ov)
  exact ⟨_, _, evm_run rdAfterStore with [pop]⟩

theorem erc20X_transferBeforeLog {σ σ₀ A I} {g : Sat256}
    (hreach : ∃ k C, RD vyperERC20Bytecode I g (initState σ σ₀ g A I) ⟨148⟩
      [transferSelectorWord]
      (transferToHashMem (transferToWord I) (approveOwnerWord I))
      (UInt256.ofNat 3) ByteArray.empty
      (sstoreAccountMap I.codeOwner
        (sstoreAccountMap I.codeOwner σ (transferSenderSlotI I)
          (transferDebitWord σ I))
        (transferToSlot I) (transferNewToWord σ I)) k C) :
    ∃ k C, RD vyperERC20Bytecode I g (initState σ σ₀ g A I) ⟨195⟩
      [⟨96⟩, ⟨32⟩, transferEventTopic, approveOwnerWord I, transferToWord I,
        transferSelectorWord]
      (transferLogMem (transferToWord I) (approveOwnerWord I) (transferValueWord I))
      (UInt256.ofNat 4) ByteArray.empty
      (sstoreAccountMap I.codeOwner
        (sstoreAccountMap I.codeOwner σ (transferSenderSlotI I)
          (transferDebitWord σ I))
        (transferToSlot I) (transferNewToWord σ I)) k C := by
  obtain ⟨k, C, rd148⟩ := hreach
  have rdAfterTopic := (evm_run rd148 with [
    push1 ⟨64⟩,
    raw mload 0 (transferToWord I) (UInt256.ofNat 3)
      (by vyper_erc20_transfer_decode) mem_cost
      (by
        exact mloadWordValue_of_readWithPadding
          (mem := transferToHashMem (transferToWord I) (approveOwnerWord I)) (off := ⟨64⟩) (v := transferToWord I)
          (by rw [transferToHashMem_size]; decide)
          (transferToHashMem_read64 (transferToWord I) (approveOwnerWord I)))
      (by decide) (by evm_ov),
    caller]).pushConst transferEventTopic (width := 32) (op := .PUSH32)
      (by decide) (by vyper_erc20_transfer_decode) (by evm_ov)
  have rdBeforeLog := evm_run rdAfterTopic with [
    push1 ⟨36⟩, calldataload,
    push1 ⟨96⟩,
    raw mstore 3 (transferLogMem (transferToWord I) (approveOwnerWord I) (transferValueWord I))
      (UInt256.ofNat 4)
      (by vyper_erc20_transfer_decode) mem_cost rfl (by decide) (by evm_ov),
    push1 ⟨32⟩, push1 ⟨96⟩]
  have hpc195 :
      (⟨148⟩ : UInt256) + UInt256.ofNat 2 + ⟨1⟩ + ⟨1⟩ + UInt256.ofNat 33 +
                  UInt256.ofNat 2 + ⟨1⟩ + UInt256.ofNat 2 + ⟨1⟩ + UInt256.ofNat 2 +
                UInt256.ofNat 2 =
        (⟨195⟩ : UInt256) := by
    native_decide
  exact ⟨_, _, by simpa [approveOwnerWord, transferValueWord, hpc195] using rdBeforeLog⟩

theorem erc20X_transferAfterLog {σ σ₀ A I} {g : Sat256}
    (hperm : I.perm = true)
    (hreach : ∃ k C, RD vyperERC20Bytecode I g (initState σ σ₀ g A I) ⟨195⟩
      [⟨96⟩, ⟨32⟩, transferEventTopic, approveOwnerWord I, transferToWord I,
        transferSelectorWord]
      (transferLogMem (transferToWord I) (approveOwnerWord I) (transferValueWord I))
      (UInt256.ofNat 4) ByteArray.empty
      (sstoreAccountMap I.codeOwner
        (sstoreAccountMap I.codeOwner σ (transferSenderSlotI I)
          (transferDebitWord σ I))
        (transferToSlot I) (transferNewToWord σ I)) k C) :
    ∃ k C, RD vyperERC20Bytecode I g (initState σ σ₀ g A I) ⟨196⟩
      [transferSelectorWord]
      (transferLogMem (transferToWord I) (approveOwnerWord I) (transferValueWord I))
      (UInt256.ofNat 4) ByteArray.empty
      (sstoreAccountMap I.codeOwner
        (sstoreAccountMap I.codeOwner σ (transferSenderSlotI I)
          (transferDebitWord σ I))
        (transferToSlot I) (transferNewToWord σ I)) k C := by
  obtain ⟨k, C, rd195⟩ := hreach
  exact ⟨_, _, rd195.log3 0 (UInt256.ofNat 4)
    (by vyper_erc20_transfer_decode) hperm mem_cost (by decide) (by evm_ov)⟩

theorem erc20X_transferReturnFromAfterLog {σ σ₀ A I} {g : Sat256}
    (hreach : ∃ k C, RD vyperERC20Bytecode I g (initState σ σ₀ g A I) ⟨196⟩
      [transferSelectorWord]
      (transferLogMem (transferToWord I) (approveOwnerWord I) (transferValueWord I))
      (UInt256.ofNat 4) ByteArray.empty
      (sstoreAccountMap I.codeOwner
        (sstoreAccountMap I.codeOwner σ (transferSenderSlotI I)
          (transferDebitWord σ I))
        (transferToSlot I) (transferNewToWord σ I)) k C) :
    RDret vyperERC20Bytecode g (initState σ σ₀ g A I)
      (sstoreAccountMap I.codeOwner
        (sstoreAccountMap I.codeOwner σ (transferSenderSlotI I)
          (transferDebitWord σ I))
        (transferToSlot I) (transferNewToWord σ I))
      (UInt256.toByteArray (⟨1⟩ : UInt256)) := by
  obtain ⟨k, C, rd196⟩ := hreach
  have rdBeforeReturn := evm_run rd196 with [
    push1 ⟨1⟩, push1 ⟨96⟩,
    raw mstore 0 (transferReturnMem (transferToWord I) (approveOwnerWord I) (transferValueWord I))
      (UInt256.ofNat 4)
      (by vyper_erc20_transfer_decode) mem_cost rfl (by decide) (by evm_ov),
    push1 ⟨32⟩, push1 ⟨96⟩]
  exact rdBeforeReturn.ret 0 (UInt256.toByteArray (⟨1⟩ : UInt256))
    (by vyper_erc20_transfer_decode)
    mem_cost
    (transferReturnMem_read96 (transferToWord I) (approveOwnerWord I) (transferValueWord I))
    (by evm_ov)

theorem erc20X_transferFromEntry {σ σ₀ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hperm : I.perm = true)
    (hsz68 : 68 ≤ I.calldata.size)
    (hsize : I.calldata.size < UInt256.size)
    (hcanonTo : (transferToWord I).toNat < EVM.addressModulus)
    (henough : (transferValueWord I).toNat ≤
      (transferFromBalanceWord σ I).toNat)
    (hfit : transferNewToNat σ I < UInt256.size)
    (hreach : ∃ k C, RD vyperERC20Bytecode I g (initState σ σ₀ g A I) ⟨24⟩
      [transferSelectorWord] transferDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    RDret vyperERC20Bytecode g (initState σ σ₀ g A I)
      (sstoreAccountMap I.codeOwner
        (sstoreAccountMap I.codeOwner σ (transferSenderSlotI I)
          (transferDebitWord σ I))
        (transferToSlot I) (transferNewToWord σ I))
      (UInt256.toByteArray (⟨1⟩ : UInt256)) := by
  have h80 := erc20X_transferAfterBalanceGuard
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g)
    hwv hsz68 hsize hcanonTo henough hreach
  have h92 := erc20X_transferBeforeSecondSenderLoad
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g) h80
  have h93 := erc20X_transferAfterSecondSenderLoad
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g) h92
  have h111 := erc20X_transferBeforeSenderStore
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g)
    henough h93
  have h113 := permSplit_true hperm (erc20X_transferAfterSenderStore
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g) h111)
  have h127 := erc20X_transferBeforeToLoad
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g)
    hcanonTo h113
  have h128 := erc20X_transferAfterToLoad
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g) h127
  have h146 := erc20X_transferBeforeToStore
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g)
    hfit h128
  have h148 := erc20X_transferAfterToStore
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g)
    hperm h146
  have h195 := erc20X_transferBeforeLog
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g) h148
  have h196 := erc20X_transferAfterLog
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g)
    hperm h195
  exact erc20X_transferReturnFromAfterLog
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g) h196

/-- Static mode: the run halts at the sender-debit `SSTORE`. -/
theorem erc20X_transferStatic {σ σ₀ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hpf : I.perm = false)
    (hsz68 : 68 ≤ I.calldata.size)
    (hsize : I.calldata.size < UInt256.size)
    (hcanonTo : (transferToWord I).toNat < EVM.addressModulus)
    (henough : (transferValueWord I).toNat ≤
      (transferFromBalanceWord σ I).toNat)
    (hreach : ∃ k C, RD vyperERC20Bytecode I g (initState σ σ₀ g A I) ⟨24⟩
      [transferSelectorWord] transferDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    RDstatic vyperERC20Bytecode g (initState σ σ₀ g A I) := by
  have h80 := erc20X_transferAfterBalanceGuard
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g)
    hwv hsz68 hsize hcanonTo henough hreach
  have h92 := erc20X_transferBeforeSecondSenderLoad
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g) h80
  have h93 := erc20X_transferAfterSecondSenderLoad
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g) h92
  have h111 := erc20X_transferBeforeSenderStore
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g)
    henough h93
  exact permSplit_false hpf (erc20X_transferAfterSenderStore
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g) h111)

theorem erc20TransferX_shortarg {σ σ₀ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hsize : I.calldata.size < UInt256.size)
    (hshort : I.calldata.size < 68)
    (hreach : ∃ k C, RD vyperERC20Bytecode I g (initState σ σ₀ g A I) ⟨24⟩
      [transferSelectorWord] transferDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    RDrev vyperERC20Bytecode g (initState σ σ₀ g A I) := by
  obtain ⟨k, C, rd24⟩ := hreach
  have hsizeGuard := calldataSizeGuard68_short (n := I.calldata.size) hsize hshort
  have rd801 := evm_run rd24 with [
    jumpdest,
    raw push4 transferSelectorWord (by vyper_erc20_transfer_decode) (by evm_ov),
    dup2, xor, push2 ⟨797⟩, jumpiNT (by native_decide),
    push1 ⟨68⟩, calldatasize, lt, callvalue, or, push2 ⟨801⟩,
    jumpiT (by rw [hsizeGuard, hwv]; decide) (by vyper_erc20_transfer_decode)]
  exact transferRevertStub (σ := σ) (σ₀ := σ₀)
    (A := A) (g := g) rd801 rfl (by norm_num)

theorem erc20TransferX_noncanon_to {σ σ₀ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hsz68 : 68 ≤ I.calldata.size)
    (hsize : I.calldata.size < UInt256.size)
    (hnc : ¬ (transferToWord I).toNat < EVM.addressModulus)
    (hreach : ∃ k C, RD vyperERC20Bytecode I g (initState σ σ₀ g A I) ⟨24⟩
      [transferSelectorWord] transferDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    RDrev vyperERC20Bytecode g (initState σ σ₀ g A I) := by
  obtain ⟨k, C, rd24⟩ := hreach
  have hsizeGuard := calldataSizeGuard68 (n := I.calldata.size) hsz68 hsize
  have hcanonToGuard : UInt256.shiftRight (transferToWord I) ⟨160⟩ ≠ ⟨0⟩ := by
    intro hzero
    exact hnc (u256_lt_addressModulus_of_shiftRight160_zero (transferToWord I) hzero)
  have rd801 := evm_run rd24 with [
    jumpdest,
    raw push4 transferSelectorWord (by vyper_erc20_transfer_decode) (by evm_ov),
    dup2, xor, push2 ⟨797⟩, jumpiNT (by native_decide),
    push1 ⟨68⟩, calldatasize, lt, callvalue, or, push2 ⟨801⟩,
    jumpiNT (by rw [hsizeGuard, hwv]; decide),
    push1 ⟨4⟩, calldataload, dup1, push1 ⟨160⟩, shr, push2 ⟨801⟩,
    jumpiT (by
      simp [transferToWord, calldataWord]
      exact hcanonToGuard) (by vyper_erc20_transfer_decode)]
  exact transferRevertStub (σ := σ) (σ₀ := σ₀)
    (A := A) (g := g) rd801 rfl (by simp only [List.length_cons, List.length_nil]; omega)

theorem erc20TransferX_insufficient {σ σ₀ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hsz68 : 68 ≤ I.calldata.size)
    (hsize : I.calldata.size < UInt256.size)
    (hcanonTo : (transferToWord I).toNat < EVM.addressModulus)
    (hlt : (transferFromBalanceWord σ I).toNat <
      (transferValueWord I).toNat)
    (hreach : ∃ k C, RD vyperERC20Bytecode I g (initState σ σ₀ g A I) ⟨24⟩
      [transferSelectorWord] transferDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    RDrev vyperERC20Bytecode g (initState σ σ₀ g A I) := by
  obtain ⟨k, C, rd24⟩ := hreach
  let evm0 := initState σ σ₀ g A I
  have hslotFrom := transferSenderKeccakSlot I
  have hsizeGuard := calldataSizeGuard68 (n := I.calldata.size) hsz68 hsize
  have hcanonToGuard : UInt256.shiftRight (transferToWord I) ⟨160⟩ = ⟨0⟩ :=
    u256_shiftRight160_zero_of_lt (transferToWord I) hcanonTo
  have hbalanceGuard :
      UInt256.lt (transferFromBalanceWord σ I) (transferValueWord I) = ⟨1⟩ := by
    exact ult_one (by simpa [evm0] using hlt)
  have hbalanceGuardRaw :
      UInt256.lt
        (Option.option (⟨0⟩ : UInt256)
          (fun ac => ac.storage.getD (transferSenderSlotI I) ⟨0⟩)
          (σ.get? I.codeOwner))
        (transferValueWord I) = ⟨1⟩ := by
    exact hbalanceGuard
  have rdBeforeSenderLoad := evm_run rd24 with [
    jumpdest,
    raw push4 transferSelectorWord (by vyper_erc20_transfer_decode) (by evm_ov),
    dup2, xor, push2 ⟨797⟩, jumpiNT (by native_decide),
    push1 ⟨68⟩, calldatasize, lt, callvalue, or, push2 ⟨801⟩,
    jumpiNT (by rw [hsizeGuard, hwv]; decide),
    push1 ⟨4⟩, calldataload, dup1, push1 ⟨160⟩, shr, push2 ⟨801⟩,
    jumpiNT (by simpa [transferToWord, calldataWord] using hcanonToGuard),
    push1 ⟨64⟩,
    raw mstore 6 (transferToArgMem (transferToWord I)) (UInt256.ofNat 3)
      (by vyper_erc20_transfer_decode) mem_cost rfl (by decide) (by evm_ov),
    push1 ⟨36⟩, calldataload,
    push0, caller, push1 ⟨32⟩,
    raw mstore 0 (transferSenderKeyMem (transferToWord I) (approveOwnerWord I))
      (UInt256.ofNat 3)
      (by vyper_erc20_transfer_decode) mem_cost rfl (by decide) (by evm_ov),
    push0,
    raw mstore 0 (transferSenderHashMem (transferToWord I) (approveOwnerWord I))
      (UInt256.ofNat 3)
      (by vyper_erc20_transfer_decode) mem_cost rfl (by decide) (by evm_ov),
    push1 ⟨64⟩, push0,
    raw keccak256 0 (transferSenderSlotI I)
      (UInt256.ofNat 3)
      (by vyper_erc20_transfer_decode) mem_cost hslotFrom (by decide) (by evm_ov)]
  obtain ⟨k1, C1, rdAfterSenderLoad⟩ := rdBeforeSenderLoad.sload
    (by vyper_erc20_transfer_decode) (by evm_ov)
  have rd801 := evm_run rdAfterSenderLoad with [
    lt, push2 ⟨801⟩,
    jumpiT (by rw [show
        UInt256.lt
          (Option.option (⟨0⟩ : UInt256)
            (fun ac => ac.storage.getD (transferSenderSlotI I) ⟨0⟩)
            (σ.get? I.codeOwner))
          (uInt256OfByteArray (I.calldata.readBytes (⟨36⟩ : UInt256).toNat 32)) =
          ⟨1⟩ by simpa [transferValueWord] using hbalanceGuardRaw]; decide)
      (by vyper_erc20_transfer_decode)]
  exact transferRevertStub (σ := σ) (σ₀ := σ₀)
    (A := A) (g := g) rd801 rfl (by simp only [List.length_cons, List.length_nil]; omega)

theorem erc20TransferX_overflow {σ σ₀ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hperm : I.perm = true)
    (hsz68 : 68 ≤ I.calldata.size)
    (hsize : I.calldata.size < UInt256.size)
    (hcanonTo : (transferToWord I).toNat < EVM.addressModulus)
    (henough : (transferValueWord I).toNat ≤
      (transferFromBalanceWord σ I).toNat)
    (hover : UInt256.size ≤ transferNewToNat σ I)
    (hreach : ∃ k C, RD vyperERC20Bytecode I g (initState σ σ₀ g A I) ⟨24⟩
      [transferSelectorWord] transferDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    RDrev vyperERC20Bytecode g (initState σ σ₀ g A I) := by
  let evm0 := initState σ σ₀ g A I
  let debit := transferDebitWord σ I
  have h80 := erc20X_transferAfterBalanceGuard
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g)
    hwv hsz68 hsize hcanonTo henough hreach
  have h92 := erc20X_transferBeforeSecondSenderLoad
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g) h80
  have h93 := erc20X_transferAfterSecondSenderLoad
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g) h92
  have h111 := erc20X_transferBeforeSenderStore
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g)
    henough h93
  have h113 := permSplit_true hperm (erc20X_transferAfterSenderStore
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g) h111)
  have h127 := erc20X_transferBeforeToLoad
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g)
    hcanonTo h113
  have h128 := erc20X_transferAfterToLoad
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g) h127
  obtain ⟨k, C, rd128⟩ := h128
  have htoLoadRaw :
      transferToBalanceRawAfterDebit σ I debit = transferToBalanceWord σ I := by
    simpa [evm0, debit] using
      (transferToBalanceRawAfterDebit_eq σ I)
  have hoverRaw :
      UInt256.size ≤
        (transferToBalanceRawAfterDebit σ I debit).toNat + (transferValueWord I).toNat := by
    rw [htoLoadRaw]
    simpa [evm0, transferNewToNat] using hover
  have hcreditGuardRaw :
      UInt256.lt
          (transferToBalanceRawAfterDebit σ I debit + transferValueWord I)
          (transferToBalanceRawAfterDebit σ I debit) = ⟨1⟩ := by
    simpa [u256_add_comm] using
      constructorCheckedAddOverflowLt
        (transferToBalanceRawAfterDebit σ I debit) (transferValueWord I) hoverRaw
  have rd801 := evm_run rd128 with [
    push1 ⟨36⟩, calldataload,
    dup1, dup3, add, dup3, dup2, lt, push2 ⟨801⟩,
    jumpiT (by rw [show
        UInt256.lt
          (transferToBalanceRawAfterDebit σ I debit +
            uInt256OfByteArray (I.calldata.readBytes (⟨36⟩ : UInt256).toNat 32))
          (transferToBalanceRawAfterDebit σ I debit) = ⟨1⟩ by
          simpa [transferValueWord] using hcreditGuardRaw]; decide)
      (by vyper_erc20_transfer_decode)]
  exact transferRevertStub (σ := σ) (σ₀ := σ₀)
    (A := A) (g := g) rd801 rfl (by
      simp only [List.length_cons, List.length_nil]
      omega)

theorem erc20TransferSelector_size {I : ExecutionEnv}
    (hsel : ((⟨#[0xa9, 0x05, 0x9c, 0xbb]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (⟨#[0xa9, 0x05, 0x9c, 0xbb]⟩ : ByteArray).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem transferSelectorWord_of_calldata {I : ExecutionEnv}
    (hsz : 4 ≤ I.calldata.size)
    (hsel : ((⟨#[0xa9, 0x05, 0x9c, 0xbb]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    UInt256.shiftRight (uInt256OfByteArray (I.calldata.readBytes 0 32)) ⟨224⟩ =
      transferSelectorWord := by
  have h := evmSelectorDecode hsz 0xa9 0x05 0x9c 0xbb transferSelectorWord (by native_decide)
  rw [hsel] at h
  unfold UInt256.eq at h
  by_cases heq :
      transferSelectorWord =
        UInt256.shiftRight (uInt256OfByteArray (I.calldata.readBytes 0 32)) ⟨224⟩
  · exact heq.symm
  · simp [heq] at h
    have hne : UInt256.ofNat 0 ≠ (⟨1⟩ : UInt256) := by decide
    exact False.elim (hne h)

theorem erc20X_transferReach {σ σ₀ A I} {g : Sat256}
    (hcode : I.code = vyperERC20Bytecode)
    (hsel : ((⟨#[0xa9, 0x05, 0x9c, 0xbb]⟩ : ByteArray) == I.calldata.extract 0 4) = true) :
    ∃ k C, RD vyperERC20Bytecode I g (initState σ σ₀ g A I) ⟨24⟩
      [transferSelectorWord] transferDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C := by
  have hsz := erc20TransferSelector_size hsel
  have hword := transferSelectorWord_of_calldata (I := I) hsz hsel
  have rd0 := RD.initState (σ := σ) (σ₀ := σ₀)
    (A := A) (g := g) hcode
  have rdBeforeCopy0 := evm_run rd0 with [
    push0, calldataload, push1 ⟨224⟩, shr, push1 ⟨2⟩, push1 ⟨7⟩, dup3, mod,
    push1 ⟨1⟩, shl, push2 ⟨805⟩, add, push1 ⟨30⟩]
  have rdBeforeCopy := by
    simpa [hword, transferSelectorWord] using rdBeforeCopy0
  have rdAfterCopy := rdBeforeCopy.codecopy 3 transferDispatchMem (UInt256.ofNat 1)
    (by vyper_erc20_transfer_decode) mem_cost (by native_decide) (by decide) (by evm_ov)
  have rdBeforeJump := evm_run rdAfterCopy with [
    push0,
    raw mload 0 ⟨24⟩ (UInt256.ofNat 1)
      (by vyper_erc20_transfer_decode)
      mem_cost
      transferDispatchMem_mload0
      (by decide) (by evm_ov)]
  exact ⟨_, _, rdBeforeJump.jump (by vyper_erc20_transfer_decode) (by native_decide) (by evm_ov)⟩

theorem erc20Dispatch_transfer {cd : ByteArray}
    (hsel : ((⟨#[0xa9, 0x05, 0x9c, 0xbb]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg erc20Contract cd = some transferTransition := by
  have hcd : cd.extract 0 4 = (⟨#[0xa9, 0x05, 0x9c, 0xbb]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  refine dispatchMsg_eq_some_of_split
    (pre := [ERC20.approveTransition, ERC20.totalSupplyTransition,
      transferFromTransition, ERC20.balanceOfTransition])
    (post := [ERC20.allowanceTransition])
    rfl rfl ?_ (by rw [selectorOf, vyperERC20TransferSelectorBytes]; exact hsel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · rw [selectorOf, vyperERC20ApproveSelectorBytes, hcd]; decide
  · rw [selectorOf, vyperERC20TotalSupplySelectorBytes, hcd]; decide
  · rw [selectorOf, vyperERC20TransferFromSelectorBytes, hcd]; decide
  · rw [selectorOf, vyperERC20BalanceOfSelectorBytes, hcd]; decide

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
    {σ σ₀ A I} {g : UInt256}
    (hcode : I.code = vyperERC20Bytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsize : I.calldata.size < UInt256.size)
    (hsel : ((⟨#[0xa9, 0x05, 0x9c, 0xbb]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hreach : ∃ k C, RD vyperERC20Bytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨24⟩
      [transferSelectorWord] transferDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor vyperERC20Config erc20Contract
      σ σ₀ g A I := by
  obtain ⟨acc, hacc⟩ := Option.ne_none_iff_exists'.1 hexists
  have hex := codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hself := setStorage_initState_self (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hsz4 := erc20TransferSelector_size hsel
  have hd := erc20Dispatch_transfer (cd := I.calldata) hsel
  by_cases hsz68 : 68 ≤ I.calldata.size
  · by_cases hcanonTo : (transferToWord I).toNat < EVM.addressModulus
    · have hdec0 := erc20Decode_transfer_ok (I := I) hsz68 hcanonTo
      have hdec :
          vyperERC20Config.externalABI.decodeCalldata?
            (transferTransition.params.map Param.name)
            (transitionSignature transferTransition).paramTypes I.calldata =
              some (transferStore I) := by
        simpa [vyperERC20Config] using hdec0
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
          exact (erc20X_transferStatic (g := Sat256.ofUInt256 g)
              hwv hpf hsz68 hsize hcanonTo henough hreach)
            |>.reEquivStaticHalt hcode hd hdec hbody
        by_cases hfit : transferNewToNat σ I < UInt256.size
        · have hfitS : transferNewToNatOf acc.storage I I < UInt256.size := by
            rwa [transferNewToNat_of_get? hacc] at hfit
          have hbody := erc20TransferBodyReturns hex acc.storage I
            (by simp only [initState]; exact hwv) henoughS hfitS
            (by simpa [initState] using hperm)
          rw [hself] at hbody
          exact (erc20X_transferFromEntry (g := Sat256.ofUInt256 g)
              hwv hperm hsz68 hsize hcanonTo henough hfit hreach)
            |>.reEquivExecutionGen hcode hd hdec hbody
              (by
                rw [transferFinalMap_eq hacc, setStorage_initState_accountMap hacc]
                rfl)
              (returnEquiv_of_encode Reasoning.Theory.boolTrueReturnEncoding)
        · have hover : UInt256.size ≤ transferNewToNat σ I := by omega
          have hoverS : UInt256.size ≤ transferNewToNatOf acc.storage I I := by
            rwa [transferNewToNat_of_get? hacc] at hover
          have hbody := erc20TransferBodyReverts_overflow hex acc.storage I
            (by simp only [initState]; exact hwv) henoughS hoverS
            (by simpa [initState] using hperm)
          rw [hself] at hbody
          exact (erc20TransferX_overflow (g := Sat256.ofUInt256 g)
              hwv hperm hsz68 hsize hcanonTo henough hover hreach)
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
            hwv hsz68 hsize hcanonTo hlt hreach)
          |>.reEquivExecutionRevert hcode hd hdec hbody
    · have hdec0 := erc20Decode_transfer_none_noncanon (I := I) hsz68 hcanonTo
      have hdec :
          vyperERC20Config.externalABI.decodeCalldata?
            (transferTransition.params.map Param.name)
            (transitionSignature transferTransition).paramTypes I.calldata = none := by
        simpa [vyperERC20Config] using hdec0
      exact (erc20TransferX_noncanon_to (g := Sat256.ofUInt256 g)
          hwv hsz68 hsize hcanonTo hreach)
        |>.reEquivDecodingFailed hcode hd hdec
  · have hshort : I.calldata.size < 68 := by omega
    have hdec0 := erc20Decode_transfer_none_short (I := I) hsz4 hshort
    have hdec :
        vyperERC20Config.externalABI.decodeCalldata?
          (transferTransition.params.map Param.name)
          (transitionSignature transferTransition).paramTypes I.calldata = none := by
      simpa [vyperERC20Config] using hdec0
    exact (erc20TransferX_shortarg (g := Sat256.ofUInt256 g) hwv hsize hshort hreach)
      |>.reEquivDecodingFailed hcode hd hdec

theorem erc20TransferRuntimeSuccess
    {σ σ₀ A I} {g : UInt256}
    (hcode : I.code = vyperERC20Bytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsize : I.calldata.size < UInt256.size)
    (hsel : ((⟨#[0xa9, 0x05, 0x9c, 0xbb]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor vyperERC20Config erc20Contract
      σ σ₀ g A I := by
  exact erc20TransferBodyCore hcode hwv hsize hsel
    (erc20X_transferReach (σ := σ)
      (σ₀ := σ₀) (A := A) (g := Sat256.ofUInt256 g) hcode hsel) hexists

end VyperERC20
