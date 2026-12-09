import Reasoning.WordArithmetic
import Reasoning.ABIComposite
import Examples.OpenZeppelinBench.ERC6909.Approve
import Examples.OpenZeppelinBench.ERC6909.BalanceOf
import Examples.OpenZeppelinBench.ERC6909.IsOperator
import Examples.OpenZeppelinBench.ERC6909.Storage
import Examples.OpenZeppelinBench.ERC6909.Transfer
import Examples.OpenZeppelinBench.Pausable.Storage
import Reasoning.SteleBody

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false

namespace OpenZeppelinBench.ERC6909


/-! ## `transferFrom(address,address,uint256,uint256)` body slice

This file keeps the source-side state threading explicit.  In particular, the sender balance is read
after the optional allowance update, matching the spec's assignment order and avoiding any storage
non-collision assumption between the allowance and balance slots.
-/

/-- The raw ABI word for `transferFrom`'s `sender` argument. -/
abbrev transferFromSenderWord (I : ExecutionEnv) : UInt256 :=
  uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ + ⟨0⟩ : UInt256).toNat 32)

/-- The raw ABI word for `transferFrom`'s `receiver` argument. -/
abbrev transferFromReceiverWord (I : ExecutionEnv) : UInt256 :=
  uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ + ⟨32⟩ : UInt256).toNat 32)

/-- The raw ABI word for `transferFrom`'s `id` argument. -/
abbrev transferFromIdWord (I : ExecutionEnv) : UInt256 :=
  uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ + ⟨64⟩ : UInt256).toNat 32)

/-- The raw ABI word for `transferFrom`'s `amount` argument. -/
abbrev transferFromAmountWord (I : ExecutionEnv) : UInt256 :=
  uInt256OfByteArray (I.calldata.readBytes (⟨4⟩ + ⟨96⟩ : UInt256).toNat 32)

abbrev transferFromSenderValue (I : ExecutionEnv) : Value :=
  .address (AccountAddress.ofNat (transferFromSenderWord I).toNat)

abbrev transferFromReceiverValue (I : ExecutionEnv) : Value :=
  .address (AccountAddress.ofNat (transferFromReceiverWord I).toNat)

abbrev transferFromIdValue (I : ExecutionEnv) : Value :=
  .int (Int.ofNat (transferFromIdWord I).toNat)

abbrev transferFromAmountValue (I : ExecutionEnv) : Value :=
  .int (Int.ofNat (transferFromAmountWord I).toNat)

def transferFromStore (I : ExecutionEnv) : Store :=
  ((((∅ : Store).insert "sender" (transferFromSenderValue I)).insert "receiver"
    (transferFromReceiverValue I)).insert "id" (transferFromIdValue I)).insert "amount"
    (transferFromAmountValue I)

/-! ### ABI decoding -/


theorem erc6909Decode_transferFrom_ok {I : ExecutionEnv}
    (hsz132 : 132 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanonSender : (transferFromSenderWord I).toNat < EVM.addressModulus)
    (hcanonReceiver : (transferFromReceiverWord I).toNat < EVM.addressModulus) :
    decodeCalldata (transferFromTransition.params.map Param.name)
      (transitionSignature transferFromTransition).paramTypes I.calldata =
        some (transferFromStore I) := by
  show decodeCalldata ["sender", "receiver", "id", "amount"]
      [addr, addr, uint256, uint256] I.calldata = _
  simpa [addr, uint256, abiUInt256, transferFromStore, transferFromSenderValue,
    transferFromReceiverValue, transferFromIdValue, transferFromAmountValue,
    transferFromSenderWord, transferFromReceiverWord, transferFromIdWord,
    transferFromAmountWord, calldataWord]
    using decodeCalldata_address_address_uint256_uint256_ok
      (cd := I.calldata) (x := "sender") (y := "receiver") (z := "id") (w := "amount")
      hsz132 hbig hcanonSender hcanonReceiver

theorem erc6909Decode_transferFrom_none_short {I : ExecutionEnv}
    (hsz4 : 4 ≤ I.calldata.size) (hshort : I.calldata.size < 132) :
    decodeCalldata (transferFromTransition.params.map Param.name)
      (transitionSignature transferFromTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["sender", "receiver", "id", "amount"]
      [addr, addr, uint256, uint256] I.calldata = none
  simpa [addr, uint256, abiUInt256]
    using decodeCalldata_address_address_uint256_uint256_none_short
      (cd := I.calldata) (x := "sender") (y := "receiver") (z := "id") (w := "amount")
      hsz4 hshort

theorem erc6909Decode_transferFrom_none_noncanon_sender {I : ExecutionEnv}
    (hsz132 : 132 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hnc : ¬ (transferFromSenderWord I).toNat < EVM.addressModulus) :
    decodeCalldata (transferFromTransition.params.map Param.name)
      (transitionSignature transferFromTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["sender", "receiver", "id", "amount"]
      [addr, addr, uint256, uint256] I.calldata = none
  simpa [addr, uint256, abiUInt256, calldataWord, transferFromSenderWord]
    using decodeCalldata_address_address_uint256_uint256_none_noncanon0
      (cd := I.calldata) (x := "sender") (y := "receiver") (z := "id") (w := "amount")
      hsz132 hbig hnc

theorem erc6909Decode_transferFrom_none_noncanon_receiver {I : ExecutionEnv}
    (hsz132 : 132 ≤ I.calldata.size) (hbig : I.calldata.size < 2 ^ 255 + 4)
    (hcanonSender : (transferFromSenderWord I).toNat < EVM.addressModulus)
    (hnc : ¬ (transferFromReceiverWord I).toNat < EVM.addressModulus) :
    decodeCalldata (transferFromTransition.params.map Param.name)
      (transitionSignature transferFromTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["sender", "receiver", "id", "amount"]
      [addr, addr, uint256, uint256] I.calldata = none
  simpa [addr, uint256, abiUInt256, calldataWord, transferFromSenderWord,
    transferFromReceiverWord]
    using decodeCalldata_address_address_uint256_uint256_none_noncanon1
      (cd := I.calldata) (x := "sender") (y := "receiver") (z := "id") (w := "amount")
      hsz132 hbig hcanonSender hnc

theorem erc6909Decode_transferFrom_none_huge {I : ExecutionEnv}
    (hbig : 2 ^ 255 + 4 ≤ I.calldata.size) :
    decodeCalldata (transferFromTransition.params.map Param.name)
      (transitionSignature transferFromTransition).paramTypes I.calldata = none := by
  show decodeCalldata ["sender", "receiver", "id", "amount"]
      [addr, addr, uint256, uint256] I.calldata = none
  simpa [addr, uint256, abiUInt256]
    using decodeCalldata_address_address_uint256_uint256_none_huge
      (cd := I.calldata) (x := "sender") (y := "receiver") (z := "id") (w := "amount")
      hbig

def transferFromOperatorSlot (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  operatorApprovalSlot (.address (AccountAddress.ofNat (transferFromSenderWord I).toNat))
    (.address evm.executionEnv.source)

def transferFromAllowanceSlot (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  allowanceSlot (.address (AccountAddress.ofNat (transferFromSenderWord I).toNat))
    (.address evm.executionEnv.source) (.int (Int.ofNat (transferFromIdWord I).toNat))

def transferFromInvalidSenderSelectorWord : UInt256 :=
  UInt256.shiftLeft ⟨0x01486a41⟩ ⟨231⟩

def transferFromInvalidReceiverSelectorWord : UInt256 :=
  UInt256.shiftLeft ⟨0x0b8bbd61⟩ ⟨228⟩

def transferFromSenderBalanceSlot (I : ExecutionEnv) : UInt256 :=
  balanceSlot (.address (AccountAddress.ofNat (transferFromSenderWord I).toNat))
    (.int (Int.ofNat (transferFromIdWord I).toNat))

def transferFromReceiverBalanceSlot (I : ExecutionEnv) : UInt256 :=
  balanceSlot (.address (AccountAddress.ofNat (transferFromReceiverWord I).toNat))
    (.int (Int.ofNat (transferFromIdWord I).toNat))

theorem transferFromSenderBalanceKeccakSlot (I : ExecutionEnv)
    (hcanonSender : (transferFromSenderWord I).toNat < EVM.addressModulus) :
    transferOuterSlot (transferFromSenderWord I) (transferFromIdWord I) =
      transferFromSenderBalanceSlot I := by
  rw [transferOuterKeccakSlot _ _ hcanonSender]
  rfl

theorem transferFromReceiverBalanceKeccakSlot (I : ExecutionEnv)
    (hcanonReceiver : (transferFromReceiverWord I).toNat < EVM.addressModulus) :
    transferOuterSlot (transferFromReceiverWord I) (transferFromIdWord I) =
      transferFromReceiverBalanceSlot I := by
  rw [transferOuterKeccakSlot _ _ hcanonReceiver]
  rfl

abbrev transferFromCallerWord (I : ExecutionEnv) : UInt256 :=
  approveOwnerWord I

theorem transferFromCallerWord_toNat (I : ExecutionEnv) :
    (transferFromCallerWord I).toNat = I.source.val :=
  approveOwnerWord_toNat I

theorem transferFromCallerWord_canonical (I : ExecutionEnv) :
    (transferFromCallerWord I).toNat < EVM.addressModulus :=
  approveOwnerWord_canonical I

theorem transferFromCaller_ofNat (I : ExecutionEnv) :
    AccountAddress.ofNat (transferFromCallerWord I).toNat = I.source :=
  approveOwner_ofNat I

def transferFromOperatorSlotI (I : ExecutionEnv) : UInt256 :=
  operatorApprovalSlot (.address (AccountAddress.ofNat (transferFromSenderWord I).toNat))
    (.address I.source)

def transferFromAllowanceSlotI (I : ExecutionEnv) : UInt256 :=
  allowanceSlot (.address (AccountAddress.ofNat (transferFromSenderWord I).toNat))
    (.address I.source) (.int (Int.ofNat (transferFromIdWord I).toNat))

theorem transferFromOperatorKeccakSlot (I : ExecutionEnv)
    (hcanonSender : (transferFromSenderWord I).toNat < EVM.addressModulus) :
    UInt256.ofNat (fromByteArrayBigEndian
        ((KEC ((isOperatorOuterHashMem (transferFromSenderWord I)
          (transferFromCallerWord I)).readWithPadding 0 64)))) =
      transferFromOperatorSlotI I := by
  have hcallerKey : keyValueToWord (.address I.source) = transferFromCallerWord I := by
    rw [← transferFromCaller_ofNat I]
    exact keyValueToWord_address_of_canonical _
      (transferFromCallerWord_canonical I)
  have hinner :
      isOperatorInnerSlot (transferFromSenderWord I) =
        mapSlot (transferFromSenderWord I) ⟨1⟩ := by
    unfold isOperatorInnerSlot mapSlot
    rw [isOperatorInnerHashMem_read0_64]
    exact mappingSlot_single (transferFromSenderWord I) ⟨1⟩
  unfold transferFromOperatorSlotI operatorApprovalSlot mapSlot
  rw [isOperatorOuterHashMem_read0_64, hinner,
    keyValueToWord_address_of_canonical _ hcanonSender, hcallerKey]
  exact mappingSlot_single (transferFromCallerWord I)
    (mapSlot (transferFromSenderWord I) ⟨1⟩)

theorem transferFromAllowanceKeccakSlot (I : ExecutionEnv)
    (hcanonSender : (transferFromSenderWord I).toNat < EVM.addressModulus) :
    UInt256.ofNat (fromByteArrayBigEndian
        ((KEC ((approveIdHashMem (transferFromSenderWord I)
          (transferFromCallerWord I) (transferFromIdWord I)).readWithPadding 0 64)))) =
      transferFromAllowanceSlotI I := by
  have hcallerKey : keyValueToWord (.address I.source) = transferFromCallerWord I := by
    rw [← transferFromCaller_ofNat I]
    exact keyValueToWord_address_of_canonical _
      (transferFromCallerWord_canonical I)
  have hownerSlot :
      approveOwnerSlot (transferFromSenderWord I) =
        mapSlot (transferFromSenderWord I) ⟨2⟩ := by
    unfold approveOwnerSlot mapSlot
    rw [approveOwnerHashMem_read0_64]
    exact mappingSlot_single (transferFromSenderWord I) ⟨2⟩
  have hspenderSlot :
      approveSpenderSlot (transferFromSenderWord I) (transferFromCallerWord I) =
        mapSlot (transferFromCallerWord I) (mapSlot (transferFromSenderWord I) ⟨2⟩) := by
    unfold approveSpenderSlot mapSlot
    rw [approveSpenderHashMem_read0_64, hownerSlot]
    exact mappingSlot_single (transferFromCallerWord I)
      (mapSlot (transferFromSenderWord I) ⟨2⟩)
  unfold transferFromAllowanceSlotI allowanceSlot mapSlot
  rw [approveIdHashMem_read0_64, hspenderSlot,
    keyValueToWord_address_of_canonical _ hcanonSender, hcallerKey]
  rw [keyValueToWord_uint256 (transferFromIdWord I)]
  exact mappingSlot_single (transferFromIdWord I)
    (mapSlot (transferFromCallerWord I) (mapSlot (transferFromSenderWord I) ⟨2⟩))


theorem transferFromOperatorSlot_init {σ σ₀ A I} {g : Sat256} :
    transferFromOperatorSlot (initState σ σ₀ g A I) I =
      transferFromOperatorSlotI I := by
  simp [transferFromOperatorSlot, transferFromOperatorSlotI, initState]

theorem transferFromAllowanceSlot_init {σ σ₀ A I} {g : Sat256} :
    transferFromAllowanceSlot (initState σ σ₀ g A I) I =
      transferFromAllowanceSlotI I := by
  simp [transferFromAllowanceSlot, transferFromAllowanceSlotI, initState]

def transferFromOperatorWord (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  UInt256.land
    (evm.storage.load (transferFromOperatorSlot evm I))
    ⟨255⟩

abbrev transferFromOperatorValue (evm : EVM.State) (I : ExecutionEnv) : Value :=
  wordToElem .bool (transferFromOperatorWord evm I)

def transferFromCurrentAllowanceWord (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  evm.storage.load (transferFromAllowanceSlot evm I)

abbrev transferFromCurrentAllowanceValue (evm : EVM.State) (I : ExecutionEnv) : Value :=
  .int (Int.ofNat (transferFromCurrentAllowanceWord evm I).toNat)

@[irreducible] def transferFromStoreCurrentAllowance (evm : EVM.State) (I : ExecutionEnv) : Store :=
  (transferFromStore I).insert "currentAllowance" (transferFromCurrentAllowanceValue evm I)

def transferFromAllowanceDebitWord (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  UInt256.ofNat
    ((transferFromCurrentAllowanceWord evm I).toNat - (transferFromAmountWord I).toNat)

/-- The executing account's slot map after the allowance debit. -/
def transferFromAllowanceSlots (evm : EVM.State) (I : ExecutionEnv) : SlotMap :=
  evm.storage.store (transferFromAllowanceSlot evm I)
    (transferFromAllowanceDebitWord evm I)

def transferFromAfterAllowanceState (evm : EVM.State) (I : ExecutionEnv) : EVM.State :=
  evm.setStorage (transferFromAllowanceSlots evm I)

theorem transferFromAfterAllowance_codeOwner (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromAfterAllowanceState evm I).executionEnv.codeOwner =
      evm.executionEnv.codeOwner := by
  simp [transferFromAfterAllowanceState]

def transferFromSenderBalanceWord (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  evm.storage.load (transferFromSenderBalanceSlot I)

abbrev transferFromSenderBalanceValue (evm : EVM.State) (I : ExecutionEnv) : Value :=
  .int (Int.ofNat (transferFromSenderBalanceWord evm I).toNat)

/-- The sender balance as read after the allowance debit. -/
@[irreducible] def transferFromAfterAllowanceSenderWord (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  (transferFromAllowanceSlots evm I).load (transferFromSenderBalanceSlot I)

abbrev transferFromAfterAllowanceSenderValue (evm : EVM.State) (I : ExecutionEnv) : Value :=
  .int (Int.ofNat (transferFromAfterAllowanceSenderWord evm I).toNat)

def transferFromStoreFromBalance (evm : EVM.State) (I : ExecutionEnv) : Store :=
  (transferFromStoreCurrentAllowance evm I).insert "fromBalance"
    (transferFromAfterAllowanceSenderValue evm I)

def transferFromSenderDebitWord (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  UInt256.ofNat
    ((transferFromAfterAllowanceSenderWord evm I).toNat - (transferFromAmountWord I).toNat)

/-- The slot map after the allowance and sender debits. -/
def transferFromSenderSlots (evm : EVM.State) (I : ExecutionEnv) : SlotMap :=
  (transferFromAllowanceSlots evm I).store (transferFromSenderBalanceSlot I)
    (transferFromSenderDebitWord evm I)

def transferFromAfterSenderBalanceState (evm : EVM.State) (I : ExecutionEnv) : EVM.State :=
  evm.setStorage (transferFromSenderSlots evm I)

theorem transferFromAfterSenderBalance_codeOwner (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromAfterSenderBalanceState evm I).executionEnv.codeOwner =
      evm.executionEnv.codeOwner := by
  simp [transferFromAfterSenderBalanceState]

@[irreducible] def transferFromReceiverBalanceWord (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  (transferFromSenderSlots evm I).load (transferFromReceiverBalanceSlot I)

abbrev transferFromReceiverBalanceValue (evm : EVM.State) (I : ExecutionEnv) : Value :=
  .int (Int.ofNat (transferFromReceiverBalanceWord evm I).toNat)

def transferFromStoreToBalance (evm : EVM.State) (I : ExecutionEnv) : Store :=
  (transferFromStoreFromBalance evm I).insert "toBalance" (transferFromReceiverBalanceValue evm I)

def transferFromReceiverCreditNat (evm : EVM.State) (I : ExecutionEnv) : ℕ :=
  (transferFromReceiverBalanceWord evm I).toNat + (transferFromAmountWord I).toNat

def transferFromReceiverCreditWord (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  UInt256.ofNat (transferFromReceiverCreditNat evm I)

abbrev transferFromReceiverCreditValue (evm : EVM.State) (I : ExecutionEnv) : Value :=
  .int (Int.ofNat (transferFromReceiverCreditNat evm I))

/-- The slot map after all three writes of `transferFrom`. -/
def transferFromPostSlots (evm : EVM.State) (I : ExecutionEnv) : SlotMap :=
  (transferFromSenderSlots evm I).store (transferFromReceiverBalanceSlot I)
    (transferFromReceiverCreditWord evm I)

def transferFromPostState (evm : EVM.State) (I : ExecutionEnv) : EVM.State :=
  evm.setStorage (transferFromPostSlots evm I)

def transferFromTailStoreFromBalance (locals : Store) (evm : EVM.State)
    (I : ExecutionEnv) : Store :=
  locals.insert "fromBalance" (transferFromSenderBalanceValue evm I)

def transferFromTailSenderDebitWord (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  UInt256.ofNat
    ((transferFromSenderBalanceWord evm I).toNat - (transferFromAmountWord I).toNat)

/-- The slot map after the sender debit when the allowance is skipped. -/
def transferFromTailSenderSlots (evm : EVM.State) (I : ExecutionEnv) : SlotMap :=
  evm.storage.store (transferFromSenderBalanceSlot I)
    (transferFromTailSenderDebitWord evm I)

def transferFromTailAfterSenderBalanceState (evm : EVM.State) (I : ExecutionEnv) :
    EVM.State :=
  evm.setStorage (transferFromTailSenderSlots evm I)

theorem transferFromTailAfterSenderBalance_codeOwner (evm : EVM.State)
    (I : ExecutionEnv) :
    (transferFromTailAfterSenderBalanceState evm I).executionEnv.codeOwner =
      evm.executionEnv.codeOwner := by
  simp [transferFromTailAfterSenderBalanceState]

@[irreducible] def transferFromTailReceiverBalanceWord (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  (transferFromTailSenderSlots evm I).load (transferFromReceiverBalanceSlot I)

abbrev transferFromTailReceiverBalanceValue (evm : EVM.State) (I : ExecutionEnv) : Value :=
  .int (Int.ofNat (transferFromTailReceiverBalanceWord evm I).toNat)

def transferFromTailStoreToBalance (locals : Store) (evm : EVM.State)
    (I : ExecutionEnv) : Store :=
  (transferFromTailStoreFromBalance locals evm I).insert "toBalance"
    (transferFromTailReceiverBalanceValue evm I)

def transferFromTailReceiverCreditNat (evm : EVM.State) (I : ExecutionEnv) : ℕ :=
  (transferFromTailReceiverBalanceWord evm I).toNat + (transferFromAmountWord I).toNat

def transferFromTailReceiverCreditWord (evm : EVM.State) (I : ExecutionEnv) : UInt256 :=
  UInt256.ofNat (transferFromTailReceiverCreditNat evm I)

abbrev transferFromTailReceiverCreditValue (evm : EVM.State) (I : ExecutionEnv) : Value :=
  .int (Int.ofNat (transferFromTailReceiverCreditNat evm I))

/-- The slot map after both writes of the allowance-skipping `transferFrom` path. -/
def transferFromTailPostSlots (evm : EVM.State) (I : ExecutionEnv) : SlotMap :=
  (transferFromTailSenderSlots evm I).store (transferFromReceiverBalanceSlot I)
    (transferFromTailReceiverCreditWord evm I)

def transferFromTailPostState (evm : EVM.State) (I : ExecutionEnv) : EVM.State :=
  evm.setStorage (transferFromTailPostSlots evm I)

/-! ### EVM-side words

The words the bytecode loads, read off the account map `σ`. -/

def transferFromOperatorWordE (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.land (solcSlotWord σ I (transferFromOperatorSlotI I)) ⟨255⟩

def transferFromCurrentAllowanceWordE (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  solcSlotWord σ I (transferFromAllowanceSlotI I)

def transferFromAllowanceDebitWordE (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.ofNat ((transferFromCurrentAllowanceWordE σ I).toNat - (transferFromAmountWord I).toNat)

def transferFromSenderBalanceWordE (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  solcSlotWord σ I (transferFromSenderBalanceSlot I)

def transferFromTailSenderDebitWordE (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.ofNat ((transferFromSenderBalanceWordE σ I).toNat - (transferFromAmountWord I).toNat)

def transferFromTailReceiverBalanceWordE (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  solcSlotWord
    (sstoreAccountMap I.codeOwner σ (transferFromSenderBalanceSlot I)
      (transferFromTailSenderDebitWordE σ I)) I (transferFromReceiverBalanceSlot I)

def transferFromTailReceiverCreditNatE (σ : AccountMap) (I : ExecutionEnv) : ℕ :=
  (transferFromTailReceiverBalanceWordE σ I).toNat + (transferFromAmountWord I).toNat

def transferFromTailReceiverCreditWordE (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.ofNat (transferFromTailReceiverCreditNatE σ I)

theorem transferFromReceiverCreditWord_toNat (evm : EVM.State) (I : ExecutionEnv)
    (hfit : transferFromReceiverCreditNat evm I < UInt256.size) :
    (transferFromReceiverCreditWord evm I).toNat = transferFromReceiverCreditNat evm I := by
  unfold transferFromReceiverCreditWord
  exact ulit_toNat' _ hfit

theorem transferFromTailReceiverCreditWord_toNat (evm : EVM.State) (I : ExecutionEnv)
    (hfit : transferFromTailReceiverCreditNat evm I < UInt256.size) :
    (transferFromTailReceiverCreditWord evm I).toNat =
      transferFromTailReceiverCreditNat evm I := by
  unfold transferFromTailReceiverCreditWord
  exact ulit_toNat' _ hfit

theorem transferFromStore_sender (I : ExecutionEnv) :
    (transferFromStore I).get? "sender" = some (transferFromSenderValue I) := by
  rw [transferFromStore, store_get_ne _ _ (by decide), store_get_ne _ _ (by decide),
    store_get_ne _ _ (by decide), store_get_self]

theorem transferFromStore_receiver (I : ExecutionEnv) :
    (transferFromStore I).get? "receiver" = some (transferFromReceiverValue I) := by
  rw [transferFromStore, store_get_ne _ _ (by decide), store_get_ne _ _ (by decide),
    store_get_self]

theorem transferFromStore_id (I : ExecutionEnv) :
    (transferFromStore I).get? "id" = some (transferFromIdValue I) := by
  rw [transferFromStore, store_get_ne _ _ (by decide), store_get_self]

theorem transferFromStore_amount (I : ExecutionEnv) :
    (transferFromStore I).get? "amount" = some (transferFromAmountValue I) := by
  rw [transferFromStore, store_get_self]

theorem transferFromStoreCurrentAllowance_currentAllowance (evm : EVM.State)
    (I : ExecutionEnv) :
    (transferFromStoreCurrentAllowance evm I).get? "currentAllowance" =
      some (transferFromCurrentAllowanceValue evm I) := by
  rw [transferFromStoreCurrentAllowance, store_get_self]

theorem transferFromStoreCurrentAllowance_sender (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromStoreCurrentAllowance evm I).get? "sender" =
      some (transferFromSenderValue I) := by
  rw [transferFromStoreCurrentAllowance, store_get_ne _ _ (by decide), transferFromStore_sender]

theorem transferFromStoreCurrentAllowance_receiver (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromStoreCurrentAllowance evm I).get? "receiver" =
      some (transferFromReceiverValue I) := by
  rw [transferFromStoreCurrentAllowance, store_get_ne _ _ (by decide), transferFromStore_receiver]

theorem transferFromStoreCurrentAllowance_id (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromStoreCurrentAllowance evm I).get? "id" =
      some (transferFromIdValue I) := by
  rw [transferFromStoreCurrentAllowance, store_get_ne _ _ (by decide), transferFromStore_id]

theorem transferFromStoreCurrentAllowance_amount (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromStoreCurrentAllowance evm I).get? "amount" =
      some (transferFromAmountValue I) := by
  rw [transferFromStoreCurrentAllowance, store_get_ne _ _ (by decide), transferFromStore_amount]

theorem transferFromStoreFromBalance_fromBalance (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromStoreFromBalance evm I).get? "fromBalance" =
      some (transferFromAfterAllowanceSenderValue evm I) := by
  rw [transferFromStoreFromBalance, store_get_self]

theorem transferFromStoreFromBalance_sender (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromStoreFromBalance evm I).get? "sender" =
      some (transferFromSenderValue I) := by
  rw [transferFromStoreFromBalance, store_get_ne _ _ (by decide),
    transferFromStoreCurrentAllowance_sender]

theorem transferFromStoreFromBalance_receiver (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromStoreFromBalance evm I).get? "receiver" =
      some (transferFromReceiverValue I) := by
  rw [transferFromStoreFromBalance, store_get_ne _ _ (by decide),
    transferFromStoreCurrentAllowance, store_get_ne _ _ (by decide), transferFromStore_receiver]

theorem transferFromStoreFromBalance_amount (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromStoreFromBalance evm I).get? "amount" =
      some (transferFromAmountValue I) := by
  rw [transferFromStoreFromBalance, store_get_ne _ _ (by decide),
    transferFromStoreCurrentAllowance_amount]

theorem transferFromStoreToBalance_toBalance (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromStoreToBalance evm I).get? "toBalance" =
      some (transferFromReceiverBalanceValue evm I) := by
  rw [transferFromStoreToBalance, store_get_self]

theorem transferFromStoreToBalance_amount (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromStoreToBalance evm I).get? "amount" =
      some (transferFromAmountValue I) := by
  rw [transferFromStoreToBalance, store_get_ne _ _ (by decide),
    transferFromStoreFromBalance_amount]

theorem transferFromStoreToBalance_receiver (evm : EVM.State) (I : ExecutionEnv) :
    (transferFromStoreToBalance evm I).get? "receiver" =
      some (transferFromReceiverValue I) := by
  rw [transferFromStoreToBalance, store_get_ne _ _ (by decide),
    transferFromStoreFromBalance_receiver]

theorem erc6909TransferFromSelector_size {I : ExecutionEnv}
    (hsel : selIs I (erc6909SelBytes 7)) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (erc6909SelBytes 7).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem erc6909Dispatch_transferFrom {cd : ByteArray}
    (hsel : (erc6909SelBytes 7 == cd.extract 0 4) = true) :
    dispatchMsg contract cd = some transferFromTransition := by
  have hcd : cd.extract 0 4 = erc6909SelBytes 7 := (byteArray_eq_of_beq hsel).symm
  refine dispatchMsg_eq_some_of_split
    (pre := [allowanceTransition, approveTransition, balanceOfTransition, isOperatorTransition,
      setOperatorTransition, supportsInterfaceTransition, transferTransition])
    (post := [])
    rfl rfl ?_ (by
      rw [selectorOf, erc6909TransferFromSelectorBytes]
      simpa [erc6909SelBytes] using hsel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [selectorOf, erc6909AllowanceSelectorBytes, hcd]; decide
  · rw [selectorOf, erc6909ApproveSelectorBytes, hcd]; decide
  · rw [selectorOf, erc6909BalanceOfSelectorBytes, hcd]; decide
  · rw [selectorOf, erc6909IsOperatorSelectorBytes, hcd]; decide
  · rw [selectorOf, erc6909SetOperatorSelectorBytes, hcd]; decide
  · rw [selectorOf, erc6909SupportsInterfaceSelectorBytes, hcd]; decide
  · rw [selectorOf, erc6909TransferSelectorBytes, hcd]; decide


/-! ### The entry state against the account map

The Stele-side words at `initState σ …` are the EVM-side words read off `σ`. -/

section InitRel

variable {σ σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv} {g : Sat256}

theorem transferFromOperatorWord_init :
    transferFromOperatorWord (initState σ σ₀ g A I) I = transferFromOperatorWordE σ I := by
  unfold transferFromOperatorWord transferFromOperatorWordE
  rw [transferFromOperatorSlot_init, storage_initState_load]

theorem transferFromCurrentAllowanceWord_init :
    transferFromCurrentAllowanceWord (initState σ σ₀ g A I) I =
      transferFromCurrentAllowanceWordE σ I := by
  unfold transferFromCurrentAllowanceWord transferFromCurrentAllowanceWordE
  rw [transferFromAllowanceSlot_init, storage_initState_load]

theorem transferFromAllowanceDebitWord_init :
    transferFromAllowanceDebitWord (initState σ σ₀ g A I) I =
      transferFromAllowanceDebitWordE σ I := by
  unfold transferFromAllowanceDebitWord transferFromAllowanceDebitWordE
  rw [transferFromCurrentAllowanceWord_init]

theorem transferFromSenderBalanceWord_init :
    transferFromSenderBalanceWord (initState σ σ₀ g A I) I =
      transferFromSenderBalanceWordE σ I := by
  unfold transferFromSenderBalanceWord transferFromSenderBalanceWordE
  rw [storage_initState_load]

theorem transferFromTailSenderDebitWord_init :
    transferFromTailSenderDebitWord (initState σ σ₀ g A I) I =
      transferFromTailSenderDebitWordE σ I := by
  unfold transferFromTailSenderDebitWord transferFromTailSenderDebitWordE
  rw [transferFromSenderBalanceWord_init]

theorem transferFromTailSenderSlots_init {acc : Account} (hacc : σ.get? I.codeOwner = some acc) :
    transferFromTailSenderSlots (initState σ σ₀ g A I) I =
      SlotMap.store acc.storage (transferFromSenderBalanceSlot I)
        (transferFromTailSenderDebitWordE σ I) := by
  unfold transferFromTailSenderSlots
  rw [storage_initState hacc, transferFromTailSenderDebitWord_init]

theorem transferFromTailReceiverBalanceWord_init {acc : Account}
    (hacc : σ.get? I.codeOwner = some acc) :
    transferFromTailReceiverBalanceWord (initState σ σ₀ g A I) I =
      transferFromTailReceiverBalanceWordE σ I := by
  unfold transferFromTailReceiverBalanceWord transferFromTailReceiverBalanceWordE
  rw [transferFromTailSenderSlots_init hacc, sstoreAccountMap_of_get? hacc,
    solcSlotWord_insert_storage]

theorem transferFromTailReceiverCreditNat_init {acc : Account}
    (hacc : σ.get? I.codeOwner = some acc) :
    transferFromTailReceiverCreditNat (initState σ σ₀ g A I) I =
      transferFromTailReceiverCreditNatE σ I := by
  unfold transferFromTailReceiverCreditNat transferFromTailReceiverCreditNatE
  rw [transferFromTailReceiverBalanceWord_init hacc]

theorem transferFromTailReceiverCreditWord_init {acc : Account}
    (hacc : σ.get? I.codeOwner = some acc) :
    transferFromTailReceiverCreditWord (initState σ σ₀ g A I) I =
      transferFromTailReceiverCreditWordE σ I := by
  unfold transferFromTailReceiverCreditWord transferFromTailReceiverCreditWordE
  rw [transferFromTailReceiverCreditNat_init hacc]

theorem transferFromTailPostMap_init {acc : Account} (hacc : σ.get? I.codeOwner = some acc) :
    (transferFromTailPostState (initState σ σ₀ g A I) I).accountMap =
      sstoreAccountMap I.codeOwner
        (sstoreAccountMap I.codeOwner σ (transferFromSenderBalanceSlot I)
          (transferFromTailSenderDebitWordE σ I))
        (transferFromReceiverBalanceSlot I) (transferFromTailReceiverCreditWordE σ I) := by
  unfold transferFromTailPostState transferFromTailPostSlots
  rw [setStorage_initState_accountMap hacc, transferFromTailSenderSlots_init hacc,
    transferFromTailReceiverCreditWord_init hacc, sstoreAccountMap_of_get? hacc,
    sstoreAccountMap_insert_storage]

theorem transferFromAllowanceSlots_init {acc : Account} (hacc : σ.get? I.codeOwner = some acc) :
    transferFromAllowanceSlots (initState σ σ₀ g A I) I =
      SlotMap.store acc.storage (transferFromAllowanceSlotI I)
        (transferFromAllowanceDebitWordE σ I) := by
  unfold transferFromAllowanceSlots
  rw [storage_initState hacc, transferFromAllowanceSlot_init,
    transferFromAllowanceDebitWord_init]

theorem transferFromAfterAllowanceSenderWord_init {acc : Account}
    (hacc : σ.get? I.codeOwner = some acc) :
    transferFromAfterAllowanceSenderWord (initState σ σ₀ g A I) I =
      transferFromSenderBalanceWordE (sstoreAccountMap I.codeOwner σ (transferFromAllowanceSlotI I)
          (transferFromAllowanceDebitWordE σ I)) I := by
  unfold transferFromAfterAllowanceSenderWord transferFromSenderBalanceWordE
  rw [transferFromAllowanceSlots_init hacc, sstoreAccountMap_of_get? hacc,
    solcSlotWord_insert_storage]

theorem transferFromSenderDebitWord_init {acc : Account}
    (hacc : σ.get? I.codeOwner = some acc) :
    transferFromSenderDebitWord (initState σ σ₀ g A I) I =
      transferFromTailSenderDebitWordE (sstoreAccountMap I.codeOwner σ (transferFromAllowanceSlotI I)
          (transferFromAllowanceDebitWordE σ I)) I := by
  unfold transferFromSenderDebitWord transferFromTailSenderDebitWordE
  rw [transferFromAfterAllowanceSenderWord_init hacc]

theorem transferFromSenderSlots_init {acc : Account} (hacc : σ.get? I.codeOwner = some acc) :
    transferFromSenderSlots (initState σ σ₀ g A I) I =
      (SlotMap.store acc.storage (transferFromAllowanceSlotI I)
          (transferFromAllowanceDebitWordE σ I)).store
        (transferFromSenderBalanceSlot I)
        (transferFromTailSenderDebitWordE (sstoreAccountMap I.codeOwner σ (transferFromAllowanceSlotI I)
          (transferFromAllowanceDebitWordE σ I)) I) := by
  unfold transferFromSenderSlots
  rw [transferFromAllowanceSlots_init hacc, transferFromSenderDebitWord_init hacc]

theorem transferFromReceiverBalanceWord_init {acc : Account}
    (hacc : σ.get? I.codeOwner = some acc) :
    transferFromReceiverBalanceWord (initState σ σ₀ g A I) I =
      transferFromTailReceiverBalanceWordE (sstoreAccountMap I.codeOwner σ (transferFromAllowanceSlotI I)
          (transferFromAllowanceDebitWordE σ I)) I := by
  unfold transferFromReceiverBalanceWord transferFromTailReceiverBalanceWordE
  rw [transferFromSenderSlots_init hacc, sstoreAccountMap_of_get? hacc,
    sstoreAccountMap_insert_storage, solcSlotWord_insert_storage]

theorem transferFromReceiverCreditNat_init {acc : Account}
    (hacc : σ.get? I.codeOwner = some acc) :
    transferFromReceiverCreditNat (initState σ σ₀ g A I) I =
      transferFromTailReceiverCreditNatE (sstoreAccountMap I.codeOwner σ (transferFromAllowanceSlotI I)
          (transferFromAllowanceDebitWordE σ I)) I := by
  unfold transferFromReceiverCreditNat transferFromTailReceiverCreditNatE
  rw [transferFromReceiverBalanceWord_init hacc]

theorem transferFromReceiverCreditWord_init {acc : Account}
    (hacc : σ.get? I.codeOwner = some acc) :
    transferFromReceiverCreditWord (initState σ σ₀ g A I) I =
      transferFromTailReceiverCreditWordE (sstoreAccountMap I.codeOwner σ (transferFromAllowanceSlotI I)
          (transferFromAllowanceDebitWordE σ I)) I := by
  unfold transferFromReceiverCreditWord transferFromTailReceiverCreditWordE
  rw [transferFromReceiverCreditNat_init hacc]

theorem transferFromPostMap_init {acc : Account} (hacc : σ.get? I.codeOwner = some acc) :
    (transferFromPostState (initState σ σ₀ g A I) I).accountMap =
      sstoreAccountMap I.codeOwner
        (sstoreAccountMap I.codeOwner (sstoreAccountMap I.codeOwner σ (transferFromAllowanceSlotI I)
          (transferFromAllowanceDebitWordE σ I))
          (transferFromSenderBalanceSlot I)
          (transferFromTailSenderDebitWordE (sstoreAccountMap I.codeOwner σ (transferFromAllowanceSlotI I)
          (transferFromAllowanceDebitWordE σ I)) I))
        (transferFromReceiverBalanceSlot I)
        (transferFromTailReceiverCreditWordE (sstoreAccountMap I.codeOwner σ (transferFromAllowanceSlotI I)
          (transferFromAllowanceDebitWordE σ I)) I) := by
  unfold transferFromPostState transferFromPostSlots
  rw [setStorage_initState_accountMap hacc, transferFromSenderSlots_init hacc,
    transferFromReceiverCreditWord_init hacc, sstoreAccountMap_of_get? hacc,
    sstoreAccountMap_insert_storage, sstoreAccountMap_insert_storage]

end InitRel

end OpenZeppelinBench.ERC6909
