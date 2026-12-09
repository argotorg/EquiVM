import Reasoning.Storage
import Reasoning.WordArithmetic
import Examples.BlindAuction.Beneficiary
import Examples.BlindAuction.Ended
import Examples.BlindAuction.Storage
import Reasoning.SteleBody
import Reasoning.ExternalCall

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace BlindAuction

/-! ## `auctionEnd()` local bridge facts -/

def auctionEndTimestampWord (I : ExecutionEnv) : UInt256 :=
  UInt256.ofNat I.header.timestamp

def auctionEndRevealEndWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨2⟩ ⟨0⟩)

def auctionEndBeneficiaryRawWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨0⟩ ⟨0⟩)

def auctionEndBeneficiaryWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.land (auctionEndBeneficiaryRawWord σ I) solcAddrMask

def auctionEndHighestBidderRawWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨5⟩ ⟨0⟩)

def auctionEndWinnerWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.land (auctionEndHighestBidderRawWord σ I) solcAddrMask

def auctionEndHighestBidWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨6⟩ ⟨0⟩)

def auctionEndEndedRawWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨3⟩ ⟨0⟩)

def auctionEndEndedWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.land (auctionEndEndedRawWord σ I) ⟨255⟩

def auctionEndSetEndedWord (old : UInt256) : UInt256 :=
  UInt256.lor (UInt256.land old (UInt256.lnot ⟨255⟩)) ⟨1⟩

def auctionEndAfterEndedMap (σ : AccountMap) (I : ExecutionEnv) : AccountMap :=
  sstoreAccountMap I.codeOwner σ ⟨3⟩ (auctionEndSetEndedWord (auctionEndEndedRawWord σ I))

def auctionEndedTopic : UInt256 :=
  ⟨0xdaec4582d5d9595688c8c98545fdd1c696d41c6aeaeb636737e84ed2f5c00eda⟩

def auctionEndEventMemWinner (σ : AccountMap) (I : ExecutionEnv) : ByteArray :=
  (UInt256.toByteArray (auctionEndWinnerWord σ I)).write 0 solcFreePtrMem 128 32

def auctionEndEventMem (σ : AccountMap) (I : ExecutionEnv) : ByteArray :=
  (UInt256.toByteArray (auctionEndHighestBidWord σ I)).write 0
    (auctionEndEventMemWinner σ I) 160 32

/-- The storage map after `ended = true`. -/
def auctionEndEndedSlots (s : SlotMap) : SlotMap :=
  s.store ⟨3⟩ (auctionEndSetEndedWord (s.load ⟨3⟩))

/-- The `ended` flag of a slot map (the low byte of slot 3). -/
def auctionEndEndedOf (s : SlotMap) : UInt256 :=
  UInt256.land (s.load ⟨3⟩) ⟨255⟩

/-- The `beneficiary` word of a slot map. -/
def auctionEndBeneficiaryOf (s : SlotMap) : UInt256 :=
  UInt256.land (s.load ⟨0⟩) solcAddrMask

def auctionEndCallStore (success : Bool) (out : ByteArray) : Store :=
  ((∅ : Store).insert "success" (.bool success)).insert "_data" (.bytes out)

theorem auctionEndEventMemWinner_size (σ : AccountMap) (I : ExecutionEnv) :
    (auctionEndEventMemWinner σ I).size = 160 := by
  simpa [auctionEndEventMemWinner, solcReturnMem] using
    solcReturnMem_size (auctionEndWinnerWord σ I)

theorem auctionEndEventMem_size (σ : AccountMap) (I : ExecutionEnv) :
    (auctionEndEventMem σ I).size = 192 := by
  unfold auctionEndEventMem
  rw [toByteArray_write_eq _ _ 160 (by rw [auctionEndEventMemWinner_size])
      (by rw [auctionEndEventMemWinner_size]; exact lt_usize _ (by norm_num)),
    ByteArray.size_append, ByteArray.size_append, auctionEndEventMemWinner_size,
    zeroes_ofNat_size _ (by norm_num), toByteArray_size]

theorem auctionEndEventMem_read64 (σ : AccountMap) (I : ExecutionEnv) :
    (auctionEndEventMem σ I).readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩ := by
  unfold auctionEndEventMem
  rw [write32_read_below _ _ 160 64 (by rw [toByteArray_size])
    (by rw [auctionEndEventMemWinner_size]) (by omega)]
  simpa [auctionEndEventMemWinner, solcReturnMem] using
    solcReturnMem_read64 (auctionEndWinnerWord σ I)

theorem auctionEndEventMem_mload64 (σ : AccountMap) (I : ExecutionEnv) :
    (if (⟨64⟩ : UInt256).toNat ≥ (auctionEndEventMem σ I).size then ⟨0⟩
     else UInt256.ofNat
       (fromByteArrayBigEndian ((auctionEndEventMem σ I).readWithPadding
         (⟨64⟩ : UInt256).toNat 32))) = ⟨128⟩ :=
  mloadFreePtrValue (by rw [auctionEndEventMem_size]; decide)
    (auctionEndEventMem_read64 σ I)


theorem auctionEndCallStore_success_get (success : Bool) (out : ByteArray) :
    (auctionEndCallStore success out)["success"]? = some (.bool success) := by
  change (auctionEndCallStore success out).get? "success" = some (.bool success)
  unfold auctionEndCallStore
  rw [store_get_ne]
  · exact store_get_self _ _ _
  · decide

section Stele

variable {evm₀ : EVM.State}

theorem evalExpr_auctionEnd_revealEnd (hex : CodeOwnerExists evm₀) (s : SlotMap) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := ∅ }
      (evm₀.setStorage s) (.storage revealEndRef) =
        .ok (.int (Int.ofNat (s.load ⟨2⟩).toNat)) := by
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .int uint256Int) (hbase := by simp)
    (her := by simp [evalStorageRef, evalStorageRefSteps, revealEndRef, EvalResult.bind,
      pure, bind])
    (hty := by decide) (hloc := blindAuctionConfig_storage_revealEnd),
    storage_setStorage hex]
  exact congrArg EvalResult.ok (storageLocLoad_uint256 s ⟨2⟩)

theorem evalExpr_auctionEnd_beneficiary (hex : CodeOwnerExists evm₀) (s : SlotMap) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := ∅ }
      (evm₀.setStorage s) (.storage beneficiaryRef) =
        .ok (.address (AccountAddress.ofNat (auctionEndBeneficiaryOf s).toNat)) := by
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .address) (hbase := by simp)
    (her := by simp [evalStorageRef, evalStorageRefSteps, beneficiaryRef, EvalResult.bind,
      pure, bind])
    (hty := by decide) (hloc := blindAuctionConfig_storage_beneficiary),
    storage_setStorage hex]
  exact congrArg EvalResult.ok (storageLocLoad_address_offset0 s ⟨0⟩)

theorem evalExpr_auctionEnd_highestBid (hex : CodeOwnerExists evm₀) (s : SlotMap) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := ∅ }
      (evm₀.setStorage s) (.storage highestBidRef) =
        .ok (.int (Int.ofNat (s.load ⟨6⟩).toNat)) := by
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .int uint256Int) (hbase := by simp)
    (her := by simp [evalStorageRef, evalStorageRefSteps, highestBidRef, EvalResult.bind,
      pure, bind])
    (hty := by decide) (hloc := blindAuctionConfig_storage_highestBid),
    storage_setStorage hex]
  exact congrArg EvalResult.ok (storageLocLoad_uint256 s ⟨6⟩)

theorem evalExpr_auctionEnd_ended (hex : CodeOwnerExists evm₀) (s : SlotMap) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := ∅ }
      (evm₀.setStorage s) (.storage endedRef) =
        .ok (storageLocLoad s (boolOffset0Loc ⟨3⟩)) := by
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .bool) (hbase := by simp)
    (her := by simp [evalStorageRef, evalStorageRefSteps, endedRef, EvalResult.bind, pure, bind])
    (hty := by decide) (hloc := blindAuctionConfig_storage_ended),
    storage_setStorage hex]
  rfl

theorem evalExpr_auctionEnd_time_true (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (htime : (s.load ⟨2⟩).toNat <
      (UInt256.ofNat evm₀.executionEnv.header.timestamp).toNat) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := ∅ }
      (evm₀.setStorage s) (.binary .gt now (.storage revealEndRef)) =
        .ok (.bool true) := by
  simp only [evalExpr?, now, envValue, evalExpr_auctionEnd_revealEnd hex, bind,
    EvalResult.bind, pure, setStorage_executionEnv]
  simpa [evalBinaryOp?, UInt256.toNat] using htime

theorem evalExpr_auctionEnd_time_false (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (htime : (UInt256.ofNat evm₀.executionEnv.header.timestamp).toNat ≤
      (s.load ⟨2⟩).toNat) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := ∅ }
      (evm₀.setStorage s) (.binary .gt now (.storage revealEndRef)) =
        .ok (.bool false) := by
  simp only [evalExpr?, now, envValue, evalExpr_auctionEnd_revealEnd hex, bind,
    EvalResult.bind, pure, setStorage_executionEnv]
  simpa [evalBinaryOp?, UInt256.toNat] using htime

theorem evalExpr_auctionEnd_not_ended_true (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (hzero : auctionEndEndedOf s = ⟨0⟩) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := ∅ }
      (evm₀.setStorage s) (.unary .not (.storage endedRef)) = .ok (.bool true) := by
  rw [evalExpr?, evalExpr_auctionEnd_ended hex,
    storageLocLoad_bool_offset0_false s ⟨3⟩ hzero]
  rfl

theorem evalExpr_auctionEnd_not_ended_false (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (hnz : auctionEndEndedOf s ≠ ⟨0⟩) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := ∅ }
      (evm₀.setStorage s) (.unary .not (.storage endedRef)) = .ok (.bool false) := by
  rw [evalExpr?, evalExpr_auctionEnd_ended hex,
    storageLocLoad_bool_offset0_true s ⟨3⟩ hnz]
  rfl

theorem evalExpr_auctionEnd_emptyBytes (evm : EVM.State) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := ∅ } evm
      (.newBytes (.intLit 0)) = .ok (.bytes ByteArray.empty) := by
  simp [evalExpr?, pure, bind, EvalResult.bind]
  rfl

theorem evalExpr_auctionEnd_success (evm : EVM.State) (success : Bool) (out : ByteArray) :
    evalExpr? blindAuctionConfig
      { contract := blindAuctionContract, locals := auctionEndCallStore success out } evm
      (.var "success") = .ok (.bool success) := by
  rw [evalExpr?]
  simp [EvalResult.ofOption, auctionEndCallStore_success_get]

theorem auctionEndAssignEnded (hex : CodeOwnerExists evm₀) (s : SlotMap) :
    assignStorageRef? blindAuctionConfig { contract := blindAuctionContract, locals := ∅ }
      (evm₀.setStorage s) .storage endedRef (.bool true) =
        .ok ({ contract := blindAuctionContract, locals := ∅ },
          evm₀.setStorage (auctionEndEndedSlots s)) := by
  apply assignStorageRef_storage_scalar_value (hbackend := rfl)
      (hleaf := Or.inl ⟨_, rfl⟩) (ty := boolSt)
      (hbase := by simp)
      (her := by
        simp [evalStorageRef, evalStorageRefSteps, endedRef, EvalResult.bind, pure, bind])
      (hty := by decide)
      (hloc := blindAuctionConfig_storage_ended)
  exact storageLocStore_threaded hex (storageLocStore_bool_true_offset0 s ⟨3⟩)

theorem blindAuctionAuctionEndBodyReverts_time (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (htime : (UInt256.ofNat evm₀.executionEnv.header.timestamp).toNat ≤
      (s.load ⟨2⟩).toNat) :
    ExecTransitionBody blindAuctionConfig blindAuctionContract (evm₀.setStorage s) ∅
      auctionEndTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  unfold auctionEndTransition
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true (by simpa using hwv))) ?_
  exact ExecBlock.consRevert (ExecStmt.requireFalse (evalExpr_auctionEnd_time_false hex s htime))

theorem blindAuctionAuctionEndBodyReverts_ended (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (htime : (s.load ⟨2⟩).toNat <
      (UInt256.ofNat evm₀.executionEnv.header.timestamp).toNat)
    (hnz : auctionEndEndedOf s ≠ ⟨0⟩) :
    ExecTransitionBody blindAuctionConfig blindAuctionContract (evm₀.setStorage s) ∅
      auctionEndTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  unfold auctionEndTransition
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true (by simpa using hwv))) ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalExpr_auctionEnd_time_true hex s htime)) ?_
  exact ExecBlock.consRevert
    (ExecStmt.requireFalse (evalExpr_auctionEnd_not_ended_false hex s hnz))

theorem blindAuctionAuctionEndBodyReverts_callFailure (hex : CodeOwnerExists evm₀)
    (s : SlotMap) (evm' : EVM.State) (out : ByteArray)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (htime : (s.load ⟨2⟩).toNat <
      (UInt256.ofNat evm₀.executionEnv.header.timestamp).toNat)
    (hended : auctionEndEndedOf s = ⟨0⟩)
    (hcall :
      callViaEVM (evm₀.setStorage (auctionEndEndedSlots s))
        (EVM.address
          (AccountAddress.ofNat (auctionEndBeneficiaryOf (auctionEndEndedSlots s)).toNat))
        (Int.ofNat ((auctionEndEndedSlots s).load ⟨6⟩).toNat)
        ByteArray.empty (false, evm', out))
    (hperm : evm₀.executionEnv.perm = true) :
    ExecTransitionBody blindAuctionConfig blindAuctionContract (evm₀.setStorage s) ∅
      auctionEndTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  unfold auctionEndTransition
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true (by simpa using hwv))) ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalExpr_auctionEnd_time_true hex s htime)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_auctionEnd_not_ended_true hex s hended)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (by simpa using hperm))
      (by simp [evalExpr?, pure]) (auctionEndAssignEnded hex s)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.lowLevelCallFailure (hperm := Or.inr (by simpa using hperm))
      (evalExpr_auctionEnd_beneficiary hex _)
      (evalExpr_auctionEnd_highestBid hex _)
      (evalExpr_auctionEnd_emptyBytes _) hcall) ?_
  exact ExecBlock.consRevert (ExecStmt.requireFalse (evalExpr_auctionEnd_success evm' false out))

/-- Static mode: the body halts at the `ended` write. -/
theorem blindAuctionAuctionEndBodyStatic (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (htime : (s.load ⟨2⟩).toNat <
      (UInt256.ofNat evm₀.executionEnv.header.timestamp).toNat)
    (hended : auctionEndEndedOf s = ⟨0⟩)
    (hperm : evm₀.executionEnv.perm = false) :
    ExecTransitionBody blindAuctionConfig blindAuctionContract (evm₀.setStorage s) ∅
      auctionEndTransition.body .staticViolation := by
  refine ExecFuncBody.execBlockStatic ?_
  unfold auctionEndTransition
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true (by simpa using hwv))) ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalExpr_auctionEnd_time_true hex s htime)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_auctionEnd_not_ended_true hex s hended)) ?_
  exact ExecBlock.consStatic
    (ExecStmt.assignStatic (by simp [evalExpr?, pure]) (auctionEndAssignEnded hex s)
      (by simpa using hperm))

theorem blindAuctionAuctionEndBodyReturns_callSuccess (hex : CodeOwnerExists evm₀)
    (s : SlotMap) (evm' : EVM.State) (out : ByteArray)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (htime : (s.load ⟨2⟩).toNat <
      (UInt256.ofNat evm₀.executionEnv.header.timestamp).toNat)
    (hended : auctionEndEndedOf s = ⟨0⟩)
    (hcall :
      callViaEVM (evm₀.setStorage (auctionEndEndedSlots s))
        (EVM.address
          (AccountAddress.ofNat (auctionEndBeneficiaryOf (auctionEndEndedSlots s)).toNat))
        (Int.ofNat ((auctionEndEndedSlots s).load ⟨6⟩).toNat)
        ByteArray.empty (true, evm', out))
    (hperm : evm₀.executionEnv.perm = true) :
    ExecTransitionBody blindAuctionConfig blindAuctionContract (evm₀.setStorage s) ∅
      auctionEndTransition.body
      (.returned { contract := blindAuctionContract, locals := auctionEndCallStore true out }
        evm' none) := by
  refine ExecFuncBody.execBlockOK ?_
  unfold auctionEndTransition
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true (by simpa using hwv))) ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalExpr_auctionEnd_time_true hex s htime)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_auctionEnd_not_ended_true hex s hended)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (by simpa using hperm))
      (by simp [evalExpr?, pure]) (auctionEndAssignEnded hex s)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.lowLevelCallSuccess (hperm := Or.inr (by simpa using hperm))
      (evalExpr_auctionEnd_beneficiary hex _)
      (evalExpr_auctionEnd_highestBid hex _)
      (evalExpr_auctionEnd_emptyBytes _) hcall) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_auctionEnd_success evm' true out)) ?_
  exact ExecBlock.nil

end Stele

section Boundary

variable {σ : AccountMap} {I : ExecutionEnv} {acc : Account}

theorem auctionEndAfterEndedMap_eq (hacc : σ.get? I.codeOwner = some acc) :
    auctionEndAfterEndedMap σ I =
      σ.insert I.codeOwner { acc with storage := auctionEndEndedSlots acc.storage } := by
  unfold auctionEndAfterEndedMap
  rw [show auctionEndEndedRawWord σ I = solcSlotWord σ I ⟨3⟩ from rfl,
    solcSlotWord_of_get? hacc, sstoreAccountMap_of_get? hacc]
  rfl

theorem auctionEndBeneficiaryWord_insert (s : SlotMap) :
    auctionEndBeneficiaryWord (σ.insert I.codeOwner { acc with storage := s }) I =
      auctionEndBeneficiaryOf s := by
  rw [auctionEndBeneficiaryWord, show auctionEndBeneficiaryRawWord
      (σ.insert I.codeOwner { acc with storage := s }) I =
      solcSlotWord (σ.insert I.codeOwner { acc with storage := s }) I ⟨0⟩ from rfl,
    solcSlotWord_insert_storage]
  rfl

theorem auctionEndHighestBidWord_insert (s : SlotMap) :
    auctionEndHighestBidWord (σ.insert I.codeOwner { acc with storage := s }) I =
      s.load ⟨6⟩ :=
  solcSlotWord_insert_storage σ I acc s ⟨6⟩

end Boundary

theorem blindAuctionX_auctionEnd_nonpayable {σ σ₀ A I} {g : Sat256}
    (hwv : I.weiValue ≠ ⟨0⟩)
    (hreach : ∃ k C, RD blindAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨256⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev blindAuctionBytecode g (initState σ σ₀ g A I) := by
  obtain ⟨_, _, rd256⟩ := hreach
  have rd264 := evm_run rd256 with [
    jumpdest, callvalue, dup1, iszero, push2 ⟨267⟩,
    jumpiNT (isZero_eq_zero_of_ne hwv)]
  exact rd264.revertStub (by decide) (by decide) (by decide)
    (by simp only [List.length_cons, List.length_nil]; omega)

theorem blindAuctionX_auctionEndToBody {σ σ₀ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD blindAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨256⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD blindAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨566⟩ [⟨276⟩, blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, rd256⟩ := hreach
  exact ⟨_, _, evm_run rd256 with [
    jumpdest, callvalue, dup1, iszero, push2 ⟨267⟩,
    jumpiT (by rw [hwv]; decide) (by jump_dest),
    jumpdest, pop, push2 ⟨276⟩, push2 ⟨566⟩, jump (by jump_dest)]⟩

def auctionEndTimeRevertMem (arg errSel : UInt256) : ByteArray :=
  (UInt256.toByteArray arg).write 0 (solcReturnMem errSel) 132 32

theorem auctionEndTimeRevertMem_size (arg errSel : UInt256) :
    (auctionEndTimeRevertMem arg errSel).size = 164 := by
  unfold auctionEndTimeRevertMem
  rw [write32_eq _ _ 132 (by rw [toByteArray_size])
      (by rw [solcReturnMem_size]; omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract,
    ByteArray.size_extract, solcReturnMem_size, toByteArray_size]
  rw [show ((solcReturnMem errSel).extract (132 + 32) 160).size = 0 by
    rw [ByteArray.size_extract, solcReturnMem_size]
    norm_num]
  omega

theorem auctionEndTimeRevertMem_mload64 (arg errSel : UInt256) :
    (if (⟨64⟩ : UInt256).toNat ≥ (auctionEndTimeRevertMem arg errSel).size then ⟨0⟩
     else UInt256.ofNat
       (fromByteArrayBigEndian ((auctionEndTimeRevertMem arg errSel).readWithPadding
         (⟨64⟩ : UInt256).toNat 32))) = ⟨128⟩ :=
  mloadFreePtrValue (by rw [auctionEndTimeRevertMem_size]; decide) (by
    unfold auctionEndTimeRevertMem
    rw [write32_read_below _ _ 132 64 (by rw [toByteArray_size])
      (by rw [solcReturnMem_size]; omega) (by omega)]
    exact solcReturnMem_read64 errSel)

theorem blindAuctionX_auctionEnd_timeRevert {σ σ₀ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD blindAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨256⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (htime : (auctionEndTimestampWord I).toNat ≤ (auctionEndRevealEndWord σ I).toNat) :
    RDrev blindAuctionBytecode g (initState σ σ₀ g A I) := by
  obtain ⟨_, _, rd566⟩ := blindAuctionX_auctionEndToBody
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g) hwv hreach
  have rd569 := evm_run rd566 with [jumpdest, push1 ⟨2⟩]
  obtain ⟨_, _, rd570₀⟩ := rd569.sload (by decide) (by evm_ov)
  obtain ⟨_, _, rd570⟩ : ∃ k C, RD blindAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨570⟩
      [auctionEndRevealEndWord σ I, ⟨276⟩, blindAuctionSelWord I] solcFreePtrMem
      (UInt256.ofNat 3) ByteArray.empty σ k C := by
    exact ⟨_, _, by simpa [auctionEndRevealEndWord, initState] using rd570₀⟩
  have hgt : UInt256.gt (auctionEndTimestampWord I) (auctionEndRevealEndWord σ I) = ⟨0⟩ :=
    ugt_zero htime
  have rd571dup := evm_run rd570 with [dup1]
  have rd572 := RD.timestamp rd571dup (by decide) (by evm_ov)
  have rd573₀ := evm_run rd572 with [gt]
  have rd573 := rd573₀
  rw [show UInt256.gt (UInt256.ofNat I.header.timestamp) (auctionEndRevealEndWord σ I) =
      ⟨0⟩ from by simpa [auctionEndTimestampWord] using hgt] at rd573
  have rd577 := evm_run rd573 with [push2 ⟨609⟩, jumpiNT (by decide)]
  let errSel : UInt256 := UInt256.shiftLeft (⟨0x0a8d68c9⟩ : UInt256) ⟨226⟩
  have rd590 := evm_run rd577 with [
    push1 ⟨64⟩,
    raw mload 0 ⟨128⟩ (UInt256.ofNat 3) (by decide)
      mem_cost solcFreePtrMem_mload64 (by decide) (by evm_ov),
    push4 ⟨0x0a8d68c9⟩, push1 ⟨226⟩, shl, dup2,
    raw mstore 6 (solcReturnMem errSel) (UInt256.ofNat 5) (by decide)
      mem_cost
      (by rw [show (⟨128⟩ : UInt256).toNat = 128 from by decide]; rfl)
      (by decide) (by evm_ov)]
  have rd600 := evm_run rd590 with [
    push1 ⟨4⟩, dup2, add, dup3, swap1,
    raw mstore 3 (auctionEndTimeRevertMem (auctionEndRevealEndWord σ I) errSel)
      (UInt256.ofNat 6) (by decide) mem_cost (by rfl) (by decide) (by evm_ov),
    push1 ⟨36⟩, add, jumpdest]
  have rd608 := evm_run rd600 with [
    push1 ⟨64⟩,
    raw mload 0 ⟨128⟩ (UInt256.ofNat 6) (by decide)
      mem_cost (auctionEndTimeRevertMem_mload64 (auctionEndRevealEndWord σ I) errSel)
      (by decide) (by evm_ov),
    dup1, swap2, sub, swap1]
  exact rd608.rev 0 (by decide) mem_cost (by evm_ov)

theorem blindAuctionX_auctionEnd_afterTime {σ σ₀ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD blindAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨256⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (htime : (auctionEndRevealEndWord σ I).toNat < (auctionEndTimestampWord I).toNat) :
    ∃ k C, RD blindAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨609⟩
      [auctionEndRevealEndWord σ I, ⟨276⟩, blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, rd566⟩ := blindAuctionX_auctionEndToBody
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g) hwv hreach
  have rd569 := evm_run rd566 with [jumpdest, push1 ⟨2⟩]
  obtain ⟨_, _, rd570₀⟩ := rd569.sload (by decide) (by evm_ov)
  obtain ⟨_, _, rd570⟩ : ∃ k C, RD blindAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨570⟩
      [auctionEndRevealEndWord σ I, ⟨276⟩, blindAuctionSelWord I] solcFreePtrMem
      (UInt256.ofNat 3) ByteArray.empty σ k C := by
    exact ⟨_, _, by simpa [auctionEndRevealEndWord, initState] using rd570₀⟩
  have hgt : UInt256.gt (auctionEndTimestampWord I) (auctionEndRevealEndWord σ I) = ⟨1⟩ :=
    ugt_one htime
  have rd571dup := evm_run rd570 with [dup1]
  have rd572 := RD.timestamp rd571dup (by decide) (by evm_ov)
  have rd573₀ := evm_run rd572 with [gt]
  have rd573 := rd573₀
  rw [show UInt256.gt (UInt256.ofNat I.header.timestamp) (auctionEndRevealEndWord σ I) =
      ⟨1⟩ from by simpa [auctionEndTimestampWord] using hgt] at rd573
  exact ⟨_, _, evm_run rd573 with [push2 ⟨609⟩, jumpiT one_ne_zero_uint (by jump_dest)]⟩

theorem blindAuctionX_auctionEnd_endedRevert {σ σ₀ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD blindAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨256⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (htime : (auctionEndRevealEndWord σ I).toNat < (auctionEndTimestampWord I).toNat)
    (hended : auctionEndEndedWord σ I ≠ ⟨0⟩) :
    RDrev blindAuctionBytecode g (initState σ σ₀ g A I) := by
  obtain ⟨_, _, rd609⟩ := blindAuctionX_auctionEnd_afterTime
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g) hwv hreach htime
  have rd612 := evm_run rd609 with [jumpdest, push1 ⟨3⟩]
  obtain ⟨_, _, rd613₀⟩ := rd612.sload (by decide) (by evm_ov)
  obtain ⟨_, _, rd613⟩ : ∃ k C, RD blindAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨613⟩
      [auctionEndEndedRawWord σ I, auctionEndRevealEndWord σ I, ⟨276⟩,
        blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
    exact ⟨_, _, by simpa [auctionEndEndedRawWord, initState] using rd613₀⟩
  have rd617₀ := evm_run rd613 with [push1 ⟨255⟩, and, iszero]
  have rd617 := rd617₀
  have hmask : UInt256.land ⟨255⟩ (auctionEndEndedRawWord σ I) =
      auctionEndEndedWord σ I := by
    rw [Reasoning.Theory.u256_land_comm ⟨255⟩ (auctionEndEndedRawWord σ I)]
    rfl
  rw [hmask, isZero_eq_zero_of_ne hended] at rd617
  have rd621 := evm_run rd617 with [push2 ⟨645⟩, jumpiNT (by decide)]
  let errSel : UInt256 := UInt256.shiftLeft (⟨0x0c39fb9f⟩ : UInt256) ⟨227⟩
  have rd634 := evm_run rd621 with [
    push1 ⟨64⟩,
    raw mload 0 ⟨128⟩ (UInt256.ofNat 3) (by decide)
      mem_cost solcFreePtrMem_mload64 (by decide) (by evm_ov),
    push4 ⟨0x0c39fb9f⟩, push1 ⟨227⟩, shl, dup2,
    raw mstore 6 (solcReturnMem errSel) (UInt256.ofNat 5) (by decide)
      mem_cost
      (by rw [show (⟨128⟩ : UInt256).toNat = 128 from by decide]; rfl)
      (by decide) (by evm_ov)]
  have rd644 := evm_run rd634 with [
    push1 ⟨4⟩, add, push1 ⟨64⟩,
    raw mload 0 ⟨128⟩ (UInt256.ofNat 5) (by decide)
      mem_cost (solcReturnMem_mload64 errSel) (by decide) (by evm_ov),
    dup1, swap2, sub, swap1]
  exact rd644.rev 0 (by decide) mem_cost (by evm_ov)

theorem blindAuctionX_auctionEnd_afterNotEnded {σ σ₀ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD blindAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨256⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (htime : (auctionEndRevealEndWord σ I).toNat < (auctionEndTimestampWord I).toNat)
    (hended : auctionEndEndedWord σ I = ⟨0⟩) :
    ∃ k C, RD blindAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨645⟩
      [auctionEndRevealEndWord σ I, ⟨276⟩, blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, rd609⟩ := blindAuctionX_auctionEnd_afterTime
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g) hwv hreach htime
  have rd612 := evm_run rd609 with [jumpdest, push1 ⟨3⟩]
  obtain ⟨_, _, rd613₀⟩ := rd612.sload (by decide) (by evm_ov)
  obtain ⟨_, _, rd613⟩ : ∃ k C, RD blindAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨613⟩
      [auctionEndEndedRawWord σ I, auctionEndRevealEndWord σ I, ⟨276⟩,
        blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
    exact ⟨_, _, by simpa [auctionEndEndedRawWord, initState] using rd613₀⟩
  have rd617₀ := evm_run rd613 with [push1 ⟨255⟩, and, iszero]
  have rd617 := rd617₀
  have hmask : UInt256.land ⟨255⟩ (auctionEndEndedRawWord σ I) =
      auctionEndEndedWord σ I := by
    rw [Reasoning.Theory.u256_land_comm ⟨255⟩ (auctionEndEndedRawWord σ I)]
    rfl
  rw [hmask, hended, show UInt256.isZero (⟨0⟩ : UInt256) = ⟨1⟩ from by decide] at rd617
  exact ⟨_, _, evm_run rd617 with [push2 ⟨645⟩, jumpiT one_ne_zero_uint (by jump_dest)]⟩

theorem blindAuctionX_auctionEnd_afterStoreAndLog {σ σ₀ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD blindAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨256⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (htime : (auctionEndRevealEndWord σ I).toNat < (auctionEndTimestampWord I).toNat)
    (hended : auctionEndEndedWord σ I = ⟨0⟩) :
    (I.perm = true ∧
    ∃ k C, RD blindAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨733⟩
      [auctionEndRevealEndWord σ I, ⟨276⟩, blindAuctionSelWord I]
      (auctionEndEventMem σ I) (UInt256.ofNat 6) ByteArray.empty
      (auctionEndAfterEndedMap σ I) k C) ∨
      (I.perm = false ∧ RDstatic blindAuctionBytecode g (initState σ σ₀ g A I)) := by
  obtain ⟨_, _, rd645⟩ := blindAuctionX_auctionEnd_afterNotEnded
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g) hwv hreach htime hended
  have rd648 := evm_run rd645 with [jumpdest, push1 ⟨5⟩]
  obtain ⟨_, _, rd649₀⟩ := rd648.sload (by decide) (by evm_ov)
  obtain ⟨_, _, rd649⟩ : ∃ k C, RD blindAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨649⟩
      [auctionEndHighestBidderRawWord σ I, auctionEndRevealEndWord σ I, ⟨276⟩,
        blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
    exact ⟨_, _, by simpa [auctionEndHighestBidderRawWord, initState] using rd649₀⟩
  have rd651 := evm_run rd649 with [push1 ⟨6⟩]
  obtain ⟨_, _, rd652₀⟩ := rd651.sload (by decide) (by evm_ov)
  obtain ⟨_, _, rd652⟩ : ∃ k C, RD blindAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨652⟩
      [auctionEndHighestBidWord σ I, auctionEndHighestBidderRawWord σ I,
        auctionEndRevealEndWord σ I, ⟨276⟩, blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
    exact ⟨_, _, by simpa [auctionEndHighestBidWord, initState] using rd652₀⟩
  have rd656 := evm_run rd652 with [
    push1 ⟨64⟩, dup1,
    raw mload 0 ⟨128⟩ (UInt256.ofNat 3) (by decide)
      mem_cost solcFreePtrMem_mload64 (by decide) (by evm_ov)]
  have rd667₀ := evm_run rd656 with [
    push1 ⟨1⟩, push1 ⟨1⟩, push1 ⟨160⟩, shl, sub, swap1, swap4, and]
  have rd667 := rd667₀
  have haddrMask : UInt256.sub (UInt256.shiftLeft (⟨1⟩ : UInt256) ⟨160⟩) ⟨1⟩ =
      solcAddrMask := by
    decide
  rw [haddrMask] at rd667
  have rd669 := evm_run rd667 with [
    dup4,
    raw mstore 6 (auctionEndEventMemWinner σ I) (UInt256.ofNat 5) (by decide)
      mem_cost (by rfl) (by decide) (by evm_ov)]
  have rd677 := evm_run rd669 with [
    push1 ⟨32⟩, dup4, add, swap2, swap1, swap2,
    raw mstore 3 (auctionEndEventMem σ I) (UInt256.ofNat 6) (by decide)
      mem_cost (by rfl) (by decide) (by evm_ov)]
  have rd711 := rd677.pushConst auctionEndedTopic (width := 32) (op := .PUSH32)
    (by decide) (by decide) (by evm_ov)
  have rd719 := evm_run rd711 with [
    swap2, add, push1 ⟨64⟩,
    raw mload 0 ⟨128⟩ (UInt256.ofNat 6) (by decide)
      mem_cost (auctionEndEventMem_mload64 σ I) (by decide) (by evm_ov),
    dup1, swap2, sub, swap1]
  have hlen64 : ((⟨128⟩ : UInt256) + ⟨64⟩).sub ⟨128⟩ = ⟨64⟩ := by
    decide
  have rd719' := rd719
  rw [hlen64] at rd719'
  by_cases hperm : I.perm = true
  swap
  · exact Or.inr ⟨by simpa using hperm,
      rd719'.log1Static (by simpa using hperm) (by decide) (by evm_ov)⟩
  refine Or.inl ⟨hperm, ?_⟩
  have rd720 := RD.log1 0 (UInt256.ofNat 6) rd719' (by decide) hperm
    (by
      simp [M]
      native_decide)
    (by decide) (by evm_ov)
  have rd723 := evm_run rd720 with [push1 ⟨3⟩, dup1]
  obtain ⟨_, _, rd724₀⟩ := rd723.sload (by decide) (by evm_ov)
  obtain ⟨_, _, rd724⟩ : ∃ k C, RD blindAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨724⟩
      [auctionEndEndedRawWord σ I, ⟨3⟩, auctionEndRevealEndWord σ I, ⟨276⟩,
        blindAuctionSelWord I]
      (auctionEndEventMem σ I) (UInt256.ofNat 6) ByteArray.empty σ k C := by
    exact ⟨_, _, by simpa [auctionEndEndedRawWord, initState] using rd724₀⟩
  have rd728₀ := evm_run rd724 with [push1 ⟨255⟩, not, and, push1 ⟨1⟩]
  have rd728 := rd728₀
  have hland : UInt256.land (UInt256.lnot ⟨255⟩) (auctionEndEndedRawWord σ I) =
      UInt256.land (auctionEndEndedRawWord σ I) (UInt256.lnot ⟨255⟩) := by
    exact Reasoning.Theory.u256_land_comm (UInt256.lnot ⟨255⟩) (auctionEndEndedRawWord σ I)
  rw [hland] at rd728
  have rd731₀ := RD.or rd728 (by decide) (by evm_ov)
  have rd731 := rd731₀
  have hlor : UInt256.lor ⟨1⟩
        (UInt256.land (auctionEndEndedRawWord σ I) (UInt256.lnot ⟨255⟩)) =
      auctionEndSetEndedWord (auctionEndEndedRawWord σ I) := by
    unfold auctionEndSetEndedWord
    exact u256_lor_comm ⟨1⟩
      (UInt256.land (auctionEndEndedRawWord σ I) (UInt256.lnot ⟨255⟩))
  rw [hlor] at rd731
  have rd732 := evm_run rd731 with [swap1]
  obtain ⟨_, _, rd733₀⟩ := rd732.sstore hperm (by decide) (by evm_ov)
  exact ⟨_, _, by simpa [auctionEndAfterEndedMap] using rd733₀⟩

theorem blindAuctionX_auctionEnd_toCall {σ σ₀ A I} {g : Sat256}
    (hperm : I.perm = true) (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD blindAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨256⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (htime : (auctionEndRevealEndWord σ I).toNat < (auctionEndTimestampWord I).toNat)
    (hended : auctionEndEndedWord σ I = ⟨0⟩) :
    ∃ gasArg k C, RD blindAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨766⟩
      [gasArg, auctionEndBeneficiaryWord (auctionEndAfterEndedMap σ I) I,
        auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I,
        ⟨128⟩, ⟨0⟩, ⟨128⟩, ⟨0⟩, ⟨128⟩,
        auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I,
        auctionEndBeneficiaryWord (auctionEndAfterEndedMap σ I) I,
        ⟨0⟩, auctionEndRevealEndWord σ I, ⟨276⟩, blindAuctionSelWord I]
      (auctionEndEventMem σ I) (UInt256.ofNat 6) ByteArray.empty
      (auctionEndAfterEndedMap σ I) k C := by
  obtain ⟨_, _, rd733⟩ := permSplit_true hperm (blindAuctionX_auctionEnd_afterStoreAndLog
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g)
    hwv hreach htime hended)
  let σa := auctionEndAfterEndedMap σ I
  have rd735 := evm_run rd733 with [push0, dup1]
  obtain ⟨_, _, rd736₀⟩ := rd735.sload (by decide) (by evm_ov)
  obtain ⟨_, _, rd736⟩ : ∃ k C, RD blindAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨736⟩
      [auctionEndBeneficiaryRawWord σa I, ⟨0⟩, auctionEndRevealEndWord σ I, ⟨276⟩,
        blindAuctionSelWord I]
      (auctionEndEventMem σ I) (UInt256.ofNat 6) ByteArray.empty σa k C := by
    exact ⟨_, _, by simpa [σa, auctionEndBeneficiaryRawWord] using rd736₀⟩
  have rd738 := evm_run rd736 with [push1 ⟨6⟩]
  obtain ⟨_, _, rd739₀⟩ := rd738.sload (by decide) (by evm_ov)
  obtain ⟨_, _, rd739⟩ : ∃ k C, RD blindAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨739⟩
      [auctionEndHighestBidWord σa I, auctionEndBeneficiaryRawWord σa I, ⟨0⟩,
        auctionEndRevealEndWord σ I, ⟨276⟩, blindAuctionSelWord I]
      (auctionEndEventMem σ I) (UInt256.ofNat 6) ByteArray.empty σa k C := by
    exact ⟨_, _, by simpa [σa, auctionEndHighestBidWord] using rd739₀⟩
  have rd742 := evm_run rd739 with [
    push1 ⟨64⟩,
    raw mload 0 ⟨128⟩ (UInt256.ofNat 6) (by decide)
      mem_cost (auctionEndEventMem_mload64 σ I) (by decide) (by evm_ov)]
  have rd754₀ := evm_run rd742 with [
    push1 ⟨1⟩, push1 ⟨1⟩, push1 ⟨160⟩, shl, sub, swap1, swap3, and, swap2,
    jumpdest]
  have rd754 := rd754₀
  have haddrMask : UInt256.sub (UInt256.shiftLeft (⟨1⟩ : UInt256) ⟨160⟩) ⟨1⟩ =
      solcAddrMask := by
    decide
  rw [haddrMask] at rd754
  have rd765 := evm_run rd754 with [
    push0, push1 ⟨64⟩,
    raw mload 0 ⟨128⟩ (UInt256.ofNat 6) (by decide)
      mem_cost (auctionEndEventMem_mload64 σ I) (by decide) (by evm_ov),
    dup1, dup4, sub, dup2, dup6, dup8]
  obtain ⟨gasArg, rd766⟩ := rd765.gas (by decide) (by evm_ov)
  exact ⟨gasArg, _, _, by simpa [σa] using rd766⟩

theorem blindAuctionX_auctionEnd_postCallEmpty_toRequire {σ σ₀ A I} {g : Sat256}
    {acc : AccountMap}
    {mem : ByteArray} {aw : UInt256} {k C : ℕ} {z high benef : UInt256}
    (rd : RD blindAuctionBytecode I g (initState σ σ₀ g A I) ⟨767⟩
      [z, ⟨128⟩, high, benef, ⟨0⟩, auctionEndRevealEndWord σ I, ⟨276⟩,
        blindAuctionSelWord I]
      mem aw ByteArray.empty acc k C) :
    ∃ k' C', RD blindAuctionBytecode I g (initState σ σ₀ g A I) ⟨822⟩
      [z, auctionEndRevealEndWord σ I, ⟨276⟩, blindAuctionSelWord I] mem aw
      ByteArray.empty acc k' C' := by
  refine ⟨_, _, evm_run rd with [
    swap3, pop, pop, pop,
    returndatasize, dup1, push0, dup2, eq, push2 ⟨812⟩,
    jumpiT (by decide) (by jump_dest),
    jumpdest, push1 ⟨96⟩, swap2, pop,
    jumpdest, pop, pop, swap1, pop]⟩

theorem blindAuctionX_auctionEnd_postCallNonempty_toRequire {σ σ₀ A I} {g : Sat256}
    {acc : AccountMap}
    {mem : ByteArray} {k C : ℕ} {z high benef : UInt256} {o : ByteArray}
    (rd : RD blindAuctionBytecode I g (initState σ σ₀ g A I) ⟨767⟩
      [z, ⟨128⟩, high, benef, ⟨0⟩, auctionEndRevealEndWord σ I, ⟨276⟩,
        blindAuctionSelWord I]
      mem (UInt256.ofNat 6) o acc k C)
    (hfp : (if (⟨64⟩ : UInt256).toNat ≥ mem.size then ⟨0⟩
        else UInt256.ofNat
          (fromByteArrayBigEndian (mem.readWithPadding (⟨64⟩ : UInt256).toNat 32))) =
        ⟨128⟩)
    (ho0 : o.size ≠ 0) (hosz : o.size < UInt256.size) :
    ∃ mem' aw' k' C', RD blindAuctionBytecode I g (initState σ σ₀ g A I) ⟨822⟩
      [z, auctionEndRevealEndWord σ I, ⟨276⟩, blindAuctionSelWord I] mem' aw' o acc k' C' := by
  let rdsz : UInt256 := UInt256.ofNat o.size
  have hrdsz_toNat : rdsz.toNat = o.size := by
    simpa [rdsz] using UInt256.toNat_ofNat_of_lt hosz
  have hrdsz_ne : rdsz ≠ ⟨0⟩ := by
    intro h
    have hnat : rdsz.toNat = 0 := by rw [h]; rfl
    exact ho0 (by rwa [hrdsz_toNat] at hnat)
  have heq0 : UInt256.eq rdsz (⟨0⟩ : UInt256) = ⟨0⟩ := u256_eq_of_ne hrdsz_ne
  have rd776₀ := evm_run rd with [swap3, pop, pop, pop, returndatasize, dup1, push0, dup2, eq]
  have rd776 := rd776₀
  change UInt256.eq rdsz (⟨0⟩ : UInt256) = ⟨0⟩ at heq0
  rw [show UInt256.ofNat o.size = rdsz from rfl, heq0] at rd776
  have rd780 := evm_run rd776 with [push2 ⟨812⟩, jumpiNT (by decide)]
  let rounded : UInt256 := UInt256.land (UInt256.add rdsz ⟨63⟩) (UInt256.lnot ⟨31⟩)
  let mem2 : ByteArray := (UInt256.toByteArray (UInt256.add ⟨128⟩ rounded)).write 0 mem 64 32
  have rd798 := evm_run rd780 with [
    push1 ⟨64⟩,
    raw mload 0 ⟨128⟩ (UInt256.ofNat 6) (by decide)
      mem_cost hfp (by decide) (by evm_ov),
    swap2, pop, push1 ⟨31⟩, not, push1 ⟨63⟩, returndatasize, add, and, dup3, add,
    push1 ⟨64⟩,
    raw mstore 0 mem2 (UInt256.ofNat 6) (by decide)
      mem_cost (by rfl) (by decide) (by evm_ov)]
  let mem3 : ByteArray := (UInt256.toByteArray rdsz).write 0 mem2 128 32
  have rd801 := evm_run rd798 with [
    returndatasize, dup3,
    raw mstore 0 mem3 (UInt256.ofNat 6) (by decide)
      mem_cost (by rfl) (by decide) (by evm_ov)]
  have rd807 := evm_run rd801 with [returndatasize, push0, push1 ⟨32⟩, dup5, add]
  let copyDest : UInt256 := (⟨128⟩ : UInt256) + ⟨32⟩
  let copyLen : UInt256 := UInt256.ofNat o.size
  have hcopyLen_toNat : copyLen.toNat = o.size := by
    simpa [copyLen] using UInt256.toNat_ofNat_of_lt hosz
  let mem4 : ByteArray := o.write 0 mem3 copyDest.toNat copyLen.toNat
  have rd808 := RD.returndatacopy
    (Cₘ (UInt256.ofNat (MachineState.M (UInt256.ofNat 6).toNat
      copyDest.toNat copyLen.toNat)) - Cₘ (UInt256.ofNat 6))
    mem4
    (UInt256.ofNat (MachineState.M (UInt256.ofNat 6).toNat copyDest.toNat copyLen.toNat))
    rd807 (by decide)
    (by rw [show (⟨0⟩ : UInt256).toNat = 0 from rfl, hcopyLen_toNat]; omega)
    (by
      simp [M, copyDest, copyLen])
    (by rfl)
    (by rfl)
    (by evm_ov)
  have rd817 := evm_run rd808 with [push2 ⟨817⟩, jump (by jump_dest), jumpdest]
  exact ⟨_, _, _, _, evm_run rd817 with [pop, pop, swap1, pop]⟩

theorem blindAuctionX_auctionEnd_requireSuccess_return {σ σ₀ A I} {g : Sat256}
    {acc : AccountMap}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {k C : ℕ}
    (rd : RD blindAuctionBytecode I g (initState σ σ₀ g A I) ⟨822⟩
      [⟨1⟩, auctionEndRevealEndWord σ I, ⟨276⟩, blindAuctionSelWord I]
      mem aw rdata acc k C) :
    RDret blindAuctionBytecode g (initState σ σ₀ g A I) acc ByteArray.empty := by
  have rd276 := evm_run rd with [
    dup1, push2 ⟨830⟩, jumpiT (by decide) (by jump_dest),
    jumpdest, pop, pop, jump (by jump_dest), jumpdest]
  exact rd276.stop (by decide) (by evm_ov)

theorem blindAuctionX_auctionEnd_requireSuccess_revert {σ σ₀ A I} {g : Sat256}
    {acc : AccountMap}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {k C : ℕ}
    (rd : RD blindAuctionBytecode I g (initState σ σ₀ g A I) ⟨822⟩
      [⟨0⟩, auctionEndRevealEndWord σ I, ⟨276⟩, blindAuctionSelWord I]
      mem aw rdata acc k C) :
    RDrev blindAuctionBytecode g (initState σ σ₀ g A I) := by
  have rd827 := evm_run rd with [dup1, push2 ⟨830⟩, jumpiNT (by decide), push0, push0]
  exact RD.rev _ rd827 (by decide)
    (by rfl)
    (by evm_ov)

theorem blindAuctionX_auctionEnd_callMade {σ σ₀ A I} {g : Sat256}
    (hperm : I.perm = true) (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD blindAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨256⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (htime : (auctionEndRevealEndWord σ I).toNat < (auctionEndTimestampWord I).toNat)
    (hended : auctionEndEndedWord σ I = ⟨0⟩)
    (hbalance : auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I ≤
      (auctionEndAfterEndedMap σ I |>.get? I.codeOwner |>.elim ⟨0⟩ (·.balance)))
    (hdepth : I.depth.val < 1024) :
    ∃ (σ' : AccountMap)
      (z : Bool) (o : ByteArray) (A_in : Substate) (callGas : UInt256) (k C : ℕ),
      (∃ (g'' : UInt256) (A' : Substate),
        (σ', g'', A', z, o) = Ethereum.EVM.Θ (auctionEndAfterEndedMap σ I) σ₀ A_in
          (AccountAddress.ofUInt256 (UInt256.ofNat I.codeOwner)) I.sender
          (AccountAddress.ofUInt256 (auctionEndBeneficiaryWord (auctionEndAfterEndedMap σ I) I))
          (toExecute (auctionEndAfterEndedMap σ I)
            (AccountAddress.ofUInt256 (auctionEndBeneficiaryWord (auctionEndAfterEndedMap σ I) I)))
          callGas (UInt256.ofNat I.gasPrice)
          (auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I)
          (auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I)
          ByteArray.empty (I.depth + 1) I.header I.blobVersionedHashes I.blocks I.perm)
      ∧ RD blindAuctionBytecode I g (initState σ σ₀ g A I) ⟨767⟩
          [(if z then ⟨1⟩ else ⟨0⟩), ⟨128⟩,
            auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I,
            auctionEndBeneficiaryWord (auctionEndAfterEndedMap σ I) I,
            ⟨0⟩, auctionEndRevealEndWord σ I, ⟨276⟩, blindAuctionSelWord I]
          (auctionEndEventMem σ I) (UInt256.ofNat 6) o
          σ' k C := by
  obtain ⟨gasArg, _, _, rd766⟩ := blindAuctionX_auctionEnd_toCall
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g)
    hperm hwv hreach htime hended
  obtain ⟨σ', z, o, A_in, callGas, k', C', hΘ, rd767₀, _hosz⟩ :=
    rd766.callValueMade (by decide) hperm hbalance hdepth (by evm_ov)
  have hmin : (min (⟨0⟩ : UInt256) (UInt256.ofNat o.size)).toNat = 0 := by
    have hle : (⟨0⟩ : UInt256) ≤ UInt256.ofNat o.size := by
      show (0 : Nat) ≤ (UInt256.ofNat o.size).val.val
      exact Nat.zero_le _
    simp [min, hle]
  have hcd : (auctionEndEventMem σ I).readWithPadding
      (⟨128⟩ : UInt256).toNat (⟨0⟩ : UInt256).toNat = ByteArray.empty := by
    exact byteArray_readWithPadding_zero _ _
  have hΘ' : ∃ (g'' : UInt256) (A' : Substate),
      (σ', g'', A', z, o) = Ethereum.EVM.Θ (auctionEndAfterEndedMap σ I) σ₀ A_in
        (AccountAddress.ofUInt256 (UInt256.ofNat I.codeOwner)) I.sender
        (AccountAddress.ofUInt256 (auctionEndBeneficiaryWord (auctionEndAfterEndedMap σ I) I))
        (toExecute (auctionEndAfterEndedMap σ I)
          (AccountAddress.ofUInt256 (auctionEndBeneficiaryWord (auctionEndAfterEndedMap σ I) I)))
        callGas (UInt256.ofNat I.gasPrice)
        (auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I)
        (auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I)
        ByteArray.empty (I.depth + 1) I.header I.blobVersionedHashes I.blocks I.perm := by
    rcases hΘ with ⟨g'', A', hΘeq⟩
    refine ⟨g'', A', ?_⟩
    rw [hcd] at hΘeq
    exact hΘeq
  have haw : UInt256.ofNat
      (MachineState.M (MachineState.M (UInt256.ofNat 6).toNat (⟨128⟩ : UInt256).toNat
        (⟨0⟩ : UInt256).toNat) (⟨128⟩ : UInt256).toNat (⟨0⟩ : UInt256).toNat) =
      (UInt256.ofNat 6) := by
    decide
  refine ⟨σ', z, o, A_in, callGas, k', C', hΘ', ?_⟩
  rw [hmin, byteArray_write_len_zero, haw] at rd767₀
  simpa [initState] using rd767₀

theorem blindAuctionX_auctionEnd_callDepthRevert {σ σ₀ A I} {g : Sat256}
    (hperm : I.perm = true) (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD blindAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨256⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (htime : (auctionEndRevealEndWord σ I).toNat < (auctionEndTimestampWord I).toNat)
    (hended : auctionEndEndedWord σ I = ⟨0⟩)
    (hdepth : I.depth = 1024) :
    RDrev blindAuctionBytecode g (initState σ σ₀ g A I) := by
  obtain ⟨gasArg, _, _, rd766⟩ := blindAuctionX_auctionEnd_toCall
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g)
    hperm hwv hreach htime hended
  obtain ⟨_, _, rd767⟩ := rd766.callValueDepthLimit hperm (by decide) hdepth (by evm_ov)
  obtain ⟨_, _, rd822⟩ :=
    blindAuctionX_auctionEnd_postCallEmpty_toRequire
      (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g) rd767
  exact blindAuctionX_auctionEnd_requireSuccess_revert rd822

theorem blindAuctionX_auctionEnd_callInsufficientRevert {σ σ₀ A I} {g : Sat256}
    (hperm : I.perm = true) (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD blindAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨256⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (htime : (auctionEndRevealEndWord σ I).toNat < (auctionEndTimestampWord I).toNat)
    (hended : auctionEndEndedWord σ I = ⟨0⟩)
    (hbalance : ¬ auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I ≤
      (auctionEndAfterEndedMap σ I |>.get? I.codeOwner |>.elim ⟨0⟩ (·.balance)))
    (hdepth : I.depth.val < 1024) :
    RDrev blindAuctionBytecode g (initState σ σ₀ g A I) := by
  obtain ⟨gasArg, _, _, rd766⟩ := blindAuctionX_auctionEnd_toCall
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g)
    hperm hwv hreach htime hended
  obtain ⟨_, _, rd767⟩ :=
    RD.callValueInsufficientBalance rd766 hperm (by decide)
      hbalance hdepth (by evm_ov)
  obtain ⟨_, _, rd822⟩ :=
    blindAuctionX_auctionEnd_postCallEmpty_toRequire
      (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g) rd767
  exact blindAuctionX_auctionEnd_requireSuccess_revert rd822

theorem blindAuctionX_auctionEnd_afterCall_revert {σ σ₀ A I} {g : Sat256}
    {acc : AccountMap} {o : ByteArray} {k C : ℕ}
    (rd : RD blindAuctionBytecode I g (initState σ σ₀ g A I) ⟨767⟩
      [⟨0⟩, ⟨128⟩,
        auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I,
        auctionEndBeneficiaryWord (auctionEndAfterEndedMap σ I) I,
        ⟨0⟩, auctionEndRevealEndWord σ I, ⟨276⟩, blindAuctionSelWord I]
      (auctionEndEventMem σ I) (UInt256.ofNat 6) o acc k C)
    (hosz : o.size < UInt256.size) :
    RDrev blindAuctionBytecode g (initState σ σ₀ g A I) := by
  by_cases ho : o.size = 0
  · have hoempty : o = ByteArray.empty := byteArray_eq_empty_of_size_eq_zero o ho
    subst o
    obtain ⟨_, _, rd822⟩ :=
      blindAuctionX_auctionEnd_postCallEmpty_toRequire
        (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g) rd
    exact blindAuctionX_auctionEnd_requireSuccess_revert rd822
  · obtain ⟨_, _, _, _, rd822⟩ :=
      blindAuctionX_auctionEnd_postCallNonempty_toRequire
        (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g) rd
        (auctionEndEventMem_mload64 σ I) ho hosz
    exact blindAuctionX_auctionEnd_requireSuccess_revert rd822

theorem blindAuctionX_auctionEnd_afterCall_return {σ σ₀ A I} {g : Sat256}
    {acc : AccountMap} {o : ByteArray} {k C : ℕ}
    (rd : RD blindAuctionBytecode I g (initState σ σ₀ g A I) ⟨767⟩
      [⟨1⟩, ⟨128⟩,
        auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I,
        auctionEndBeneficiaryWord (auctionEndAfterEndedMap σ I) I,
        ⟨0⟩, auctionEndRevealEndWord σ I, ⟨276⟩, blindAuctionSelWord I]
      (auctionEndEventMem σ I) (UInt256.ofNat 6) o acc k C)
    (hosz : o.size < UInt256.size) :
    RDret blindAuctionBytecode g (initState σ σ₀ g A I) acc ByteArray.empty := by
  by_cases ho : o.size = 0
  · have hoempty : o = ByteArray.empty := byteArray_eq_empty_of_size_eq_zero o ho
    subst o
    obtain ⟨_, _, rd822⟩ :=
      blindAuctionX_auctionEnd_postCallEmpty_toRequire
        (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g) rd
    exact blindAuctionX_auctionEnd_requireSuccess_return rd822
  · obtain ⟨_, _, _, _, rd822⟩ :=
      blindAuctionX_auctionEnd_postCallNonempty_toRequire
        (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g) rd
        (auctionEndEventMem_mload64 σ I) ho hosz
    exact blindAuctionX_auctionEnd_requireSuccess_return rd822

theorem blindAuctionAuctionEndSelector_size {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0x2a, 0x24, 0xf4, 0x6c]⟩) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (⟨#[0x2a, 0x24, 0xf4, 0x6c]⟩ : ByteArray).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem blindAuctionDispatch_auctionEnd {cd : ByteArray}
    (hsel : ((⟨#[0x2a, 0x24, 0xf4, 0x6c]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg blindAuctionContract cd = some auctionEndTransition := by
  have hcd : cd.extract 0 4 = (⟨#[0x2a, 0x24, 0xf4, 0x6c]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  refine dispatchMsg_eq_some_of_split
    (pre := [bidTransition, revealTransition, withdrawTransition])
    (post := [beneficiaryGetter, biddingEndGetter, revealEndGetter, endedGetter,
      highestBidderGetter, highestBidGetter, bidsGetter])
    rfl rfl ?_ (by rw [selectorOf, blindAuctionAuctionEndSelectorBytes]; exact hsel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · rw [selectorOf, blindAuctionBidSelectorBytes, hcd]; decide
  · rw [selectorOf, blindAuctionRevealSelectorBytes, hcd]; decide
  · rw [selectorOf, blindAuctionWithdrawSelectorBytes, hcd]; decide

theorem blindAuctionDecode_auctionEnd {I : ExecutionEnv} (hsz : 4 ≤ I.calldata.size) :
    decodeCalldata (auctionEndTransition.params.map Param.name)
      (transitionSignature auctionEndTransition).paramTypes I.calldata = some ∅ := by
  show decodeCalldata [] [] I.calldata = some ∅
  exact decodeCalldata_empty_ok hsz

theorem blindAuctionAuctionEndBodyReverts_nonpayable {evm : EVM.State} {locals : Store}
    (h : evm.executionEnv.weiValue ≠ ⟨0⟩) :
    ExecTransitionBody blindAuctionConfig blindAuctionContract evm locals
      auctionEndTransition.body .reverted := by
  dsimp [auctionEndTransition]
  exact bodyReverts_nonPayable h

/-- `auctionEnd()` body (pc 256) refines its transition. -/
theorem blindAuctionAuctionEndBodyCore {σ σ₀ A I}
    {g : UInt256}
    (hcode : I.code = blindAuctionBytecode) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I ⟨#[0x2a, 0x24, 0xf4, 0x6c]⟩)
    (hreach : ∃ k C, RD blindAuctionBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨256⟩
      [blindAuctionSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ
      k C)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor blindAuctionConfig blindAuctionContract
      σ σ₀ g A I := by
  obtain ⟨acc, hacc⟩ := Option.ne_none_iff_exists'.1 hexists
  have _hsize : I.calldata.size < UInt256.size := hsize
  have hsz := blindAuctionAuctionEndSelector_size hsel
  have hd := blindAuctionDispatch_auctionEnd (cd := I.calldata) hsel
  have hdec := blindAuctionDecode_auctionEnd (I := I) hsz
  have hex := codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hself := setStorage_initState_self (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hRevealEnd : auctionEndRevealEndWord σ I = SlotMap.load acc.storage ⟨2⟩ :=
    solcSlotWord_of_get? hacc ⟨2⟩
  have hEndedRaw : auctionEndEndedRawWord σ I = SlotMap.load acc.storage ⟨3⟩ :=
    solcSlotWord_of_get? hacc ⟨3⟩
  by_cases hwv : I.weiValue = ⟨0⟩
  swap
  · have hbody : ExecTransitionBody blindAuctionConfig blindAuctionContract
        (initState σ σ₀ (Sat256.ofUInt256 g) A I) ∅
        auctionEndTransition.body .reverted :=
      blindAuctionAuctionEndBodyReverts_nonpayable (by simpa [initState] using hwv)
    exact (blindAuctionX_auctionEnd_nonpayable (g := Sat256.ofUInt256 g) hwv hreach)
      |>.reEquivExecutionRevert hcode hd hdec hbody
  have hwvS : (initState σ σ₀ (Sat256.ofUInt256 g) A I).executionEnv.weiValue = ⟨0⟩ := by
    simpa [initState] using hwv
  by_cases htimeBad :
      (auctionEndTimestampWord I).toNat ≤ (auctionEndRevealEndWord σ I).toNat
  · have hbody := blindAuctionAuctionEndBodyReverts_time hex acc.storage hwvS
      (by simpa [initState, auctionEndTimestampWord, hRevealEnd] using htimeBad)
    rw [hself] at hbody
    exact (blindAuctionX_auctionEnd_timeRevert (g := Sat256.ofUInt256 g) hwv hreach htimeBad)
      |>.reEquivExecutionRevert hcode hd hdec hbody
  have htimeLt :
      (auctionEndRevealEndWord σ I).toNat < (auctionEndTimestampWord I).toNat := by
    omega
  have htime : (SlotMap.load acc.storage ⟨2⟩).toNat <
      (UInt256.ofNat
        (initState σ σ₀ (Sat256.ofUInt256 g) A I).executionEnv.header.timestamp).toNat := by
    simpa [initState, auctionEndTimestampWord, hRevealEnd] using htimeLt
  by_cases hendedZero : auctionEndEndedWord σ I = ⟨0⟩
  swap
  · have hbody := blindAuctionAuctionEndBodyReverts_ended hex acc.storage hwvS htime
      (by simpa [auctionEndEndedOf, auctionEndEndedWord, hEndedRaw] using hendedZero)
    rw [hself] at hbody
    exact (blindAuctionX_auctionEnd_endedRevert (g := Sat256.ofUInt256 g) hwv hreach
        htimeLt hendedZero)
      |>.reEquivExecutionRevert hcode hd hdec hbody
  have hendedS : auctionEndEndedOf acc.storage = ⟨0⟩ := by
    simpa [auctionEndEndedOf, auctionEndEndedWord, hEndedRaw] using hendedZero
  by_cases hperm : I.perm = true
  swap
  · have hpf : I.perm = false := by simpa using hperm
    have hbody := blindAuctionAuctionEndBodyStatic hex acc.storage hwvS htime hendedS
      (by simpa [initState] using hpf)
    rw [hself] at hbody
    exact (permSplit_false hpf (blindAuctionX_auctionEnd_afterStoreAndLog
        (g := Sat256.ofUInt256 g) hwv hreach htimeLt hendedZero))
      |>.reEquivStaticHalt hcode hd hdec hbody
  -- after the `ended` write
  let s₁ := auctionEndEndedSlots acc.storage
  let evmAfter := (initState σ σ₀ (Sat256.ofUInt256 g) A I).setStorage s₁
  have hAfterMapE : evmAfter.accountMap = auctionEndAfterEndedMap σ I := by
    rw [auctionEndAfterEndedMap_eq hacc]
    exact setStorage_initState_accountMap hacc s₁
  have hAfterEnvE : evmAfter.executionEnv = I := by
    simp [evmAfter, initState]
  have hOrigE : evmAfter.σ₀ = σ₀ := by
    simp only [evmAfter]
    rw [setStorage_of_get? (evm := initState σ σ₀ (Sat256.ofUInt256 g) A I) hacc]
    rfl
  have hBenefE :
      auctionEndBeneficiaryWord (auctionEndAfterEndedMap σ I) I = auctionEndBeneficiaryOf s₁ := by
    rw [auctionEndAfterEndedMap_eq hacc, auctionEndBeneficiaryWord_insert]
  have hHighE :
      auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I = s₁.load ⟨6⟩ := by
    rw [auctionEndAfterEndedMap_eq hacc, auctionEndHighestBidWord_insert]
  have hBalE :
      (auctionEndAfterEndedMap σ I |>.get? I.codeOwner |>.elim ⟨0⟩ (·.balance)) =
        (evmAfter.accountMap.get? evmAfter.executionEnv.codeOwner |>.elim ⟨0⟩ (·.balance)) := by
    rw [hAfterMapE, hAfterEnvE]
  let target : EVM.Address :=
    EVM.address (AccountAddress.ofNat (auctionEndBeneficiaryOf s₁).toNat)
  have hTargetEq :
      AccountAddress.ofUInt256 (auctionEndBeneficiaryWord (auctionEndAfterEndedMap σ I) I) =
        target := by
    rw [hBenefE]
    calc
      AccountAddress.ofUInt256 (auctionEndBeneficiaryOf s₁) =
          AccountAddress.ofNat (auctionEndBeneficiaryOf s₁).toNat := by
        simpa [auctionEndBeneficiaryOf] using
          (accountAddress_masked_ofNat_toNat (s₁.load ⟨0⟩)).symm
      _ = target :=
        (evm_address_of_address_toNat
          (AccountAddress.ofNat (auctionEndBeneficiaryOf s₁).toNat)).symm
  let evmSFail : EVM.State :=
    { evmAfter with substate := (evmAfter.addAccessedAccount target).substate }
  by_cases hdepthEq : I.depth = 1024
  · have hcall :
        callViaEVM evmAfter target (Int.ofNat (s₁.load ⟨6⟩).toNat)
          ByteArray.empty (false, evmSFail, ByteArray.empty) := by
      apply callViaEVM.callNotMade
      · rfl
      · rfl
      · rintro ⟨_, hdepthNe⟩
        exact hdepthNe (by simpa [hAfterEnvE] using hdepthEq)
    have hbody := blindAuctionAuctionEndBodyReverts_callFailure hex acc.storage
      evmSFail ByteArray.empty hwvS htime hendedS hcall (by simpa [initState] using hperm)
    rw [hself] at hbody
    exact (blindAuctionX_auctionEnd_callDepthRevert (g := Sat256.ofUInt256 g) hperm
        hwv hreach htimeLt hendedZero hdepthEq)
      |>.reEquivExecutionRevert hcode hd hdec hbody
  have hdepthLt : I.depth.val < 1024 := by
    have hle : I.depth.val ≤ 1024 := Nat.le_of_lt_succ I.depth.isLt
    have hneVal : I.depth.val ≠ 1024 := by
      intro hv
      apply hdepthEq
      exact Fin.ext hv
    omega
  by_cases hbalance : (
        auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I ≤
          ((auctionEndAfterEndedMap σ I).get? I.codeOwner).elim ⟨0⟩
            (fun x => x.balance))
  swap
  · have hcall :
        callViaEVM evmAfter target (Int.ofNat (s₁.load ⟨6⟩).toNat)
          ByteArray.empty (false, evmSFail, ByteArray.empty) := by
      apply callViaEVM.callNotMade
      · rfl
      · rfl
      · rintro ⟨hvalueBal, _⟩
        rw [wordOfInt_ofNat_toNat, ← hHighE, ← hBalE] at hvalueBal
        exact hbalance hvalueBal
    have hbody := blindAuctionAuctionEndBodyReverts_callFailure hex acc.storage
      evmSFail ByteArray.empty hwvS htime hendedS hcall (by simpa [initState] using hperm)
    rw [hself] at hbody
    exact (blindAuctionX_auctionEnd_callInsufficientRevert (g := Sat256.ofUInt256 g)
        hperm hwv hreach htimeLt hendedZero hbalance hdepthLt)
      |>.reEquivExecutionRevert hcode hd hdec hbody
  obtain ⟨σ', z, out, A_in, callGas, kCall, CCall, hTheta, rd767⟩ :=
    blindAuctionX_auctionEnd_callMade (g := Sat256.ofUInt256 g) hperm hwv
      hreach htimeLt hendedZero hbalance hdepthLt
  obtain ⟨g'', A', hThetaEq⟩ := hTheta
  let evmSCall : EVM.State := { evmAfter with accountMap := σ', substate := A' }
  have hcall :
      callViaEVM evmAfter target (Int.ofNat (s₁.load ⟨6⟩).toNat)
        ByteArray.empty (z, evmSCall, out) := by
    refine callViaEVM.callMade
      (valueWord := s₁.load ⟨6⟩)
      (σ' := σ') (g' := g'') (A' := A')
      ?_ ?_ ?_ ?_ ?_
    · exact (wordOfInt_ofNat_toNat (s₁.load ⟨6⟩)).symm
    · refine ⟨callGas, A_in, ?_⟩
      rw [hAfterEnvE, hAfterMapE, hOrigE, ← hTargetEq, ← hHighE]
      simpa [hperm, accountAddress_roundtrip, initState] using hThetaEq
    · rfl
    · rw [← hHighE, ← hBalE]
      exact hbalance
    · intro hd
      exact hdepthEq (by simpa [hAfterEnvE] using hd)
  have houtsz : out.size < UInt256.size := by
    have hsizeΘ := Theta_returnData_size_lt (auctionEndAfterEndedMap σ I) σ₀ A_in
      (AccountAddress.ofUInt256 (UInt256.ofNat I.codeOwner)) I.sender
      (AccountAddress.ofUInt256 (auctionEndBeneficiaryWord
        (auctionEndAfterEndedMap σ I) I))
      (toExecute (auctionEndAfterEndedMap σ I)
        (AccountAddress.ofUInt256 (auctionEndBeneficiaryWord
          (auctionEndAfterEndedMap σ I) I)))
      callGas (UInt256.ofNat I.gasPrice)
      (auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I)
      (auctionEndHighestBidWord (auctionEndAfterEndedMap σ I) I)
      ByteArray.empty (I.depth + 1) I.header I.blobVersionedHashes I.blocks I.perm
      (by simp [UInt256.size])
    rw [← hThetaEq] at hsizeΘ
    exact hsizeΘ
  cases z
  · have hbody := blindAuctionAuctionEndBodyReverts_callFailure hex acc.storage
      evmSCall out hwvS htime hendedS hcall (by simpa [initState] using hperm)
    rw [hself] at hbody
    exact (blindAuctionX_auctionEnd_afterCall_revert (g := Sat256.ofUInt256 g)
        (rd := by simpa using rd767) houtsz)
      |>.reEquivExecutionRevert hcode hd hdec hbody
  · have hbody := blindAuctionAuctionEndBodyReturns_callSuccess hex acc.storage
      evmSCall out hwvS htime hendedS hcall (by simpa [initState] using hperm)
    rw [hself] at hbody
    exact (blindAuctionX_auctionEnd_afterCall_return (g := Sat256.ofUInt256 g)
        (rd := by simpa using rd767) houtsz)
      |>.reEquivExecutionGen hcode hd hdec hbody
        (by rfl)
        (returnEquiv.fallthrough rfl rfl (by native_decide))

end BlindAuction
