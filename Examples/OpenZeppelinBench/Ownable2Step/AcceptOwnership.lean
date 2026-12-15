import Examples.OpenZeppelinBench.Ownable2Step.Storage
import Reasoning.SteleBody

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace OpenZeppelinBench.Ownable2Step

/-! ## `acceptOwnership()` -/

def acceptOwnershipSourceWord (I : ExecutionEnv) : UInt256 :=
  UInt256.ofNat I.source.val

def acceptOwnershipPendingOwnerWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨1⟩ ⟨0⟩)

def acceptOwnershipOwnerWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨0⟩ ⟨0⟩)

abbrev acceptOwnershipPendingOwnerAddressWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  UInt256.land (acceptOwnershipPendingOwnerWord σ I) solcAddrMask

def acceptOwnershipClearPendingWord (old : UInt256) : UInt256 :=
  ownable2StepSetAddressWord old ⟨0⟩

def acceptOwnershipAfterPendingMap (σ : AccountMap) (I : ExecutionEnv) : AccountMap :=
  sstoreAccountMap I.codeOwner σ ⟨1⟩
    (acceptOwnershipClearPendingWord (acceptOwnershipPendingOwnerWord σ I))

def acceptOwnershipOwnerWordAfterPending (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  acceptOwnershipAfterPendingMap σ I |>.get? I.codeOwner |>.option ⟨0⟩
    (fun acc => acc.storage.getD ⟨0⟩ ⟨0⟩)

def acceptOwnershipSetOwnerWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  ownable2StepSetAddressWord (acceptOwnershipOwnerWordAfterPending σ I)
    (acceptOwnershipSourceWord I)

def acceptOwnershipAfterOwnerMap (σ : AccountMap) (I : ExecutionEnv) : AccountMap :=
  sstoreAccountMap I.codeOwner (acceptOwnershipAfterPendingMap σ I) ⟨0⟩
    (acceptOwnershipSetOwnerWord σ I)

def acceptOwnershipAfterPendingState (evm : EVM.State) : EVM.State :=
  Stele.EVM.storageStore evm evm.executionEnv.codeOwner ⟨1⟩
    (acceptOwnershipClearPendingWord
      (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩))

def acceptOwnershipAfterOwnerState (evm : EVM.State) : EVM.State :=
  Stele.EVM.storageStore (acceptOwnershipAfterPendingState evm)
    (acceptOwnershipAfterPendingState evm).executionEnv.codeOwner ⟨0⟩
    (ownable2StepSetAddressWord
      (Stele.EVM.storageLoad (acceptOwnershipAfterPendingState evm)
        (acceptOwnershipAfterPendingState evm).executionEnv.codeOwner ⟨0⟩)
      (UInt256.ofNat (acceptOwnershipAfterPendingState evm).executionEnv.source.val))

theorem acceptOwnershipSourceWord_toNat (I : ExecutionEnv) :
    (acceptOwnershipSourceWord I).toNat = I.source.val := by
  unfold acceptOwnershipSourceWord
  exact ulit_toNat' _ (lt_of_lt_of_le I.source.isLt
    (show AccountAddress.size ≤ UInt256.size from by decide))

theorem acceptOwnershipSourceWord_canonical (I : ExecutionEnv) :
    (acceptOwnershipSourceWord I).toNat < EVM.addressModulus := by
  rw [acceptOwnershipSourceWord_toNat]
  exact I.source.isLt

theorem acceptOwnershipSource_ofNat (I : ExecutionEnv) :
    AccountAddress.ofNat (acceptOwnershipSourceWord I).toNat = I.source := by
  apply Fin.ext
  unfold AccountAddress.ofNat
  rw [acceptOwnershipSourceWord_toNat, Fin.val_ofNat]
  exact Nat.mod_eq_of_lt I.source.isLt

theorem acceptOwnershipMaskedAddress_eq_source_of_word_eq {w : UInt256} {I : ExecutionEnv}
    (h : UInt256.land w solcAddrMask = acceptOwnershipSourceWord I) :
    AccountAddress.ofNat (UInt256.land w solcAddrMask).toNat = I.source := by
  rw [h, acceptOwnershipSource_ofNat]

theorem acceptOwnershipWord_eq_of_maskedAddress_eq_source {w : UInt256} {I : ExecutionEnv}
    (h : AccountAddress.ofNat (UInt256.land w solcAddrMask).toNat = I.source) :
    UInt256.land w solcAddrMask = acceptOwnershipSourceWord I := by
  apply u256_inj
  have hcanon := solcAddrMask_result_canonical w
  have hval := congrArg Fin.val h
  unfold AccountAddress.ofNat at hval
  rw [Fin.val_ofNat] at hval
  rw [acceptOwnershipSourceWord_toNat]
  rw [Nat.mod_eq_of_lt (by
    simpa [EVM.addressModulus, EVM.twoPow, AccountAddress.size] using hcanon)] at hval
  exact hval

theorem acceptOwnershipSetAddressZero_eq (old : UInt256) :
    acceptOwnershipClearPendingWord old =
      UInt256.land old (UInt256.lnot solcAddrMask) := by
  unfold acceptOwnershipClearPendingWord
  apply u256_inj
  rw [ownable2StepSetAddressWord_toNat old ⟨0⟩ (by decide),
    addressOffset0High160Mask_toNat]
  simp

theorem acceptOwnershipAfterPendingState_accountMap (evm : EVM.State) :
    (acceptOwnershipAfterPendingState evm).accountMap =
      sstoreAccountMap evm.executionEnv.codeOwner evm.accountMap ⟨1⟩
        (acceptOwnershipClearPendingWord
          (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩)) := by
  simp [acceptOwnershipAfterPendingState, storageStore_accountMap]

theorem acceptOwnershipAfterPendingState_executionEnv (evm : EVM.State) :
    (acceptOwnershipAfterPendingState evm).executionEnv = evm.executionEnv := by
  simp [acceptOwnershipAfterPendingState, storageStore_executionEnv]

theorem acceptOwnershipAfterOwnerState_accountMap (evm : EVM.State) :
    (acceptOwnershipAfterOwnerState evm).accountMap =
      sstoreAccountMap (acceptOwnershipAfterPendingState evm).executionEnv.codeOwner
        (acceptOwnershipAfterPendingState evm).accountMap ⟨0⟩
        (ownable2StepSetAddressWord
          (Stele.EVM.storageLoad (acceptOwnershipAfterPendingState evm)
            (acceptOwnershipAfterPendingState evm).executionEnv.codeOwner ⟨0⟩)
          (UInt256.ofNat (acceptOwnershipAfterPendingState evm).executionEnv.source.val)) := by
  simp [acceptOwnershipAfterOwnerState, storageStore_accountMap]

theorem acceptOwnershipAfterOwnerState_substate (evm : EVM.State) :
    (acceptOwnershipAfterOwnerState evm).substate = evm.substate := by
  simp [acceptOwnershipAfterOwnerState, acceptOwnershipAfterPendingState, storageStore_substate]

theorem acceptOwnershipAfterOwnerState_executionEnv (evm : EVM.State) :
    (acceptOwnershipAfterOwnerState evm).executionEnv =
      (acceptOwnershipAfterPendingState evm).executionEnv := by
  simp [acceptOwnershipAfterOwnerState, storageStore_executionEnv]

theorem evalExpr_acceptOwnership_pendingOwner (evm : EVM.State) :
    evalExpr? config { contract := contract, locals := ∅ } evm (.storage pendingOwnerRef) =
      .ok (.address (AccountAddress.ofNat
        (UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩)
          solcAddrMask).toNat)) := by
  have her : evalStorageRef config { contract := contract, locals := ∅ } evm
      pendingOwnerRef = .ok { base := "_pendingOwner", steps := [] } := by
    simp [evalStorageRef, evalStorageRefSteps, pendingOwnerRef, EvalResult.bind, pure, bind]
  have hty : storageTypeAt? contract.storage
      ({ base := "_pendingOwner", steps := [] } : EvaledStorageRef) =
      some (.elem .address) := by
    decide
  erw [evalExpr_storage_scalar (hbackend := rfl) (t := .address) (hbase := by simp) (her := her)
    (hty := hty) (hloc := by rfl), storageLocLoad_address_offset0]

theorem evalExpr_acceptOwnership_sender (evm : EVM.State) :
    evalExpr? config { contract := contract, locals := ∅ } evm sender =
      .ok (.address evm.executionEnv.source) := by
  simp [sender, evalExpr?, envValue, pure]

theorem evalExpr_acceptOwnership_pendingOwner_eq_true (evm : EVM.State)
    (h :
      UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩) solcAddrMask =
        UInt256.ofNat evm.executionEnv.source.val) :
    evalExpr? config { contract := contract, locals := ∅ } evm
      (.binary .eq (.storage pendingOwnerRef) sender) = .ok (.bool true) := by
  simp only [evalExpr?, evalExpr_acceptOwnership_pendingOwner, evalExpr_acceptOwnership_sender,
    bind, EvalResult.bind, evalBinaryOp?]
  rw [acceptOwnershipMaskedAddress_eq_source_of_word_eq (I := evm.executionEnv) h]
  simp [BEq.beq]

theorem evalExpr_acceptOwnership_pendingOwner_eq_false (evm : EVM.State)
    (h :
      UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩) solcAddrMask ≠
        UInt256.ofNat evm.executionEnv.source.val) :
    evalExpr? config { contract := contract, locals := ∅ } evm
      (.binary .eq (.storage pendingOwnerRef) sender) = .ok (.bool false) := by
  simp only [evalExpr?, evalExpr_acceptOwnership_pendingOwner, evalExpr_acceptOwnership_sender,
    bind, EvalResult.bind, evalBinaryOp?]
  have haddr :
      AccountAddress.ofNat
          (UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩)
            solcAddrMask).toNat ≠ evm.executionEnv.source := by
    intro haddr
    exact h (acceptOwnershipWord_eq_of_maskedAddress_eq_source haddr)
  rw [show ((.address (AccountAddress.ofNat
          (UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩)
            solcAddrMask).toNat) : Value) == .address evm.executionEnv.source) = false by
    simp [BEq.beq, haddr]]

theorem evalExpr_acceptOwnership_zeroAddr (evm : EVM.State) :
    evalExpr? config { contract := contract, locals := ∅ } evm zeroAddr =
      .ok (.address (AccountAddress.ofNat 0)) := by
  simp [zeroAddr, addrSt, evalExpr?, castValue?, EvalResult.bind, EvalResult.ofOption, pure, bind]

theorem evalExpr_acceptOwnership_sender_afterPending (evm : EVM.State) :
    evalExpr? config (ownable2StepOldOwnerFrame (acceptOwnershipAfterPendingState evm))
      (acceptOwnershipAfterPendingState evm) sender =
        .ok (.address (acceptOwnershipAfterPendingState evm).executionEnv.source) := by
  simp [sender, evalExpr?, envValue, pure]

theorem acceptOwnershipAssignPending (evm : EVM.State) :
    assignStorageRef? config { contract := contract, locals := ∅ } evm .storage pendingOwnerRef
        (.address (AccountAddress.ofNat 0)) =
      .ok ({ contract := contract, locals := ∅ }, acceptOwnershipAfterPendingState evm) := by
  have her : evalStorageRef config { contract := contract, locals := ∅ } evm
      pendingOwnerRef = .ok { base := "_pendingOwner", steps := [] } := by
    simp [evalStorageRef, evalStorageRefSteps, pendingOwnerRef, EvalResult.bind, pure, bind]
  have hty : storageTypeAt? contract.storage
      ({ base := "_pendingOwner", steps := [] } : EvaledStorageRef) =
      some (.elem .address) := by
    decide
  have hstore :
      storageLocStore evm (addrLoc ⟨1⟩) (.address (AccountAddress.ofNat 0)) =
        some (acceptOwnershipAfterPendingState evm) := by
    simpa [acceptOwnershipAfterPendingState, acceptOwnershipClearPendingWord] using
      storageLocStore_address_offset0 evm ⟨1⟩ ⟨0⟩ (by decide)
  exact assignStorageRef_storage_scalar_value (hbackend := rfl) (cfg := config) (stele := { contract := contract, locals := ∅ })
    (evm := evm) (evm' := acceptOwnershipAfterPendingState evm) (slot := pendingOwnerRef)
    (er := { base := "_pendingOwner", steps := [] }) (ty := .elem .address)
    (loc := addrLoc ⟨1⟩) (value := .address (AccountAddress.ofNat 0))
    (hbase := by simp) (her := her) (hty := hty) (hloc := by rfl)
    (hleaf := Or.inl ⟨_, rfl⟩) (hstore := hstore)

theorem acceptOwnershipAssignOwner (evm : EVM.State) :
    assignStorageRef? config (ownable2StepOldOwnerFrame (acceptOwnershipAfterPendingState evm))
        (acceptOwnershipAfterPendingState evm) .storage ownerRef
        (.address (acceptOwnershipAfterPendingState evm).executionEnv.source) =
      .ok (ownable2StepOldOwnerFrame (acceptOwnershipAfterPendingState evm),
        acceptOwnershipAfterOwnerState evm) := by
  have her : evalStorageRef config
      (ownable2StepOldOwnerFrame (acceptOwnershipAfterPendingState evm))
      (acceptOwnershipAfterPendingState evm) ownerRef =
        .ok { base := "_owner", steps := [] } := by
    simp [evalStorageRef, evalStorageRefSteps, ownerRef, EvalResult.bind, pure, bind]
  have hty : storageTypeAt? contract.storage
      ({ base := "_owner", steps := [] } : EvaledStorageRef) = some (.elem .address) := by
    decide
  have hstore :
      storageLocStore (acceptOwnershipAfterPendingState evm) (addrLoc ⟨0⟩)
          (.address (acceptOwnershipAfterPendingState evm).executionEnv.source) =
        some (acceptOwnershipAfterOwnerState evm) := by
    have hsource :
        AccountAddress.ofNat
            (UInt256.ofNat (acceptOwnershipAfterPendingState evm).executionEnv.source.val).toNat =
          (acceptOwnershipAfterPendingState evm).executionEnv.source := by
      simpa using acceptOwnershipSource_ofNat (acceptOwnershipAfterPendingState evm).executionEnv
    rw [← hsource]
    simpa [acceptOwnershipAfterOwnerState] using
      storageLocStore_address_offset0 (acceptOwnershipAfterPendingState evm) ⟨0⟩
        (UInt256.ofNat (acceptOwnershipAfterPendingState evm).executionEnv.source.val)
        (ownable2StepSourceWord_canonical (acceptOwnershipAfterPendingState evm).executionEnv)
  exact assignStorageRef_storage_scalar_value (hbackend := rfl) (cfg := config)
    (stele := ownable2StepOldOwnerFrame (acceptOwnershipAfterPendingState evm))
    (evm := acceptOwnershipAfterPendingState evm)
    (evm' := acceptOwnershipAfterOwnerState evm) (slot := ownerRef)
    (er := { base := "_owner", steps := [] }) (ty := .elem .address)
    (loc := addrLoc ⟨0⟩)
    (value := .address (acceptOwnershipAfterPendingState evm).executionEnv.source)
    (hbase := ownable2StepOldOwnerStore_owner _) (her := her) (hty := hty) (hloc := by rfl)
    (hleaf := Or.inl ⟨_, rfl⟩) (hstore := hstore)

theorem evalExprs_acceptOwnership_event (evm evm' : EVM.State) :
    evalExprs? config (ownable2StepOldOwnerFrame evm) evm'
        [.var "oldOwner", sender] =
      .ok [.address (AccountAddress.ofNat (ownable2StepOldOwnerWord evm).toNat),
        .address evm'.executionEnv.source] := by
  simp [evalExprs?, evalExpr_ownable2StepOldOwner, evalExpr?, sender, envValue,
    EvalResult.bind, bind, pure]

/-- The `OwnershipTransferred(oldOwner, msg.sender)` log of `acceptOwnership`. -/
abbrev acceptOwnershipLog (evm : EVM.State) : LogEntry :=
  ownershipTransferredLog evm.executionEnv.codeOwner
    (ownable2StepOldOwnerWord (acceptOwnershipAfterPendingState evm))
    (UInt256.ofNat evm.executionEnv.source.val)

theorem ownable2StepAcceptOwnershipBodyReturns (evm : EVM.State)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hpending :
      UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩) solcAddrMask =
        UInt256.ofNat evm.executionEnv.source.val)
    (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork config contract evm ∅ acceptOwnershipTransition.body
      (.returned (ownable2StepOldOwnerFrame (acceptOwnershipAfterPendingState evm))
        (appendLog (acceptOwnershipAfterOwnerState evm) (acceptOwnershipLog evm)) none) := by
  refine ExecFuncBody.execBlockOK ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_acceptOwnership_pendingOwner_eq_true evm hpending)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr hperm)
      (evalExpr_acceptOwnership_zeroAddr evm) (acceptOwnershipAssignPending evm)) ?_
  refine ExecBlock.consNormal (ExecStmt.letDecl (evalExpr_ownable2StepOwner _ (by simp))) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr (by simpa [acceptOwnershipAfterPendingState] using hperm))
      (evalExpr_acceptOwnership_sender_afterPending evm)
      (acceptOwnershipAssignOwner evm)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.emit
      (by simpa [acceptOwnershipAfterOwnerState_executionEnv,
        acceptOwnershipAfterPendingState_executionEnv] using hperm)
      (evalExprs_acceptOwnership_event _ _)
      (by
        rw [acceptOwnershipAfterOwnerState_executionEnv,
          acceptOwnershipAfterPendingState_executionEnv, emitLog?_ownershipTransferred,
          ownable2StepOldOwnerWord_ofNat_address])) ?_
  exact ExecBlock.nil

/-- Static mode: the body halts at its first write (clearing `_pendingOwner`). -/
theorem ownable2StepAcceptOwnershipBodyStatic (evm : EVM.State)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hpending :
      UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩) solcAddrMask =
        UInt256.ofNat evm.executionEnv.source.val)
    (hperm : evm.executionEnv.perm = false) :
    ExecTransitionBody fork config contract evm ∅ acceptOwnershipTransition.body .staticViolation := by
  refine ExecFuncBody.execBlockStatic ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalExpr_acceptOwnership_pendingOwner_eq_true evm hpending)) ?_
  exact ExecBlock.consStatic
    (ExecStmt.assignStatic (evalExpr_acceptOwnership_zeroAddr evm)
      (acceptOwnershipAssignPending evm) hperm)

theorem ownable2StepAcceptOwnershipBodyReverts_pendingOwner (evm : EVM.State)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hpending :
      UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨1⟩) solcAddrMask ≠
        UInt256.ofNat evm.executionEnv.source.val) :
    ExecTransitionBody fork config contract evm ∅ acceptOwnershipTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  exact ExecBlock.consRevert
    (ExecStmt.requireFalse (evalExpr_acceptOwnership_pendingOwner_eq_false evm hpending))

set_option maxHeartbeats 1000000 in
theorem ownable2StepX_acceptOwnership_success {σ σ₀ A I} {g : Sat256}
    (hpending :
      UInt256.land (acceptOwnershipPendingOwnerWord σ I) solcAddrMask =
        ownable2StepSourceWord I)
    (hreach : ∃ k C, RD fork ownable2StepBenchBytecode I g
      (initState σ σ₀ g A I) ⟨99⟩ [ownable2StepSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    (I.perm = true ∧ RDret fork ownable2StepBenchBytecode g (initState σ σ₀ g A I)
      (acceptOwnershipAfterOwnerMap σ I) ByteArray.empty
      ((initState σ σ₀ g A I).substate.logSeries.push
        (ownershipTransferredLog I.codeOwner
          (UInt256.land (acceptOwnershipOwnerWordAfterPending σ I) solcAddrMask)
          (ownable2StepSourceWord I))))
    ∨ (I.perm = false ∧ RDstatic fork ownable2StepBenchBytecode g (initState σ σ₀ g A I)) := by
  rw [ownershipTransferredLog_eq_logEntry (mem := solcFreePtrMem) (a := ⟨128⟩)]
  obtain ⟨_, _, rd99⟩ := hreach
  have rd202 := evm_run rd99 with [jumpdest, push2 ⟨97⟩, push2 ⟨202⟩, jump (by jump_dest)]
  have rd203 := evm_run rd202 with [jumpdest, push1 ⟨1⟩]
  obtain ⟨_, _, rd206₀⟩ := rd203.sload (by decide) (by evm_ov)
  obtain ⟨_, _, rd206⟩ : ∃ k C, RD fork ownable2StepBenchBytecode I g
      (initState σ σ₀ g A I) ⟨206⟩
      [acceptOwnershipPendingOwnerWord σ I, ⟨97⟩, ownable2StepSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
    exact ⟨_, _, by simpa [acceptOwnershipPendingOwnerWord] using rd206₀⟩
  have rd219₀ := evm_run rd206 with [
    caller, swap1, push1 ⟨1⟩, push1 ⟨1⟩, push1 ⟨160⟩, shl, sub, and, dup2, eq]
  have hmask :
      UInt256.land solcAddrMask (acceptOwnershipPendingOwnerWord σ I) =
        ownable2StepSourceWord I := by
    rw [Reasoning.Theory.u256_land_comm, hpending]
  have heq :
      UInt256.eq (UInt256.ofNat I.source.val)
        (UInt256.land
          (UInt256.sub (UInt256.shiftLeft (⟨1⟩ : UInt256) ⟨160⟩) ⟨1⟩)
          (acceptOwnershipPendingOwnerWord σ I)) = ⟨1⟩ := by
    change UInt256.eq (ownable2StepSourceWord I)
      (UInt256.land solcAddrMask (acceptOwnershipPendingOwnerWord σ I)) = ⟨1⟩
    rw [hmask, u256_eq_refl]
  have rd219 := rd219₀
  rw [heq] at rd219
  have rd263 := evm_run rd219 with [push2 ⟨263⟩, jumpiT (by decide) (by jump_dest)]
  have rd431 := evm_run rd263 with [jumpdest, push2 ⟨272⟩, dup2, push2 ⟨431⟩,
    jump (by jump_dest)]
  have rd435 := evm_run rd431 with [jumpdest, push1 ⟨1⟩, dup1]
  obtain ⟨_, _, rd436₀⟩ := rd435.sload (by decide) (by evm_ov)
  obtain ⟨_, _, rd436⟩ : ∃ k C, RD fork ownable2StepBenchBytecode I g
      (initState σ σ₀ g A I) ⟨436⟩
      [acceptOwnershipPendingOwnerWord σ I, ⟨1⟩, ownable2StepSourceWord I, ⟨272⟩,
        ownable2StepSourceWord I, ⟨97⟩, ownable2StepSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
    exact ⟨_, _, by simpa [acceptOwnershipPendingOwnerWord, ownable2StepSourceWord] using rd436₀⟩
  have rd446₀ := evm_run rd436 with [
    push1 ⟨1⟩, push1 ⟨1⟩, push1 ⟨160⟩, shl, sub, not, and]
  have hclear :
      UInt256.land (UInt256.lnot solcAddrMask) (acceptOwnershipPendingOwnerWord σ I) =
        acceptOwnershipClearPendingWord (acceptOwnershipPendingOwnerWord σ I) := by
    rw [Reasoning.Theory.u256_land_comm]
    exact (acceptOwnershipSetAddressZero_eq (acceptOwnershipPendingOwnerWord σ I)).symm
  have rd446 := rd446₀
  rw [show UInt256.lnot
        (UInt256.sub (UInt256.shiftLeft (⟨1⟩ : UInt256) ⟨160⟩) ⟨1⟩) =
        UInt256.lnot solcAddrMask by decide] at rd446
  rw [hclear] at rd446
  have rd447 := evm_run rd446 with [swap1]
  by_cases hp : I.perm = true
  swap
  · have hpf : I.perm = false := by simpa using hp
    exact Or.inr ⟨hpf, rd447.sstoreStatic hpf (by decide) (by evm_ov)⟩
  refine Or.inl ⟨hp, ?_⟩
  obtain ⟨_, _, rd448₀⟩ := rd447.sstore hp (by decide) (by evm_ov)
  obtain ⟨_, _, rd448⟩ : ∃ k C, RD fork ownable2StepBenchBytecode I g
      (initState σ σ₀ g A I) ⟨448⟩
      [ownable2StepSourceWord I, ⟨272⟩, ownable2StepSourceWord I, ⟨97⟩,
        ownable2StepSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      (acceptOwnershipAfterPendingMap σ I) k C := by
    exact ⟨_, _, by
      simpa [acceptOwnershipAfterPendingMap] using rd448₀⟩
  let σp := acceptOwnershipAfterPendingMap σ I
  have rd454 := evm_run rd448 with [push2 ⟨272⟩, dup2, push0, dup1]
  obtain ⟨_, _, rd455₀⟩ := rd454.sload (by decide) (by evm_ov)
  obtain ⟨_, _, rd455⟩ : ∃ k C, RD fork ownable2StepBenchBytecode I g
      (initState σ σ₀ g A I) ⟨455⟩
      [acceptOwnershipOwnerWordAfterPending σ I, ⟨0⟩, ownable2StepSourceWord I, ⟨272⟩,
        ownable2StepSourceWord I, ⟨272⟩, ownable2StepSourceWord I, ⟨97⟩,
        ownable2StepSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty (σp) k C := by
    exact ⟨_, _, by simpa [σp, acceptOwnershipOwnerWordAfterPending] using rd455₀⟩
  have rd478 := evm_run rd455 with [
    push1 ⟨1⟩, push1 ⟨1⟩, push1 ⟨160⟩, shl, sub, dup4, dup2, and,
    push1 ⟨1⟩, push1 ⟨1⟩, push1 ⟨160⟩, shl, sub, not, dup4, and, dup2]
  have rd479₀ := RD.or rd478 (by decide) (by evm_ov)
  have rd480₀ := evm_run rd479₀ with [dup5]
  have hset :
      UInt256.lor
          (UInt256.land solcAddrMask (ownable2StepSourceWord I))
          (UInt256.land (acceptOwnershipOwnerWordAfterPending σ I) (UInt256.lnot solcAddrMask)) =
        acceptOwnershipSetOwnerWord σ I := by
    unfold acceptOwnershipSetOwnerWord ownable2StepSetAddressWord acceptOwnershipSourceWord
      ownable2StepSourceWord
    rw [Reasoning.Theory.u256_land_comm solcAddrMask (UInt256.ofNat I.source.val)]
    rw [u256_lor_comm]
  have rd480 := rd480₀
  rw [show UInt256.sub (UInt256.shiftLeft (⟨1⟩ : UInt256) ⟨160⟩) ⟨1⟩ =
        solcAddrMask by decide] at rd480
  rw [hset] at rd480
  obtain ⟨_, _, rd481₀⟩ := rd480.sstore hp (by decide) (by evm_ov)
  obtain ⟨_, _, rd481⟩ : ∃ k C, RD fork ownable2StepBenchBytecode I g
      (initState σ σ₀ g A I) ⟨481⟩
      [UInt256.land solcAddrMask (ownable2StepSourceWord I), solcAddrMask,
        acceptOwnershipOwnerWordAfterPending σ I, ⟨0⟩, ownable2StepSourceWord I, ⟨272⟩,
        ownable2StepSourceWord I, ⟨272⟩, ownable2StepSourceWord I, ⟨97⟩,
        ownable2StepSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      (acceptOwnershipAfterOwnerMap σ I) k C := by
    exact ⟨_, _, by
      simpa [acceptOwnershipAfterOwnerMap, σp] using rd481₀⟩
  rw [solcAddrMask_clean_left (ownable2StepSourceWord_canonical I)] at rd481
  have rd491pre := evm_run rd481 with [
    push1 ⟨64⟩,
    raw mload 0 ⟨128⟩ (UInt256.ofNat 3) (by decide)
      mem_cost solcFreePtrMem_mload64 (by decide) (by evm_ov),
    swap2, swap1, swap3, and, swap3, dup4, swap2]
  have rd524 := rd491pre.pushConst ownershipTransferredTopic (width := 32) (op := .PUSH32)
    (by decide +kernel) (by decide +kernel) (by evm_ov)
  have rd526 := evm_run rd524 with [swap2, swap1]
  have rd527 := rd526.log3 0 (UInt256.ofNat 3) (by decide) hp mem_cost
    (by decide) (by evm_ov)
  have rd529 := evm_run rd527 with [pop, pop, jump (by jump_dest)]
  have rd272 := evm_run rd529 with [jumpdest, pop, jump (by jump_dest)]
  have rd97 := evm_run rd272 with [jumpdest, pop, jump (by jump_dest)]
  have rd98 := evm_run rd97 with [jumpdest]
  exact rd98.stop (by decide) (by evm_ov)

set_option maxHeartbeats 1000000 in
theorem ownable2StepX_acceptOwnership_revert_pendingOwner {σ σ₀ A I} {g : Sat256}
    (hpending :
      UInt256.land (acceptOwnershipPendingOwnerWord σ I) solcAddrMask ≠
        ownable2StepSourceWord I)
    (hreach : ∃ k C, RD fork ownable2StepBenchBytecode I g
      (initState σ σ₀ g A I) ⟨99⟩ [ownable2StepSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork ownable2StepBenchBytecode g (initState σ σ₀ g A I) := by
  obtain ⟨_, _, rd99⟩ := hreach
  have rd202 := evm_run rd99 with [jumpdest, push2 ⟨97⟩, push2 ⟨202⟩, jump (by jump_dest)]
  have rd203 := evm_run rd202 with [jumpdest, push1 ⟨1⟩]
  obtain ⟨_, _, rd206₀⟩ := rd203.sload (by decide) (by evm_ov)
  obtain ⟨_, _, rd206⟩ : ∃ k C, RD fork ownable2StepBenchBytecode I g
      (initState σ σ₀ g A I) ⟨206⟩
      [acceptOwnershipPendingOwnerWord σ I, ⟨97⟩, ownable2StepSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
    exact ⟨_, _, by simpa [acceptOwnershipPendingOwnerWord] using rd206₀⟩
  have rd219₀ := evm_run rd206 with [
    caller, swap1, push1 ⟨1⟩, push1 ⟨1⟩, push1 ⟨160⟩, shl, sub, and, dup2, eq]
  have hmask :
      UInt256.land solcAddrMask (acceptOwnershipPendingOwnerWord σ I) ≠
        ownable2StepSourceWord I := by
    intro h
    exact hpending (by rw [Reasoning.Theory.u256_land_comm] at h; exact h)
  have hneq :
      UInt256.ofNat I.source.val ≠
        UInt256.land
          (UInt256.sub (UInt256.shiftLeft (⟨1⟩ : UInt256) ⟨160⟩) ⟨1⟩)
          (acceptOwnershipPendingOwnerWord σ I) := by
    change ownable2StepSourceWord I ≠
      UInt256.land solcAddrMask (acceptOwnershipPendingOwnerWord σ I)
    exact fun h => hmask h.symm
  have heq :
      UInt256.eq (UInt256.ofNat I.source.val)
        (UInt256.land
          (UInt256.sub (UInt256.shiftLeft (⟨1⟩ : UInt256) ⟨160⟩) ⟨1⟩)
          (acceptOwnershipPendingOwnerWord σ I)) = ⟨0⟩ := by
    exact u256_eq_of_ne hneq
  have rd219 := rd219₀
  rw [heq] at rd219
  have rd223 := evm_run rd219 with [push2 ⟨263⟩, jumpiNT (by decide)]
  have rd236 := evm_run rd223 with [
    push1 ⟨64⟩,
    raw mload 0 ⟨128⟩ (UInt256.ofNat 3) (by decide)
      mem_cost solcFreePtrMem_mload64 (by decide) (by evm_ov),
    push4 ⟨0x118cdaa7⟩, push1 ⟨224⟩, shl, dup2,
    raw mstore 6 (solcReturnMem ownable2StepUnauthorizedSelector) (UInt256.ofNat 5)
      (by decide) mem_cost
      (by
        rw [show (⟨128⟩ : UInt256).toNat = 128 from by decide]
        rfl)
      (by decide) (by evm_ov)]
  have rd253 := evm_run rd236 with [
    push1 ⟨1⟩, push1 ⟨1⟩, push1 ⟨160⟩, shl, sub, dup3, and, push1 ⟨4⟩, dup3,
    add]
  have rd254₀ := evm_run rd253 with [
    raw mstore 3 (ownable2StepUnauthorizedMem (ownable2StepSourceWord I)) (UInt256.ofNat 6)
      (by decide) mem_cost
      (by
        rw [show UInt256.sub (UInt256.shiftLeft (⟨1⟩ : UInt256) ⟨160⟩) ⟨1⟩ =
          solcAddrMask from by decide]
        rw [show (⟨128⟩ : UInt256) + ⟨4⟩ = ⟨132⟩ from by decide]
        rw [show (⟨132⟩ : UInt256).toNat = 132 from by decide]
        rw [Reasoning.Theory.u256_land_comm (UInt256.ofNat I.source.val) solcAddrMask]
        simp [ownable2StepUnauthorizedMem, ownable2StepSourceWord])
      (by decide) (by evm_ov),
    push1 ⟨36⟩, add]
  have rd262 := evm_run rd254₀ with [
    jumpdest, push1 ⟨64⟩,
    raw mload 0 ⟨128⟩ (UInt256.ofNat 6) (by decide)
      mem_cost (ownable2StepUnauthorizedMem_mload64 (ownable2StepSourceWord I))
      (by decide) (by evm_ov),
    dup1, swap2, sub, swap1]
  exact rd262.rev 0 (by decide) mem_cost (by evm_ov)

theorem ownable2StepAcceptOwnershipSelector_size {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0x79, 0xba, 0x50, 0x97]⟩) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (⟨#[0x79, 0xba, 0x50, 0x97]⟩ : ByteArray).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem ownable2StepDispatch_acceptOwnership {cd : ByteArray}
    (hsel : ((⟨#[0x79, 0xba, 0x50, 0x97]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg contract cd = some acceptOwnershipTransition := by
  refine dispatchMsg_eq_some_of_split (pre := [])
    (post := [ownerTransition, pendingOwnerTransition, renounceOwnershipTransition,
      transferOwnershipTransition])
    rfl rfl ?_ (by rw [selectorOf, acceptOwnershipSelectorBytes]; exact hsel)
  intro t ht
  simp at ht

theorem ownable2StepDecode_acceptOwnership {I : ExecutionEnv} (hsz : 4 ≤ I.calldata.size) :
    decodeCalldata (acceptOwnershipTransition.params.map Param.name)
      (transitionSignature acceptOwnershipTransition).paramTypes I.calldata = some ∅ := by
  show decodeCalldata [] [] I.calldata = some ∅
  exact decodeCalldata_empty_ok hsz

theorem ownable2StepAcceptOwnershipBody {σ σ₀ A I}
    {g : UInt256}
    (hcode : I.code = ownable2StepBenchBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsel : selIs I ⟨#[0x79, 0xba, 0x50, 0x97]⟩)
    (hreach : ∃ k C, RD fork ownable2StepBenchBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨99⟩
      [ownable2StepSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      σ k C) :
    runtimeRefinementFor fork config contract σ σ₀ g A I := by
  have _hsize : I.calldata.size < UInt256.size := hsize
  have hsz := ownable2StepAcceptOwnershipSelector_size hsel
  have hd := ownable2StepDispatch_acceptOwnership (cd := I.calldata) hsel
  have hdec := ownable2StepDecode_acceptOwnership (I := I) hsz
  let evmS := initState σ σ₀ (Sat256.ofUInt256 g) A I
  by_cases hpending :
      UInt256.land (acceptOwnershipPendingOwnerWord σ I) solcAddrMask =
        ownable2StepSourceWord I
  · have hpendingStele :
        UInt256.land (Stele.EVM.storageLoad evmS evmS.executionEnv.codeOwner ⟨1⟩) solcAddrMask =
          UInt256.ofNat evmS.executionEnv.source.val := by
      simpa [evmS, initState, Stele.EVM.storageLoad, State.lookupAccount,
        acceptOwnershipPendingOwnerWord, ownable2StepSourceWord] using hpending
    by_cases hperm : I.perm = true
    · have hbody := ownable2StepAcceptOwnershipBodyReturns (fork := fork) (hperm := hperm) evmS
        (by simp only [evmS, initState]; exact hwv) hpendingStele
      exact (permSplit_true hperm (ownable2StepX_acceptOwnership_success
          (g := Sat256.ofUInt256 g) hpending hreach))
        |>.reEquivExecutionGen hcode hd hdec hbody
          (by
            simp only [appendLog]
            rw [acceptOwnershipAfterOwnerState_accountMap,
              acceptOwnershipAfterPendingState_accountMap]
            simp [evmS, initState, acceptOwnershipAfterOwnerMap, acceptOwnershipAfterPendingMap,
              acceptOwnershipPendingOwnerWord, acceptOwnershipOwnerWordAfterPending,
              acceptOwnershipSetOwnerWord, acceptOwnershipAfterPendingState_accountMap,
              acceptOwnershipAfterPendingState_executionEnv, Stele.EVM.storageLoad,
              State.lookupAccount, Account.lookupStorage, acceptOwnershipSourceWord])
          (returnEquiv.fallthrough rfl rfl (by native_decide))
          (hLogs := by
            simp [evmS, initState, appendLog, acceptOwnershipLog,
              acceptOwnershipAfterOwnerState_substate, ownable2StepOldOwnerWord,
              acceptOwnershipOwnerWordAfterPending,
              acceptOwnershipAfterPendingMap, acceptOwnershipPendingOwnerWord,
              acceptOwnershipAfterPendingState_accountMap,
              acceptOwnershipAfterPendingState_executionEnv, Stele.EVM.storageLoad,
              State.lookupAccount, Account.lookupStorage, ownable2StepSourceWord])
    · have hpf : I.perm = false := by simpa using hperm
      have hbody := ownable2StepAcceptOwnershipBodyStatic (fork := fork) evmS
        (by simp only [evmS, initState]; exact hwv) hpendingStele
        (by simp only [evmS, initState]; exact hpf)
      exact (permSplit_false hpf (ownable2StepX_acceptOwnership_success
          (g := Sat256.ofUInt256 g) hpending hreach))
        |>.reEquivStaticHalt hcode hd hdec hbody
  · have hpendingStele :
        UInt256.land (Stele.EVM.storageLoad evmS evmS.executionEnv.codeOwner ⟨1⟩) solcAddrMask ≠
          UInt256.ofNat evmS.executionEnv.source.val := by
      intro h
      apply hpending
      simpa [evmS, initState, Stele.EVM.storageLoad, State.lookupAccount,
        acceptOwnershipPendingOwnerWord, ownable2StepSourceWord] using h
    have hbody := ownable2StepAcceptOwnershipBodyReverts_pendingOwner (fork := fork) evmS
      (by simp only [evmS, initState]; exact hwv) hpendingStele
    exact (ownable2StepX_acceptOwnership_revert_pendingOwner (g := Sat256.ofUInt256 g)
        hpending hreach)
      |>.reEquivExecutionRevert hcode hd hdec hbody

end OpenZeppelinBench.Ownable2Step
