import Examples.VyperERC20.TransferFrom

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000
set_option maxHeartbeats 20000000
set_option linter.unusedSimpArgs false

namespace VyperERC20

theorem erc20TransferFromX_insufficientAllowanceFromEntry {σ σ₀ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hsz100 : 100 ≤ I.calldata.size)
    (hsize : I.calldata.size < UInt256.size)
    (hcanonFrom : (transferFromFromWord I).toNat < EVM.addressModulus)
    (hcanonTo : (transferFromToWord I).toNat < EVM.addressModulus)
    (hlt : (transferFromCurrentAllowanceWord (initState σ σ₀ g A I) I).toNat <
      (transferFromValueWord I).toNat)
    (hreach : ∃ k C, RD fork vyperERC20Bytecode I g (initState σ σ₀ g A I) ⟨331⟩
      [transferFromSelectorWord] transferFromDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    RDrev fork vyperERC20Bytecode g (initState σ σ₀ g A I) := by
  have h412 := erc20X_transferFromAfterAllowanceLoad
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g)
    hwv hsz100 hsize hcanonFrom hcanonTo hreach
  exact erc20TransferFromX_insufficientAllowance
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g)
    hlt h412

theorem erc20TransferFromX_insufficientBalanceFromEntry {σ σ₀ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hsz100 : 100 ≤ I.calldata.size)
    (hsize : I.calldata.size < UInt256.size)
    (hcanonFrom : (transferFromFromWord I).toNat < EVM.addressModulus)
    (hcanonTo : (transferFromToWord I).toNat < EVM.addressModulus)
    (hallowance : (transferFromValueWord I).toNat ≤
      (transferFromCurrentAllowanceWord (initState σ σ₀ g A I) I).toNat)
    (hlt : (transferFromFromBalanceWord (initState σ σ₀ g A I) I).toNat <
      (transferFromValueWord I).toNat)
    (hreach : ∃ k C, RD fork vyperERC20Bytecode I g (initState σ σ₀ g A I) ⟨331⟩
      [transferFromSelectorWord] transferFromDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    RDrev fork vyperERC20Bytecode g (initState σ σ₀ g A I) := by
  have h412 := erc20X_transferFromAfterAllowanceLoad
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g)
    hwv hsz100 hsize hcanonFrom hcanonTo hreach
  have h423 := erc20X_transferFromAfterAllowanceGuard
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g)
    hallowance h412
  exact erc20TransferFromX_insufficientBalance
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g)
    hcanonFrom hlt h423

theorem erc20TransferFromX_balanceDebitUnderflowFromEntry {σ σ₀ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hperm : I.perm = true)
    (hsz100 : 100 ≤ I.calldata.size)
    (hsize : I.calldata.size < UInt256.size)
    (hcanonFrom : (transferFromFromWord I).toNat < EVM.addressModulus)
    (hcanonTo : (transferFromToWord I).toNat < EVM.addressModulus)
    (hallowance : (transferFromValueWord I).toNat ≤
      (transferFromCurrentAllowanceWord (initState σ σ₀ g A I) I).toNat)
    (hbalance : (transferFromValueWord I).toNat ≤
      (transferFromFromBalanceWord (initState σ σ₀ g A I) I).toNat)
    (hltDebit : (transferFromFromBalanceWord
      (transferFromAfterAllowanceState (initState σ σ₀ g A I) I) I).toNat <
      (transferFromValueWord I).toNat)
    (hreach : ∃ k C, RD fork vyperERC20Bytecode I g (initState σ σ₀ g A I) ⟨331⟩
      [transferFromSelectorWord] transferFromDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    RDrev fork vyperERC20Bytecode g (initState σ σ₀ g A I) := by
  have h412 := erc20X_transferFromAfterAllowanceLoad
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g)
    hwv hsz100 hsize hcanonFrom hcanonTo hreach
  have h423 := erc20X_transferFromAfterAllowanceGuard
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g)
    hallowance h412
  have h445 := erc20X_transferFromAfterBalanceGuard
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g)
    hcanonFrom hbalance h423
  have h492 := erc20X_transferFromBeforeAllowanceStore
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g)
    hcanonFrom hallowance h445
  have h493 := permSplit_true hperm (erc20X_transferFromAfterAllowanceStore
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g) h492)
  exact erc20TransferFromX_balanceDebitUnderflow
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g)
    hcanonFrom hltDebit h493

theorem erc20X_transferFromRuntimeEntry {σ σ₀ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hperm : I.perm = true)
    (hsz100 : 100 ≤ I.calldata.size)
    (hsize : I.calldata.size < UInt256.size)
    (hcanonFrom : (transferFromFromWord I).toNat < EVM.addressModulus)
    (hcanonTo : (transferFromToWord I).toNat < EVM.addressModulus)
    (hallowance : (transferFromValueWord I).toNat ≤
      (transferFromCurrentAllowanceWord (initState σ σ₀ g A I) I).toNat)
    (hbalance : (transferFromValueWord I).toNat ≤
      (transferFromFromBalanceWord (initState σ σ₀ g A I) I).toNat)
    (hbalanceDebit : (transferFromValueWord I).toNat ≤
      (transferFromFromBalanceWord
        (transferFromAfterAllowanceState (initState σ σ₀ g A I) I) I).toNat)
    (hfit : transferFromNewToNat (initState σ σ₀ g A I) I < UInt256.size)
    (hreach : ∃ k C, RD fork vyperERC20Bytecode I g (initState σ σ₀ g A I) ⟨331⟩
      [transferFromSelectorWord] transferFromDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    RDret fork vyperERC20Bytecode g (initState σ σ₀ g A I)
      (sstoreAccountMap I.codeOwner
        (sstoreAccountMap I.codeOwner
          (sstoreAccountMap I.codeOwner σ (transferFromAllowanceSlotI I)
            (transferFromAllowanceDebitWord (initState σ σ₀ g A I) I))
          (transferFromFromSlot I)
          (transferFromBalanceDebitWord
            (transferFromAfterAllowanceState (initState σ σ₀ g A I) I) I))
        (transferFromToSlot I) (transferFromNewToWord (initState σ σ₀ g A I) I))
      (UInt256.toByteArray (⟨1⟩ : UInt256))
      ((initState σ σ₀ g A I).substate.logSeries.push
        (ERC20.transferEventLog I.codeOwner (transferFromFromWord I) (transferFromToWord I)
          (transferFromValueWord I))) := by
  have h412 := erc20X_transferFromAfterAllowanceLoad
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g)
    hwv hsz100 hsize hcanonFrom hcanonTo hreach
  have h423 := erc20X_transferFromAfterAllowanceGuard
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g)
    hallowance h412
  have h445 := erc20X_transferFromAfterBalanceGuard
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g)
    hcanonFrom hbalance h423
  have h492 := erc20X_transferFromBeforeAllowanceStore
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g)
    hcanonFrom hallowance h445
  have h493 := permSplit_true hperm (erc20X_transferFromAfterAllowanceStore
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g) h492)
  have h526 := erc20X_transferFromBeforeFromStore
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g)
    hcanonFrom hbalanceDebit h493
  have h528 := erc20X_transferFromAfterFromStore
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g)
    hperm h526
  have h543 := erc20X_transferFromAfterToLoad
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g)
    hcanonTo h528
  have h561 := erc20X_transferFromBeforeToStore
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g)
    hfit h543
  have h563 := erc20X_transferFromAfterToStore
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g)
    hperm h561
  have h602 := erc20X_transferFromAfterLogTopics
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g) h563
  have h612 := erc20X_transferFromBeforeLog
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g) h602
  have h613 := erc20X_transferFromAfterLog
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g)
    hperm h612
  simpa [transferFromAccountMapAfterToI, transferFromAccountMapAfterBalanceI,
    transferFromAccountMapAfterAllowanceI, transferFromAllowanceDebitI] using
    (erc20X_transferFromReturnFromAfterLog
      (σ := σ) (σ₀ := σ₀) (A := A) (g := g) h613)

theorem erc20TransferFromX_overflow {σ σ₀ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hperm : I.perm = true)
    (hsz100 : 100 ≤ I.calldata.size)
    (hsize : I.calldata.size < UInt256.size)
    (hcanonFrom : (transferFromFromWord I).toNat < EVM.addressModulus)
    (hcanonTo : (transferFromToWord I).toNat < EVM.addressModulus)
    (hallowance : (transferFromValueWord I).toNat ≤
      (transferFromCurrentAllowanceWord (initState σ σ₀ g A I) I).toNat)
    (hbalance : (transferFromValueWord I).toNat ≤
      (transferFromFromBalanceWord (initState σ σ₀ g A I) I).toNat)
    (hbalanceDebit : (transferFromValueWord I).toNat ≤
      (transferFromFromBalanceWord
        (transferFromAfterAllowanceState (initState σ σ₀ g A I) I) I).toNat)
    (hover : UInt256.size ≤ transferFromNewToNat (initState σ σ₀ g A I) I)
    (hreach : ∃ k C, RD fork vyperERC20Bytecode I g (initState σ σ₀ g A I) ⟨331⟩
      [transferFromSelectorWord] transferFromDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    RDrev fork vyperERC20Bytecode g (initState σ σ₀ g A I) := by
  let evm0 := initState σ σ₀ g A I
  have h412 := erc20X_transferFromAfterAllowanceLoad
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g)
    hwv hsz100 hsize hcanonFrom hcanonTo hreach
  have h423 := erc20X_transferFromAfterAllowanceGuard
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g)
    hallowance h412
  have h445 := erc20X_transferFromAfterBalanceGuard
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g)
    hcanonFrom hbalance h423
  have h492 := erc20X_transferFromBeforeAllowanceStore
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g)
    hcanonFrom hallowance h445
  have h493 := permSplit_true hperm (erc20X_transferFromAfterAllowanceStore
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g) h492)
  have h526 := erc20X_transferFromBeforeFromStore
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g)
    hcanonFrom hbalanceDebit h493
  have h528 := erc20X_transferFromAfterFromStore
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g)
    hperm h526
  obtain ⟨k, C, rd528⟩ := h528
  have htoLoadRaw :
      transferFromToBalanceRawAfterBalance σ I
          (transferFromAllowanceDebitI σ σ₀ A I g)
          (transferFromBalanceDebitWord (transferFromAfterAllowanceState evm0 I) I) =
        transferFromToBalanceWord evm0 I := by
    simpa [evm0] using
      (transferFromToBalanceRawAfterBalance_initState
        (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g))
  have hoverRaw :
      UInt256.size ≤
        (transferFromToBalanceRawAfterBalance σ I
          (transferFromAllowanceDebitI σ σ₀ A I g)
          (transferFromBalanceDebitWord (transferFromAfterAllowanceState evm0 I) I)).toNat +
          (transferFromValueWord I).toNat := by
    rw [htoLoadRaw]
    simpa [evm0, transferFromNewToNat] using hover
  have hcreditGuardRaw :
      UInt256.lt
          (transferFromToBalanceRawAfterBalance σ I
            (transferFromAllowanceDebitI σ σ₀ A I g)
            (transferFromBalanceDebitWord (transferFromAfterAllowanceState evm0 I) I) +
            transferFromValueWord I)
          (transferFromToBalanceRawAfterBalance σ I
            (transferFromAllowanceDebitI σ σ₀ A I g)
            (transferFromBalanceDebitWord (transferFromAfterAllowanceState evm0 I) I)) = ⟨1⟩ := by
    simpa [u256_add_comm] using
      constructorCheckedAddOverflowLt
        (transferFromToBalanceRawAfterBalance σ I
          (transferFromAllowanceDebitI σ σ₀ A I g)
          (transferFromBalanceDebitWord (transferFromAfterAllowanceState evm0 I) I))
        (transferFromValueWord I) hoverRaw
  have h543 := erc20X_transferFromAfterToLoad
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g)
    hcanonTo ⟨k, C, rd528⟩
  obtain ⟨k1, C1, rdAfterLoad⟩ := h543
  have rd801 := evm_run rdAfterLoad with [
    push1 ⟨68⟩, calldataload,
    dup1, dup3, add, dup3, dup2, lt, push2 ⟨801⟩,
    jumpiT (by rw [show
        UInt256.lt
          (transferFromToBalanceRawAfterBalance σ I
            (transferFromAllowanceDebitI σ σ₀ A I g)
            (transferFromBalanceDebitWord (transferFromAfterAllowanceState evm0 I) I) +
            uInt256OfByteArray (I.calldata.readBytes (⟨68⟩ : UInt256).toNat 32))
          (transferFromToBalanceRawAfterBalance σ I
            (transferFromAllowanceDebitI σ σ₀ A I g)
            (transferFromBalanceDebitWord (transferFromAfterAllowanceState evm0 I) I)) = ⟨1⟩ by
          simpa [transferFromValueWord] using hcreditGuardRaw]; decide)
      (by jump_dest)]
  exact vyperRuntimeRevert801 (σ := σ) (σ₀ := σ₀)
    (A := A) (I := I) (g := g) rd801 rfl (by
      simp only [List.length_cons, List.length_nil]
      omega)

/-- Static mode: the run halts at the allowance `SSTORE`. -/
theorem erc20X_transferFromStatic {σ σ₀ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hpf : I.perm = false)
    (hsz100 : 100 ≤ I.calldata.size)
    (hsize : I.calldata.size < UInt256.size)
    (hcanonFrom : (transferFromFromWord I).toNat < EVM.addressModulus)
    (hcanonTo : (transferFromToWord I).toNat < EVM.addressModulus)
    (hallowance : (transferFromValueWord I).toNat ≤
      (transferFromCurrentAllowanceWord (initState σ σ₀ g A I) I).toNat)
    (hbalance : (transferFromValueWord I).toNat ≤
      (transferFromFromBalanceWord (initState σ σ₀ g A I) I).toNat)
    (hreach : ∃ k C, RD fork vyperERC20Bytecode I g (initState σ σ₀ g A I) ⟨331⟩
      [transferFromSelectorWord] transferFromDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    RDstatic fork vyperERC20Bytecode g (initState σ σ₀ g A I) := by
  have h412 := erc20X_transferFromAfterAllowanceLoad
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g)
    hwv hsz100 hsize hcanonFrom hcanonTo hreach
  have h423 := erc20X_transferFromAfterAllowanceGuard
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g)
    hallowance h412
  have h445 := erc20X_transferFromAfterBalanceGuard
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g)
    hcanonFrom hbalance h423
  have h492 := erc20X_transferFromBeforeAllowanceStore
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g)
    hcanonFrom hallowance h445
  exact permSplit_false hpf (erc20X_transferFromAfterAllowanceStore
    (σ := σ) (σ₀ := σ₀) (A := A) (g := g) h492)

theorem erc20TransferFromBodyCore
    {σ σ₀ A I} {g : UInt256}
    (hcode : I.code = vyperERC20Bytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsize : I.calldata.size < UInt256.size)
    (hd : dispatchMsg erc20Contract I.calldata = some transferFromTransition)
    (hsel : ((⟨#[0x23, 0xb8, 0x72, 0xdd]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hreach : ∃ k C, RD fork vyperERC20Bytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨331⟩
      [transferFromSelectorWord] transferFromDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    runtimeRefinementFor fork vyperERC20Config erc20Contract
      σ σ₀ g A I := by
  have hsz4 := erc20TransferFromSelector_size hsel
  let evmE := initState σ σ₀ (Sat256.ofUInt256 g) A I
  let evmS := evmE
  have hAllowance :
      transferFromCurrentAllowanceWord evmE I = transferFromCurrentAllowanceWord evmS I := rfl
  have hFromBalance :
      transferFromFromBalanceWord evmE I = transferFromFromBalanceWord evmS I := rfl
  have hAfterAllowanceFromBalance :
      transferFromFromBalanceWord (transferFromAfterAllowanceState evmE I) I =
        transferFromFromBalanceWord (transferFromAfterAllowanceState evmS I) I := rfl
  have hToBalance :
      transferFromToBalanceWord evmE I = transferFromToBalanceWord evmS I := rfl
  have hNewToNat : transferFromNewToNat evmE I = transferFromNewToNat evmS I := by
    rfl
  by_cases hsz100 : 100 ≤ I.calldata.size
  · by_cases hcanonFrom : (transferFromFromWord I).toNat < EVM.addressModulus
    · by_cases hcanonTo : (transferFromToWord I).toNat < EVM.addressModulus
      · have hdec := erc20Decode_transferFrom_ok (I := I) hsz100 hcanonFrom hcanonTo
        by_cases hallowance : (transferFromValueWord I).toNat ≤
            (transferFromCurrentAllowanceWord evmE I).toNat
        · by_cases hbalance : (transferFromValueWord I).toNat ≤
            (transferFromFromBalanceWord evmE I).toNat
          · by_cases hperm : I.perm = true
            swap
            · -- static mode: both sides halt at the allowance debit
              have hpf : I.perm = false := by simpa using hperm
              have hbody := erc20TransferFromBodyStatic (fork := fork) evmS I
                (by simp only [evmS, evmE, initState]; exact hwv)
                (by simpa [hAllowance] using hallowance)
                (by simpa [hFromBalance] using hbalance)
                (by simp only [evmS, evmE, initState]; exact hpf)
              exact (erc20X_transferFromStatic (g := Sat256.ofUInt256 g)
                  hwv hpf hsz100 hsize hcanonFrom hcanonTo
                  (by simpa [evmE] using hallowance)
                  (by simpa [evmE] using hbalance) hreach)
                |>.reEquivStaticHalt hcode hd hdec hbody
            by_cases hbalanceDebit : (transferFromValueWord I).toNat ≤
              (transferFromFromBalanceWord (transferFromAfterAllowanceState evmE I) I).toNat
            · by_cases hfit : transferFromNewToNat evmE I < UInt256.size
              · have hallowanceS :
                    (transferFromValueWord I).toNat ≤
                      (transferFromCurrentAllowanceWord evmS I).toNat := by
                  simpa [hAllowance] using hallowance
                have hbalanceS :
                    (transferFromValueWord I).toNat ≤
                      (transferFromFromBalanceWord evmS I).toNat := by
                  simpa [hFromBalance] using hbalance
                have hbalanceDebitS :
                    (transferFromValueWord I).toNat ≤
                      (transferFromFromBalanceWord
                        (transferFromAfterAllowanceState evmS I) I).toNat := by
                  simpa [hAfterAllowanceFromBalance] using hbalanceDebit
                have hbody := erc20TransferFromBodyReturns (fork := fork) (hperm := by assumption) evmS I
                  (by simp only [evmS, initState]; exact hwv)
                  hallowanceS hbalanceS hbalanceDebitS
                  (by simpa [hNewToNat] using hfit) hcanonFrom hcanonTo
                exact (erc20X_transferFromRuntimeEntry (g := Sat256.ofUInt256 g)
                    hwv hperm hsz100 hsize hcanonFrom hcanonTo
                    (by simpa [evmE] using hallowance)
                    (by simpa [evmE] using hbalance)
                    (by simpa [evmE] using hbalanceDebit)
                    (by simpa [evmE] using hfit) hreach)
                  |>.reEquivExecutionGen hcode hd hdec hbody
                    (by simp [evmE, evmS, initState, appendLog, transferFromPostState,
                      transferFromAfterBalanceState, transferFromAfterAllowanceState,
                      transferFromAllowanceSlot, transferFromAllowanceSlotI,
                      storageStore_accountMap])
                    (returnEquiv_of_encode Reasoning.Theory.boolTrueReturnEncoding)
                    (hLogs := by simp [evmE, evmS, appendLog, transferFromPostState,
                      transferFromAfterBalanceState, transferFromAfterAllowanceState,
                      storageStore_substate, initState])
              · have hover : UInt256.size ≤ transferFromNewToNat evmE I := by
                  omega
                have hallowanceS :
                    (transferFromValueWord I).toNat ≤
                      (transferFromCurrentAllowanceWord evmS I).toNat := by
                  simpa [hAllowance] using hallowance
                have hbalanceS :
                    (transferFromValueWord I).toNat ≤
                      (transferFromFromBalanceWord evmS I).toNat := by
                  simpa [hFromBalance] using hbalance
                have hbalanceDebitS :
                    (transferFromValueWord I).toNat ≤
                      (transferFromFromBalanceWord
                        (transferFromAfterAllowanceState evmS I) I).toNat := by
                  simpa [hAfterAllowanceFromBalance] using hbalanceDebit
                have hbody := erc20TransferFromBodyReverts_overflow (fork := fork) (hperm := by assumption) evmS I
                  (by simp only [evmS, initState]; exact hwv)
                  hallowanceS hbalanceS hbalanceDebitS
                  (by simpa [hNewToNat] using hover)
                exact (erc20TransferFromX_overflow (g := Sat256.ofUInt256 g)
                    hwv hperm hsz100 hsize hcanonFrom hcanonTo
                    (by simpa [evmE] using hallowance)
                    (by simpa [evmE] using hbalance)
                    (by simpa [evmE] using hbalanceDebit)
                    (by simpa [evmE] using hover) hreach)
                  |>.reEquivExecutionRevert hcode hd hdec hbody
            · have hltDebit :
                  (transferFromFromBalanceWord (transferFromAfterAllowanceState evmE I) I).toNat <
                    (transferFromValueWord I).toNat := by
                omega
              have hbody := erc20TransferFromBodyReverts_balanceDebit (fork := fork) (hperm := by assumption) evmS I
                (by simp only [evmS, initState]; exact hwv)
                (by simpa [hAllowance] using hallowance)
                (by simpa [hFromBalance] using hbalance)
                (by simpa [hAfterAllowanceFromBalance] using hltDebit)
              exact (erc20TransferFromX_balanceDebitUnderflowFromEntry (g := Sat256.ofUInt256 g)
                  hwv hperm hsz100 hsize hcanonFrom hcanonTo
                  (by simpa [evmE] using hallowance)
                  (by simpa [evmE] using hbalance)
                  (by simpa [evmE] using hltDebit) hreach)
                |>.reEquivExecutionRevert hcode hd hdec hbody
          · have hlt : (transferFromFromBalanceWord evmE I).toNat <
                (transferFromValueWord I).toNat := by
              omega
            have hbody := erc20TransferFromBodyReverts_balance (fork := fork) evmS I
              (by simp only [evmS, initState]; exact hwv)
              (by simpa [hAllowance] using hallowance)
              (by simpa [hFromBalance] using hlt)
            exact (erc20TransferFromX_insufficientBalanceFromEntry (g := Sat256.ofUInt256 g)
                hwv hsz100 hsize hcanonFrom hcanonTo
                (by simpa [evmE] using hallowance)
                (by simpa [evmE] using hlt) hreach)
              |>.reEquivExecutionRevert hcode hd hdec hbody
        · have hlt :
              (transferFromCurrentAllowanceWord evmE I).toNat <
                (transferFromValueWord I).toNat := by
            omega
          have hbody := erc20TransferFromBodyReverts_allowance (fork := fork) evmS I
            (by simp only [evmS, initState]; exact hwv)
            (by simpa [hAllowance] using hlt)
          exact (erc20TransferFromX_insufficientAllowanceFromEntry (g := Sat256.ofUInt256 g)
              hwv hsz100 hsize hcanonFrom hcanonTo
              (by simpa [evmE] using hlt) hreach)
            |>.reEquivExecutionRevert hcode hd hdec hbody
      · have hdec := erc20Decode_transferFrom_none_noncanon_to (I := I) hsz100 hcanonFrom hcanonTo
        exact (erc20TransferFromX_noncanon_to (g := Sat256.ofUInt256 g)
            hwv hsz100 hsize hcanonFrom hcanonTo hreach)
          |>.reEquivDecodingFailed hcode hd hdec
    · have hdec := erc20Decode_transferFrom_none_noncanon_from (I := I) hsz100 hcanonFrom
      exact (erc20TransferFromX_noncanon_from (g := Sat256.ofUInt256 g)
          hwv hsz100 hsize hcanonFrom hreach)
        |>.reEquivDecodingFailed hcode hd hdec
  · have hshort : I.calldata.size < 100 := by
      omega
    have hdec := erc20Decode_transferFrom_none_short (I := I) hsz4 hshort
    exact (erc20TransferFromX_shortarg (g := Sat256.ofUInt256 g) hwv hsize hshort hreach)
      |>.reEquivDecodingFailed hcode hd hdec

end VyperERC20
