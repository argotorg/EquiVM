import Examples.VyperERC20.TransferFrom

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
    (hlt : (transferFromCurrentAllowanceWord σ I).toNat <
      (transferFromValueWord I).toNat)
    (hreach : ∃ k C, RD vyperERC20Bytecode I g (initState σ σ₀ g A I) ⟨331⟩
      [transferFromSelectorWord] transferFromDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    RDrev vyperERC20Bytecode g (initState σ σ₀ g A I) := by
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
      (transferFromCurrentAllowanceWord σ I).toNat)
    (hlt : (transferFromFromBalanceWord σ I).toNat <
      (transferFromValueWord I).toNat)
    (hreach : ∃ k C, RD vyperERC20Bytecode I g (initState σ σ₀ g A I) ⟨331⟩
      [transferFromSelectorWord] transferFromDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    RDrev vyperERC20Bytecode g (initState σ σ₀ g A I) := by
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
      (transferFromCurrentAllowanceWord σ I).toNat)
    (hbalance : (transferFromValueWord I).toNat ≤
      (transferFromFromBalanceWord σ I).toNat)
    (hltDebit : (transferFromFromBalanceWord
      (transferFromAllowanceMap σ I) I).toNat <
      (transferFromValueWord I).toNat)
    (hreach : ∃ k C, RD vyperERC20Bytecode I g (initState σ σ₀ g A I) ⟨331⟩
      [transferFromSelectorWord] transferFromDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    RDrev vyperERC20Bytecode g (initState σ σ₀ g A I) := by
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
      (transferFromCurrentAllowanceWord σ I).toNat)
    (hbalance : (transferFromValueWord I).toNat ≤
      (transferFromFromBalanceWord σ I).toNat)
    (hbalanceDebit : (transferFromValueWord I).toNat ≤
      (transferFromFromBalanceWord
        (transferFromAllowanceMap σ I) I).toNat)
    (hfit : transferFromNewToNat σ I < UInt256.size)
    (hreach : ∃ k C, RD vyperERC20Bytecode I g (initState σ σ₀ g A I) ⟨331⟩
      [transferFromSelectorWord] transferFromDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    RDret vyperERC20Bytecode g (initState σ σ₀ g A I)
      (sstoreAccountMap I.codeOwner
        (sstoreAccountMap I.codeOwner
          (sstoreAccountMap I.codeOwner σ (transferFromAllowanceSlotI I)
            (transferFromAllowanceDebitWord σ I))
          (transferFromFromSlot I)
          (transferFromBalanceDebitWord
            (transferFromAllowanceMap σ I) I))
        (transferFromToSlot I) (transferFromNewToWord σ I))
      (UInt256.toByteArray (⟨1⟩ : UInt256)) := by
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
      (transferFromCurrentAllowanceWord σ I).toNat)
    (hbalance : (transferFromValueWord I).toNat ≤
      (transferFromFromBalanceWord σ I).toNat)
    (hbalanceDebit : (transferFromValueWord I).toNat ≤
      (transferFromFromBalanceWord
        (transferFromAllowanceMap σ I) I).toNat)
    (hover : UInt256.size ≤ transferFromNewToNat σ I)
    (hreach : ∃ k C, RD vyperERC20Bytecode I g (initState σ σ₀ g A I) ⟨331⟩
      [transferFromSelectorWord] transferFromDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    RDrev vyperERC20Bytecode g (initState σ σ₀ g A I) := by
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
          (transferFromBalanceDebitWord (transferFromAllowanceMap σ I) I) =
        transferFromToBalanceWord σ I := by
    simpa [evm0] using
      (transferFromToBalanceRawAfterBalance_eq σ I)
  have hoverRaw :
      UInt256.size ≤
        (transferFromToBalanceRawAfterBalance σ I
          (transferFromAllowanceDebitI σ σ₀ A I g)
          (transferFromBalanceDebitWord (transferFromAllowanceMap σ I) I)).toNat +
          (transferFromValueWord I).toNat := by
    rw [htoLoadRaw]
    simpa [evm0, transferFromNewToNat] using hover
  have hcreditGuardRaw :
      UInt256.lt
          (transferFromToBalanceRawAfterBalance σ I
            (transferFromAllowanceDebitI σ σ₀ A I g)
            (transferFromBalanceDebitWord (transferFromAllowanceMap σ I) I) +
            transferFromValueWord I)
          (transferFromToBalanceRawAfterBalance σ I
            (transferFromAllowanceDebitI σ σ₀ A I g)
            (transferFromBalanceDebitWord (transferFromAllowanceMap σ I) I)) = ⟨1⟩ := by
    simpa [u256_add_comm] using
      constructorCheckedAddOverflowLt
        (transferFromToBalanceRawAfterBalance σ I
          (transferFromAllowanceDebitI σ σ₀ A I g)
          (transferFromBalanceDebitWord (transferFromAllowanceMap σ I) I))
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
            (transferFromBalanceDebitWord (transferFromAllowanceMap σ I) I) +
            uInt256OfByteArray (I.calldata.readBytes (⟨68⟩ : UInt256).toNat 32))
          (transferFromToBalanceRawAfterBalance σ I
            (transferFromAllowanceDebitI σ σ₀ A I g)
            (transferFromBalanceDebitWord (transferFromAllowanceMap σ I) I)) = ⟨1⟩ by
          simpa [transferFromValueWord] using hcreditGuardRaw]; decide)
      (by vyper_erc20_transferFrom_decode)]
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
      (transferFromCurrentAllowanceWord σ I).toNat)
    (hbalance : (transferFromValueWord I).toNat ≤
      (transferFromFromBalanceWord σ I).toNat)
    (hreach : ∃ k C, RD vyperERC20Bytecode I g (initState σ σ₀ g A I) ⟨331⟩
      [transferFromSelectorWord] transferFromDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C) :
    RDstatic vyperERC20Bytecode g (initState σ σ₀ g A I) := by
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

section Boundary

variable {σ : AccountMap} {I : ExecutionEnv} {acc : Account}

theorem transferFromCurrentAllowanceWord_of_get? (hacc : σ.get? I.codeOwner = some acc) :
    transferFromCurrentAllowanceWord σ I = transferFromCurrentAllowanceOf acc.storage I I :=
  solcSlotWord_of_get? hacc _

theorem transferFromFromBalanceWord_of_get? (hacc : σ.get? I.codeOwner = some acc) :
    transferFromFromBalanceWord σ I = transferFromFromBalanceOf acc.storage I :=
  solcSlotWord_of_get? hacc _

theorem transferFromAllowanceDebitWord_of_get? (hacc : σ.get? I.codeOwner = some acc) :
    transferFromAllowanceDebitWord σ I = transferFromAllowanceDebitOf acc.storage I I := by
  unfold transferFromAllowanceDebitWord transferFromAllowanceDebitOf
  rw [transferFromCurrentAllowanceWord_of_get? hacc]

theorem transferFromAllowanceMap_eq (hacc : σ.get? I.codeOwner = some acc) :
    transferFromAllowanceMap σ I =
      σ.insert I.codeOwner { acc with storage := transferFromAllowanceSlots acc.storage I I } := by
  unfold transferFromAllowanceMap transferFromAllowanceSlots
  rw [transferFromAllowanceDebitWord_of_get? hacc, sstoreAccountMap_of_get? hacc]
  rfl

theorem transferFromFromBalanceWord_allowanceMap (hacc : σ.get? I.codeOwner = some acc) :
    transferFromFromBalanceWord (transferFromAllowanceMap σ I) I =
      transferFromFromBalanceOf (transferFromAllowanceSlots acc.storage I I) I := by
  unfold transferFromFromBalanceWord transferFromFromBalanceOf
  rw [transferFromAllowanceMap_eq hacc, solcSlotWord_insert_storage]

theorem transferFromBalanceDebitWord_allowanceMap (hacc : σ.get? I.codeOwner = some acc) :
    transferFromBalanceDebitWord (transferFromAllowanceMap σ I) I =
      transferFromBalanceDebitOf (transferFromAllowanceSlots acc.storage I I) I := by
  unfold transferFromBalanceDebitWord transferFromBalanceDebitOf
  rw [transferFromFromBalanceWord_allowanceMap hacc]

theorem transferFromAfterBalanceMap_eq (hacc : σ.get? I.codeOwner = some acc) :
    transferFromAfterBalanceMap σ I =
      σ.insert I.codeOwner
        { acc with storage := transferFromAfterBalanceSlots acc.storage I I } := by
  unfold transferFromAfterBalanceMap transferFromAfterBalanceSlots
  rw [transferFromBalanceDebitWord_allowanceMap hacc, transferFromAllowanceMap_eq hacc,
    sstoreAccountMap_insert_storage]

theorem transferFromToBalanceWord_of_get? (hacc : σ.get? I.codeOwner = some acc) :
    transferFromToBalanceWord σ I = transferFromToBalanceOf acc.storage I I := by
  unfold transferFromToBalanceWord transferFromToBalanceOf
  rw [transferFromAfterBalanceMap_eq hacc, solcSlotWord_insert_storage]

theorem transferFromNewToNat_of_get? (hacc : σ.get? I.codeOwner = some acc) :
    transferFromNewToNat σ I = transferFromNewToNatOf acc.storage I I := by
  unfold transferFromNewToNat transferFromNewToNatOf
  rw [transferFromToBalanceWord_of_get? hacc]

theorem transferFromNewToWord_of_get? (hacc : σ.get? I.codeOwner = some acc) :
    transferFromNewToWord σ I = transferFromNewToWordOf acc.storage I I := by
  unfold transferFromNewToWord transferFromNewToWordOf
  rw [transferFromNewToNat_of_get? hacc]

theorem transferFromFinalMap_eq (hacc : σ.get? I.codeOwner = some acc) :
    sstoreAccountMap I.codeOwner (transferFromAfterBalanceMap σ I) (transferFromToSlot I)
        (transferFromNewToWord σ I) =
      σ.insert I.codeOwner { acc with storage := transferFromPostSlots acc.storage I I } := by
  rw [transferFromAfterBalanceMap_eq hacc, transferFromNewToWord_of_get? hacc,
    sstoreAccountMap_insert_storage]
  rfl

end Boundary

theorem erc20TransferFromBodyCore
    {σ σ₀ A I} {g : UInt256}
    (hcode : I.code = vyperERC20Bytecode) (hwv : I.weiValue = ⟨0⟩)
    (hsize : I.calldata.size < UInt256.size)
    (hd : dispatchMsg erc20Contract I.calldata = some transferFromTransition)
    (hsel : ((⟨#[0x23, 0xb8, 0x72, 0xdd]⟩ : ByteArray) == I.calldata.extract 0 4) = true)
    (hreach : ∃ k C, RD vyperERC20Bytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨331⟩
      [transferFromSelectorWord] transferFromDispatchMem (UInt256.ofNat 1) ByteArray.empty
      σ k C)
    (hexists : σ.get? I.codeOwner ≠ none) :
    runtimeRefinementFor vyperERC20Config erc20Contract
      σ σ₀ g A I := by
  obtain ⟨acc, hacc⟩ := Option.ne_none_iff_exists'.1 hexists
  have hex := codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hself := setStorage_initState_self (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc
  have hsz4 := erc20TransferFromSelector_size hsel
  by_cases hsz100 : 100 ≤ I.calldata.size
  · by_cases hcanonFrom : (transferFromFromWord I).toNat < EVM.addressModulus
    · by_cases hcanonTo : (transferFromToWord I).toNat < EVM.addressModulus
      · have hdec := erc20Decode_transferFrom_ok (I := I) hsz100 hcanonFrom hcanonTo
        by_cases hallowance : (transferFromValueWord I).toNat ≤
            (transferFromCurrentAllowanceWord σ I).toNat
        · have hallowanceS : (transferFromValueWord I).toNat ≤
              (transferFromCurrentAllowanceOf acc.storage I I).toNat := by
            rwa [transferFromCurrentAllowanceWord_of_get? hacc] at hallowance
          by_cases hbalance : (transferFromValueWord I).toNat ≤
              (transferFromFromBalanceWord σ I).toNat
          · have hbalanceS : (transferFromValueWord I).toNat ≤
                (transferFromFromBalanceOf acc.storage I).toNat := by
              rwa [transferFromFromBalanceWord_of_get? hacc] at hbalance
            by_cases hperm : I.perm = true
            swap
            · -- static mode: both sides halt at the allowance debit
              have hpf : I.perm = false := by simpa using hperm
              have hbody := erc20TransferFromBodyStatic hex acc.storage I
                (by simp only [initState]; exact hwv) hallowanceS hbalanceS
                (by simp only [initState]; exact hpf)
              rw [hself] at hbody
              exact (erc20X_transferFromStatic (g := Sat256.ofUInt256 g)
                  hwv hpf hsz100 hsize hcanonFrom hcanonTo hallowance hbalance hreach)
                |>.reEquivStaticHalt hcode hd hdec hbody
            have hpermS : (initState σ σ₀ (Sat256.ofUInt256 g) A I).executionEnv.perm = true := by
              simpa [initState] using hperm
            by_cases hbalanceDebit : (transferFromValueWord I).toNat ≤
              (transferFromFromBalanceWord (transferFromAllowanceMap σ I) I).toNat
            · have hbalanceDebitS : (transferFromValueWord I).toNat ≤
                  (transferFromFromBalanceOf (transferFromAllowanceSlots acc.storage I I) I).toNat := by
                rwa [transferFromFromBalanceWord_allowanceMap hacc] at hbalanceDebit
              by_cases hfit : transferFromNewToNat σ I < UInt256.size
              · have hfitS : transferFromNewToNatOf acc.storage I I < UInt256.size := by
                  rwa [transferFromNewToNat_of_get? hacc] at hfit
                have hbody := erc20TransferFromBodyReturns hex acc.storage I
                  (by simp only [initState]; exact hwv)
                  hallowanceS hbalanceS hbalanceDebitS hfitS hpermS
                rw [hself] at hbody
                exact (erc20X_transferFromRuntimeEntry (g := Sat256.ofUInt256 g)
                    hwv hperm hsz100 hsize hcanonFrom hcanonTo
                    hallowance hbalance hbalanceDebit hfit hreach)
                  |>.reEquivExecutionGen hcode hd hdec hbody
                    (by
                      change sstoreAccountMap I.codeOwner (transferFromAfterBalanceMap σ I)
                        (transferFromToSlot I) (transferFromNewToWord σ I) = _
                      rw [transferFromFinalMap_eq hacc, setStorage_initState_accountMap hacc]
                      rfl)
                    (returnEquiv_of_encode Reasoning.Theory.boolTrueReturnEncoding)
              · have hover : UInt256.size ≤ transferFromNewToNat σ I := by
                  omega
                have hoverS : UInt256.size ≤ transferFromNewToNatOf acc.storage I I := by
                  rwa [transferFromNewToNat_of_get? hacc] at hover
                have hbody := erc20TransferFromBodyReverts_overflow hex acc.storage I
                  (by simp only [initState]; exact hwv)
                  hallowanceS hbalanceS hbalanceDebitS hoverS hpermS
                rw [hself] at hbody
                exact (erc20TransferFromX_overflow (g := Sat256.ofUInt256 g)
                    hwv hperm hsz100 hsize hcanonFrom hcanonTo
                    hallowance hbalance hbalanceDebit hover hreach)
                  |>.reEquivExecutionRevert hcode hd hdec hbody
            · have hltDebit :
                  (transferFromFromBalanceWord (transferFromAllowanceMap σ I) I).toNat <
                    (transferFromValueWord I).toNat := by
                omega
              have hltDebitS :
                  (transferFromFromBalanceOf (transferFromAllowanceSlots acc.storage I I) I).toNat <
                    (transferFromValueWord I).toNat := by
                rwa [transferFromFromBalanceWord_allowanceMap hacc] at hltDebit
              have hbody := erc20TransferFromBodyReverts_balanceDebit hex acc.storage I
                (by simp only [initState]; exact hwv) hallowanceS hbalanceS hltDebitS hpermS
              rw [hself] at hbody
              exact (erc20TransferFromX_balanceDebitUnderflowFromEntry (g := Sat256.ofUInt256 g)
                  hwv hperm hsz100 hsize hcanonFrom hcanonTo
                  hallowance hbalance hltDebit hreach)
                |>.reEquivExecutionRevert hcode hd hdec hbody
          · have hlt : (transferFromFromBalanceWord σ I).toNat <
                (transferFromValueWord I).toNat := by
              omega
            have hltS : (transferFromFromBalanceOf acc.storage I).toNat <
                (transferFromValueWord I).toNat := by
              rwa [transferFromFromBalanceWord_of_get? hacc] at hlt
            have hbody := erc20TransferFromBodyReverts_balance hex acc.storage I
              (by simp only [initState]; exact hwv) hallowanceS hltS
            rw [hself] at hbody
            exact (erc20TransferFromX_insufficientBalanceFromEntry (g := Sat256.ofUInt256 g)
                hwv hsz100 hsize hcanonFrom hcanonTo hallowance hlt hreach)
              |>.reEquivExecutionRevert hcode hd hdec hbody
        · have hlt :
              (transferFromCurrentAllowanceWord σ I).toNat <
                (transferFromValueWord I).toNat := by
            omega
          have hltS : (transferFromCurrentAllowanceOf acc.storage I I).toNat <
              (transferFromValueWord I).toNat := by
            rwa [transferFromCurrentAllowanceWord_of_get? hacc] at hlt
          have hbody := erc20TransferFromBodyReverts_allowance hex acc.storage I
            (by simp only [initState]; exact hwv) hltS
          rw [hself] at hbody
          exact (erc20TransferFromX_insufficientAllowanceFromEntry (g := Sat256.ofUInt256 g)
              hwv hsz100 hsize hcanonFrom hcanonTo hlt hreach)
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
