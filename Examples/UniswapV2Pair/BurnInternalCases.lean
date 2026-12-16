import Examples.UniswapV2Pair.ZeroSlotMemory
import Examples.UniswapV2Pair.BurnInternalRuntime
import Examples.UniswapV2Pair.BurnInternalReverts

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
namespace UniswapV2Pair


abbrev burnRuntimeBalanceMap (σ : AccountMap) (I : ExecutionEnv)
    (holder value : UInt256) : AccountMap :=
  sstoreAccountMap I.codeOwner σ (mapSlot (UInt256.land holder solcAddrMask) ⟨1⟩)
    (UInt256.sub (uniswapCodeOwnerStorageWord I σ
      (mapSlot (UInt256.land holder solcAddrMask) ⟨1⟩)) value)

abbrev burnRuntimePostMap (σ : AccountMap) (I : ExecutionEnv)
    (holder value : UInt256) : AccountMap :=
  sstoreAccountMap I.codeOwner (burnRuntimeBalanceMap σ I holder value) ⟨0⟩
    (UInt256.sub (uniswapCodeOwnerStorageWord I (burnRuntimeBalanceMap σ I holder value)
      ⟨0⟩) value)

theorem burnFunctionFromSlot_eq_runtime (holder : AccountAddress) (holderWord : UInt256)
    (hholder : holder = AccountAddress.ofNat holderWord.toNat) :
    burnFunctionFromSlot holder = mapSlot (UInt256.land holderWord solcAddrMask) ⟨1⟩ := by
  subst holder
  unfold burnFunctionFromSlot balanceOfSlot burnFunctionFromKey
  rw [keyValueToWord_address_ofNat_mask, u256_land_comm solcAddrMask holderWord]

theorem burnFunctionFromBalanceWord_eq_runtime
    {σ : AccountMap} {I : ExecutionEnv} {evm : EVM.State}
    {holder : AccountAddress} {holderWord : UInt256}
    (hAccounts : σ = evm.accountMap) (henv : evm.executionEnv = I)
    (hholder : holder = AccountAddress.ofNat holderWord.toNat) :
    burnFunctionFromBalanceWord evm holder = uniswapCodeOwnerStorageWord I σ
      (mapSlot (UInt256.land holderWord solcAddrMask) ⟨1⟩) := by
  have hword := congrArg (fun accounts => uniswapCodeOwnerStorageWord I accounts
    (mapSlot (UInt256.land holderWord solcAddrMask) ⟨1⟩)) hAccounts
  simpa [burnFunctionFromBalanceWord, uniswapCodeOwnerStorageWord, Stele.EVM.storageLoad,
    State.lookupAccount, Account.lookupStorage, henv,
    burnFunctionFromSlot_eq_runtime holder holderWord hholder] using hword.symm

theorem burnRuntimeBalanceMap_eq_afterBalanceState
    {σ : AccountMap} {I : ExecutionEnv} {evm : EVM.State}
    {holder : AccountAddress} {holderWord value : UInt256}
    (hAccounts : σ = evm.accountMap) (henv : evm.executionEnv = I)
    (hholder : holder = AccountAddress.ofNat holderWord.toNat)
    (hbalance : value.toNat ≤ (burnFunctionFromBalanceWord evm holder).toNat) :
    (burnRuntimeBalanceMap σ I holderWord value) =
      (burnFunctionAfterBalanceState evm holder value).accountMap := by
  have hword := burnFunctionFromBalanceWord_eq_runtime hAccounts henv hholder
  have hdebit : burnFunctionBalanceDebitWord evm holder value =
      UInt256.sub (burnFunctionFromBalanceWord evm holder) value := by
    unfold burnFunctionBalanceDebitWord
    rw [← usub_toNat hbalance, u256_ofNat_toNat]
  have hstore := congrArg (fun accounts => sstoreAccountMap I.codeOwner accounts
    (mapSlot (UInt256.land holderWord solcAddrMask) ⟨1⟩)
    (UInt256.sub (uniswapCodeOwnerStorageWord I σ
      (mapSlot (UInt256.land holderWord solcAddrMask) ⟨1⟩)) value)) hAccounts
  simpa [burnRuntimeBalanceMap, burnFunctionAfterBalanceState, storageStore_accountMap,
    henv, burnFunctionFromSlot_eq_runtime holder holderWord hholder, hdebit, hword] using hstore

theorem burnFunctionTotalSupplyWord_eq_runtime
    {σ : AccountMap} {I : ExecutionEnv} {evm : EVM.State}
    {holder : AccountAddress} {holderWord value : UInt256}
    (hAccounts : σ = evm.accountMap) (henv : evm.executionEnv = I)
    (hholder : holder = AccountAddress.ofNat holderWord.toNat)
    (hbalance : value.toNat ≤ (burnFunctionFromBalanceWord evm holder).toNat) :
    burnFunctionTotalSupplyWord evm holder value =
      uniswapCodeOwnerStorageWord I (burnRuntimeBalanceMap σ I holderWord value) ⟨0⟩ := by
  have hpost := burnRuntimeBalanceMap_eq_afterBalanceState hAccounts henv hholder hbalance
  have hword := congrArg (fun accounts => uniswapCodeOwnerStorageWord I accounts ⟨0⟩) hpost
  simpa [burnFunctionTotalSupplyWord, uniswapCodeOwnerStorageWord, Stele.EVM.storageLoad,
    State.lookupAccount, Account.lookupStorage, henv] using hword.symm

theorem burnRuntimePostMap_eq_postState
    {σ : AccountMap} {I : ExecutionEnv} {evm : EVM.State}
    {holder : AccountAddress} {holderWord value : UInt256}
    (hAccounts : σ = evm.accountMap) (henv : evm.executionEnv = I)
    (hholder : holder = AccountAddress.ofNat holderWord.toNat)
    (hbalance : value.toNat ≤ (burnFunctionFromBalanceWord evm holder).toNat)
    (hsupply : value.toNat ≤ (burnFunctionTotalSupplyWord evm holder value).toNat) :
    (burnRuntimePostMap σ I holderWord value) =
      (burnFunctionPostState evm holder value).accountMap := by
  have hpost := burnRuntimeBalanceMap_eq_afterBalanceState hAccounts henv hholder hbalance
  have hword := burnFunctionTotalSupplyWord_eq_runtime hAccounts henv hholder hbalance
  have hdebit : burnFunctionTotalSupplyDebitWord evm holder value =
      UInt256.sub (burnFunctionTotalSupplyWord evm holder value) value := by
    unfold burnFunctionTotalSupplyDebitWord
    rw [← usub_toNat hsupply, u256_ofNat_toNat]
  have hstore := congrArg (fun accounts => sstoreAccountMap I.codeOwner accounts ⟨0⟩
    (UInt256.sub (uniswapCodeOwnerStorageWord I (burnRuntimeBalanceMap σ I holderWord value)
      ⟨0⟩) value)) hpost
  simpa [burnRuntimePostMap, burnFunctionPostState, burnFunctionAfterTotalSupplyState,
    storageStore_accountMap, henv, hdebit, hword] using hstore


set_option maxRecDepth 2000000 in
theorem uniswapInternalBurnCallRuntimeCasesWithMemory
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ : AccountMap}
    {mem rdata : ByteArray} {k C : ℕ} {value holderWord ret : UInt256}
    {R : List UInt256} {caller : Frame} {args : List Expr} {retVar : Ident}
    (evm : EVM.State) (holder : AccountAddress)
    (rd8302 : RD fork uniswapV2PairBytecode I g s0 ⟨8302⟩
      (value :: holderWord :: ret :: R) mem feeToStaticcallActiveWords rdata σ k C
        evm.substate.logSeries)
    (hAccounts : σ = evm.accountMap) (henv : evm.executionEnv = I)
    (hholder : holder = AccountAddress.ofNat holderWord.toNat)
    (hcontract : caller.contract = contract)
    (hargs : evalExprs? config caller evm args =
      .ok [burnFunctionFromValue holder, burnFunctionValueValue value])
    (hperm : I.perm = true) (hmem : mem.size = 164)
    (hread64 : mem.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩)
    (hret : (D_J uniswapV2PairBytecode 0).contains ret = true)
    (hov : R.length + 16 ≤ 1024)
    (himm : caller.immutables = ∅ := by first | rfl | assumption) :
    (ExecStmt fork config caller evm (.internalCall "_burn" args retVar) .reverted ∧
      RDrev fork uniswapV2PairBytecode g s0) ∨
    (∃ mem' k' C',
      ExecStmt fork config caller evm (.internalCall "_burn" args retVar)
        (.ok (resumeAfterInternalCall caller retVar none) (burnFunctionPostState evm holder value)) ∧
      (burnRuntimePostMap σ I holderWord value) =
        (burnFunctionPostState evm holder value).accountMap ∧
      RD fork uniswapV2PairBytecode I g s0 ret R mem' feeToStaticcallActiveWords rdata
        (burnRuntimePostMap σ I holderWord value) k' C'
        (burnFunctionPostState evm holder value).substate.logSeries ∧
      mem'.size = 164 ∧ mem'.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩ ∧
      mem'.readWithPadding 96 32 = mem.readWithPadding 96 32) := by
  have hhashSize := uniswapInternalMintBalanceHashMem_size_of_ge64 holderWord
    (mem := mem) (by omega)
  have hhashRead := uniswapInternalMintBalanceHashMem_read64_of_ge96 holderWord
    (by omega) hread64
  have hslot0 := uniswapInternalMintBalanceHashSlot_eq_mapSlot holderWord
    (mem := mem) (by omega)
  have hslot1 := uniswapInternalMintBalanceHashSlot_eq_mapSlot holderWord
    (mem := uniswapInternalMintBalanceHashMem holderWord mem) (by rw [hhashSize]; omega)
  have hbalanceEq := burnFunctionFromBalanceWord_eq_runtime hAccounts henv hholder
  obtain ⟨_, _, rdSub0⟩ := uniswapInternalBurnRuntimeBalanceSubEntry rd8302 hov
  rw [hslot0, ← hbalanceEq] at rdSub0
  by_cases hbalance : value.toNat ≤ (burnFunctionFromBalanceWord evm holder).toNat
  · obtain ⟨_, _, rd8343⟩ := RD.uniswapSafeMathSubSuccess rdSub0 hbalance (by jump_dest)
      (by simp only [List.length_cons]; omega)
    obtain ⟨kSub1, CSub1, rdSub1'⟩ :=
      uniswapInternalBurnRuntimeStoreBalanceSupplySubEntry rd8343 hperm hov
    have hsupplyEq := burnFunctionTotalSupplyWord_eq_runtime hAccounts henv hholder hbalance
    have rdSub1 : RD fork uniswapV2PairBytecode I g s0 ⟨6879⟩
        (value :: burnFunctionTotalSupplyWord evm holder value ::
          ⟨8388⟩ :: value :: holderWord :: ret :: R)
        (uniswapInternalMintBalanceHashMem holderWord
          (uniswapInternalMintBalanceHashMem holderWord mem))
        feeToStaticcallActiveWords rdata (burnRuntimeBalanceMap σ I holderWord value)
        kSub1 CSub1 evm.substate.logSeries := by
      simpa only [hslot1, hbalanceEq, hsupplyEq, burnRuntimeBalanceMap] using rdSub1'
    have hhash2Size := uniswapInternalMintDoubleBalanceHashMem_size_of_ge64 holderWord
      (mem := mem) (by omega)
    have hhash2Read := uniswapInternalMintDoubleBalanceHashMem_read64_of_ge96 holderWord
      (by omega) hread64
    by_cases hsupply : value.toNat ≤ (burnFunctionTotalSupplyWord evm holder value).toNat
    · obtain ⟨_, _, rd8388⟩ := RD.uniswapSafeMathSubSuccess rdSub1 hsupply (by jump_dest)
        (by simp only [List.length_cons]; omega)
      obtain ⟨kRet, CRet, rdRet⟩ := uniswapInternalBurnRuntimeStoreSupplyEmitAndJump rd8388
        hperm (by rw [hhash2Size]; omega) hhash2Read hret hov
      refine Or.inr ⟨uniswapInternalMintLogMem value
          (uniswapInternalMintBalanceHashMem holderWord
            (uniswapInternalMintBalanceHashMem holderWord mem)), kRet, CRet,
        uniswapBurnFunctionCallSuccess (hperm := by simpa only [henv] using hperm) hcontract hargs hbalance hsupply,
        burnRuntimePostMap_eq_postState hAccounts henv hholder hbalance hsupply,
        ?_, ?_, ?_, ?_⟩
      · rw [burnFunctionPostState_logSeries_of_word henv hholder]
        simpa only [burnRuntimePostMap, hsupplyEq] using rdRet
      · exact (uniswapInternalMintSuccessMem_size_of_ge160 holderWord value
          (by omega)).trans hmem
      · exact uniswapInternalMintSuccessMem_read64_of_ge160 holderWord value (by omega) hread64
      · exact uniswapInternalMintSuccessMem_read96 holderWord value (by omega)
    · exact Or.inl ⟨uniswapBurnFunctionCallRevert_totalSupplyUnderflow (hperm := by simpa only [henv] using hperm) hcontract hargs
        hbalance (by omega),
        RD.uniswapSafeMathSubUnderflow_aw6_size164_shared rdSub1 (by omega)
          (hhash2Size.trans hmem) hhash2Read (by simp only [List.length_cons]; omega)⟩
  · exact Or.inl ⟨uniswapBurnFunctionCallRevert_balanceUnderflow hcontract hargs (by omega),
      RD.uniswapSafeMathSubUnderflow_aw6_size164_shared rdSub0 (by omega)
        (hhashSize.trans hmem) hhashRead (by simp only [List.length_cons]; omega)⟩


set_option maxRecDepth 2000000 in
theorem uniswapInternalBurnCallRuntimeCases
    {g : Sat256} {s0 : State} {I : ExecutionEnv}
    {σ : AccountMap}
    {mem rdata : ByteArray} {k C : ℕ} {value holderWord ret : UInt256}
    {R : List UInt256} {caller : Frame} {args : List Expr} {retVar : Ident}
    (evm : EVM.State) (holder : AccountAddress)
    (rd8302 : RD fork uniswapV2PairBytecode I g s0 ⟨8302⟩
      (value :: holderWord :: ret :: R) mem feeToStaticcallActiveWords rdata σ k C
        evm.substate.logSeries)
    (hAccounts : σ = evm.accountMap) (henv : evm.executionEnv = I)
    (hholder : holder = AccountAddress.ofNat holderWord.toNat)
    (hcontract : caller.contract = contract)
    (hargs : evalExprs? config caller evm args =
      .ok [burnFunctionFromValue holder, burnFunctionValueValue value])
    (hperm : I.perm = true) (hmem : mem.size = 164)
    (hread64 : mem.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩)
    (hret : (D_J uniswapV2PairBytecode 0).contains ret = true)
    (hov : R.length + 16 ≤ 1024)
    (himm : caller.immutables = ∅ := by first | rfl | assumption) :
    (ExecStmt fork config caller evm (.internalCall "_burn" args retVar) .reverted ∧
      RDrev fork uniswapV2PairBytecode g s0) ∨
    (∃ mem' k' C',
      ExecStmt fork config caller evm (.internalCall "_burn" args retVar)
        (.ok (resumeAfterInternalCall caller retVar none) (burnFunctionPostState evm holder value)) ∧
      (burnRuntimePostMap σ I holderWord value) =
        (burnFunctionPostState evm holder value).accountMap ∧
      RD fork uniswapV2PairBytecode I g s0 ret R mem' feeToStaticcallActiveWords rdata
        (burnRuntimePostMap σ I holderWord value) k' C'
        (burnFunctionPostState evm holder value).substate.logSeries ∧
      mem'.size = 164 ∧ mem'.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩) := by
  rcases uniswapInternalBurnCallRuntimeCasesWithMemory evm holder rd8302 hAccounts henv hholder
      hcontract hargs hperm hmem hread64 hret hov with
    hrev | ⟨m, k', C', hb, ha, rd, hm, h64, _⟩
  · exact Or.inl hrev
  · exact Or.inr ⟨m, k', C', hb, ha, rd, hm, h64⟩

end UniswapV2Pair
