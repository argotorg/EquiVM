import Examples.UniswapV2Pair.ExternalWrappers
import Examples.UniswapV2Pair.BurnRoutines
import Examples.UniswapV2Pair.MutatorDispatch

variable {fork : Ethereum.Fork} {logs : Ethereum.LogSeries}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace UniswapV2Pair

/-! ## `burn(address)` source slice and wrapper decode -/

/-- The raw ABI word for `burn`'s `to` argument. -/
abbrev burnToWord (I : ExecutionEnv) : UInt256 :=
  calldataWord I.calldata 4

abbrev burnToMaskedWord (I : ExecutionEnv) : UInt256 :=
  UInt256.land solcAddrMask (burnToWord I)

abbrev burnToValue (I : ExecutionEnv) : Value :=
  .address (AccountAddress.ofNat (burnToWord I).toNat)

abbrev burnToKey (I : ExecutionEnv) : KeyValue :=
  .address (AccountAddress.ofNat (burnToWord I).toNat)

abbrev burnStore (I : ExecutionEnv) : Store :=
  (∅ : Store).insert "to" (burnToValue I)

theorem burnToKey_word_masked (I : ExecutionEnv) :
    keyValueToWord (burnToKey I) = burnToMaskedWord I := by
  unfold burnToKey burnToMaskedWord
  rw [keyValueToWord_address_ofNat_mask]

theorem uniswapDecode_burn_ok {I : ExecutionEnv} (hsz36 : 36 ≤ I.calldata.size) :
    config.externalABI.decodeCalldata? (burnTransition.params.map Param.name)
      (transitionSignature burnTransition).paramTypes I.calldata = some (burnStore I) := by
  show config.externalABI.decodeCalldata? ["to"] [legacyAddr] I.calldata = _
  simpa [burnStore, burnToValue, burnToWord, calldataWord]
    using decodeCalldata_legacyAddress_ok (cd := I.calldata) (x := "to") hsz36

theorem uniswapDecode_burn_none_short {I : ExecutionEnv}
    (hsz4 : 4 ≤ I.calldata.size) (hshort : I.calldata.size < 36) :
    config.externalABI.decodeCalldata? (burnTransition.params.map Param.name)
      (transitionSignature burnTransition).paramTypes I.calldata = none := by
  show config.externalABI.decodeCalldata? ["to"] [legacyAddr] I.calldata = none
  simpa using decodeCalldata_legacyAddress_none_short (cd := I.calldata) (x := "to")
    hsz4 hshort

theorem burnStore_to (I : ExecutionEnv) :
    (burnStore I).get? "to" = some (burnToValue I) := by
  rw [burnStore, store_get_self]

theorem burnStore_balanceOf (I : ExecutionEnv) :
    (burnStore I).get? "balanceOf" = none := by
  rw [burnStore, store_get_ne _ _ (by decide)]
  simp

/-! ## EVM wrapper prefix -/

/-- The optimized external wrapper for `burn(address)` masks legacy-address calldata and jumps to
    the external burn routine at pc 4093. -/
theorem uniswapBurnX_decoded_masked {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hsz36 : 36 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hreach : ∃ k C, RD fork uniswapV2PairBytecode I g
      (initState σ σ₀ g A I) ⟨1163⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C logs) :
    ∃ k C, RD fork uniswapV2PairBytecode I g (initState σ σ₀ g A I) ⟨4093⟩
      [burnToMaskedWord I, ⟨1201⟩, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C logs := by
  obtain ⟨_, _, rd1185⟩ := RD.uniswapOneAddressExternalLenOk
    (entry := ⟨1163⟩) (ret := ⟨1201⟩) (routine := ⟨4093⟩) hreach
    uniswap_one_address_external_entry_wf (by jump_dest) hsz36 hsize
  obtain ⟨_, _, rd4093⟩ := RD.uniswapOneAddressExternalMaskAndJumpMasked
    (entry := ⟨1163⟩) (ret := ⟨1201⟩) (routine := ⟨4093⟩) (R := [sel])
    rd1185 uniswap_one_address_external_entry_wf (by jump_dest)
    (by simp only [List.length_singleton]; omega)
  exact ⟨_, _, by simpa [burnToWord, burnToMaskedWord] using rd4093⟩

/-- Short-calldata path for `burn(address)` from the dispatcher body entry. -/
theorem uniswapBurnX_shortarg {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hshort : I.calldata.size < 36)
    (hreach : ∃ k C, RD fork uniswapV2PairBytecode I g
      (initState σ σ₀ g A I) ⟨1163⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C logs) :
    RDrev fork uniswapV2PairBytecode g (initState σ σ₀ g A I) := by
  exact RD.uniswapOneAddressExternalShort
    (entry := ⟨1163⟩) (ret := ⟨1201⟩) (routine := ⟨4093⟩)
    hreach uniswap_one_address_external_entry_wf hsz4 hsize hshort

/-- After the external wrapper has decoded `to`, `burn(address)` reverts when the Uniswap lock is
already held. -/
theorem uniswapBurnX_locked {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hlocked :
      (σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨12⟩ ⟨0⟩)) ≠
        ⟨1⟩)
    (hdecoded : ∃ k C, RD fork uniswapV2PairBytecode I g
      (initState σ σ₀ g A I) ⟨4093⟩
      [burnToMaskedWord I, ⟨1201⟩, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C logs) :
    RDrev fork uniswapV2PairBytecode g (initState σ σ₀ g A I) := by
  obtain ⟨_, _, rd4093⟩ := hdecoded
  have rd4097 := evm_run rd4093 with [jumpdest, push1 ⟨0⟩, dup1]
  exact RD.uniswapLockEnterBodyLocked
    (okPc := ⟨4171⟩)
    (R := [⟨0⟩, ⟨0⟩, burnToMaskedWord I, ⟨1201⟩, sel])
    rd4097 uniswap_lock_enter_body_guard_wf uniswap_lock_body_revert_tail_wf hlocked
    (by simp only [List.length_cons, List.length_nil]; omega)

/-- After the external wrapper has decoded `to`, `burn(address)` successfully enters the
Uniswap lock when it is not already held. -/
theorem uniswapBurnX_lockEntered {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hperm : I.perm = true)
    (hunlocked :
      (σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨12⟩ ⟨0⟩)) =
        ⟨1⟩)
    (hdecoded : ∃ k C, RD fork uniswapV2PairBytecode I g
      (initState σ σ₀ g A I) ⟨4093⟩
      [burnToMaskedWord I, ⟨1201⟩, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C logs) :
    ∃ k C, RD fork uniswapV2PairBytecode I g (initState σ σ₀ g A I) ⟨4179⟩
      [⟨0⟩, ⟨0⟩, ⟨0⟩, burnToMaskedWord I, ⟨1201⟩, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty
      (sstoreAccountMap I.codeOwner σ ⟨12⟩ ⟨0⟩) k C logs := by
  obtain ⟨_, _, rd4093⟩ := hdecoded
  have rd4097 := evm_run rd4093 with [jumpdest, push1 ⟨0⟩, dup1]
  obtain ⟨_, _, rd4179⟩ := RD.uniswapLockEnterBodyOk
    (pc := ⟨4097⟩) (okPc := ⟨4171⟩)
    (R := [⟨0⟩, ⟨0⟩, burnToMaskedWord I, ⟨1201⟩, sel])
    rd4097 uniswap_lock_enter_body_ok_wf hperm hunlocked (by jump_dest)
      (by simp only [List.length_cons, List.length_nil]; omega)
  exact ⟨_, _, by simpa using rd4179⟩

/-- In a static call, `burn(address)` halts at the lock-entry `SSTORE`. -/
theorem uniswapBurnX_lockEnteredStatic {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hperm : I.perm = false)
    (hunlocked :
      (σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨12⟩ ⟨0⟩)) =
        ⟨1⟩)
    (hdecoded : ∃ k C, RD fork uniswapV2PairBytecode I g
      (initState σ σ₀ g A I) ⟨4093⟩
      [burnToMaskedWord I, ⟨1201⟩, sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C logs) :
    RDstatic fork uniswapV2PairBytecode g (initState σ σ₀ g A I) := by
  obtain ⟨_, _, rd4093⟩ := hdecoded
  have rd4097 := evm_run rd4093 with [jumpdest, push1 ⟨0⟩, dup1]
  exact RD.uniswapLockEnterBodyOkStatic
    (pc := ⟨4097⟩) (okPc := ⟨4171⟩)
    (R := [⟨0⟩, ⟨0⟩, burnToMaskedWord I, ⟨1201⟩, sel])
    rd4097 uniswap_lock_enter_body_ok_wf hperm hunlocked (by jump_dest)
      (by simp only [List.length_cons, List.length_nil]; omega)

theorem uniswapBurnBodyReverts_locked (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hlocked : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨12⟩ ≠ ⟨1⟩) :
    ExecTransitionBody fork config contract evm (burnStore I) burnTransition.body .reverted := by
  have hlock :=
    uniswapLockEnterLockedRevert (fork := fork) evm (burnStore I) hwv (by simp [burnStore]) hlocked
  exact ExecFuncBody.execBlockRevert (by
    simpa [burnTransition, List.append_assoc] using
      (execBlock_append_term hlock (by intro f e h; cases h)))

theorem uniswapBurnBodyStatic (evm : EVM.State) (I : ExecutionEnv)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hunlocked : Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨12⟩ = ⟨1⟩)
    (hperm : evm.executionEnv.perm = false) :
    ExecTransitionBody fork config contract evm (burnStore I) burnTransition.body
      .staticViolation := by
  have hlock := uniswapLockEnterStatic (fork := fork) evm (burnStore I) hwv (by simp [burnStore]) hunlocked hperm
  exact ExecFuncBody.execBlockStatic (by
    simpa [burnTransition, List.append_assoc] using
      (execBlock_append_term hlock (by intro f e h; cases h)))

theorem uniswapBurnBodyCoreDecodeFailed_short
    {σ σ₀ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = uniswapV2PairBytecode) (hsize : I.calldata.size < UInt256.size)
    (hsz4 : 4 ≤ I.calldata.size) (hshort : I.calldata.size < 36)
    (hdispatch : dispatchMsg contract I.calldata = some burnTransition)
    (hreach : ∃ k C, RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨1163⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C logs) :
    runtimeRefinementFor fork config contract σ σ₀ g A I := by
  have hdec := uniswapDecode_burn_none_short (I := I) hsz4 hshort
  exact (uniswapBurnX_shortarg (g := Sat256.ofUInt256 g) hsz4 hsize hshort hreach)
    |>.reEquivDecodingFailed hcode hdispatch hdec

theorem uniswapBurnBodyCoreRevert_locked
    {σ σ₀ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = uniswapV2PairBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩) (hsz36 : 36 ≤ I.calldata.size)
    (hlocked :
      (σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨12⟩ ⟨0⟩)) ≠
        ⟨1⟩)
    (hdispatch : dispatchMsg contract I.calldata = some burnTransition)
    (hreach : ∃ k C, RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨1163⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C logs)
     :
    runtimeRefinementFor fork config contract σ σ₀ g A I := by
  let evmS := initState σ σ₀ (Sat256.ofUInt256 g) A I
  have hlockedStele :
      Stele.EVM.storageLoad evmS evmS.executionEnv.codeOwner ⟨12⟩ ≠ ⟨1⟩ := by
    simpa [evmS, initState, Stele.EVM.storageLoad, State.lookupAccount,
      Account.lookupStorage] using hlocked
  have hbody :
      ExecTransitionBody fork config contract evmS (burnStore I) burnTransition.body .reverted := by
    exact uniswapBurnBodyReverts_locked evmS I
      (by simp only [evmS, initState]; exact hwv)
      hlockedStele
  exact (uniswapBurnX_locked (g := Sat256.ofUInt256 g) hlocked
      (uniswapBurnX_decoded_masked (g := Sat256.ofUInt256 g) hsz36 hsize hreach))
    |>.reEquivExecutionRevert hcode hdispatch (uniswapDecode_burn_ok hsz36) hbody

theorem uniswapBurnBodyDecodeFailed_short
    {σ σ₀ A I} {g : UInt256}
    (hcode : I.code = uniswapV2PairBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩) (hsel : selIs I ⟨#[0x89, 0xaf, 0xcb, 0x44]⟩)
    (hshort : I.calldata.size < 36)
    (hdispatch : dispatchMsg contract I.calldata = some burnTransition) :
    runtimeRefinementFor fork config contract σ σ₀ g A I := by
  have hsz4 : 4 ≤ I.calldata.size :=
    calldata_size_ge_of_selIs I ⟨#[0x89, 0xaf, 0xcb, 0x44]⟩ rfl hsel
  exact uniswapBurnBodyCoreDecodeFailed_short hcode hsize hsz4 hshort hdispatch
    (uniswapReachBurnBody (g := Sat256.ofUInt256 g) hcode hwv hsz4 hsize hsel)

theorem uniswapBurnBodyRevert_locked
    {σ σ₀ A I} {g : UInt256}
    (hcode : I.code = uniswapV2PairBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩) (hsel : selIs I ⟨#[0x89, 0xaf, 0xcb, 0x44]⟩)
    (hsz36 : 36 ≤ I.calldata.size)
    (hlocked :
      (σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD ⟨12⟩ ⟨0⟩)) ≠
        ⟨1⟩)
    (hdispatch : dispatchMsg contract I.calldata = some burnTransition) :
    runtimeRefinementFor fork config contract σ σ₀ g A I := by
  have hsz4 : 4 ≤ I.calldata.size :=
    calldata_size_ge_of_selIs I ⟨#[0x89, 0xaf, 0xcb, 0x44]⟩ rfl hsel
  exact uniswapBurnBodyCoreRevert_locked hcode hsize hwv hsz36 hlocked hdispatch
    (uniswapReachBurnBody (g := Sat256.ofUInt256 g) hcode hwv hsz4 hsize hsel)

end UniswapV2Pair
