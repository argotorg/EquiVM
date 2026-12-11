import Examples.UniswapV2Pair.ExternalWrappers
import Examples.UniswapV2Pair.Dispatch
import Reasoning.SteleBody

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace UniswapV2Pair

/-! ## `allowance(address,address)` canonical-success slice -/

/-- The raw ABI word for `allowance`'s `owner` argument. -/
abbrev allowanceOwnerWord (I : ExecutionEnv) : UInt256 :=
  calldataWord I.calldata 4

/-- The raw ABI word for `allowance`'s `spender` argument. -/
abbrev allowanceSpenderWord (I : ExecutionEnv) : UInt256 :=
  calldataWord I.calldata 36

abbrev allowanceOwnerMaskedWord (I : ExecutionEnv) : UInt256 :=
  UInt256.land solcAddrMask (allowanceOwnerWord I)

abbrev allowanceSpenderMaskedWord (I : ExecutionEnv) : UInt256 :=
  UInt256.land solcAddrMask (allowanceSpenderWord I)

abbrev allowanceOwnerValue (I : ExecutionEnv) : Value :=
  .address (AccountAddress.ofNat (allowanceOwnerWord I).toNat)

abbrev allowanceSpenderValue (I : ExecutionEnv) : Value :=
  .address (AccountAddress.ofNat (allowanceSpenderWord I).toNat)

abbrev allowanceOwnerKey (I : ExecutionEnv) : KeyValue :=
  .address (AccountAddress.ofNat (allowanceOwnerWord I).toNat)

abbrev allowanceSpenderKey (I : ExecutionEnv) : KeyValue :=
  .address (AccountAddress.ofNat (allowanceSpenderWord I).toNat)

abbrev allowanceStore (I : ExecutionEnv) : Store :=
  ((∅ : Store).insert "owner" (allowanceOwnerValue I)).insert "spender"
    (allowanceSpenderValue I)

theorem allowanceStore_owner (I : ExecutionEnv) :
    (allowanceStore I).get? "owner" = some (allowanceOwnerValue I) := by
  rw [allowanceStore, store_get_ne _ _ (by decide), store_get_self]

theorem allowanceStore_spender (I : ExecutionEnv) :
    (allowanceStore I).get? "spender" = some (allowanceSpenderValue I) := by
  rw [allowanceStore, store_get_self]

theorem allowanceStore_owner_getElem? (I : ExecutionEnv) :
    (allowanceStore I)["owner"]? = some (allowanceOwnerValue I) := by
  rw [← Std.HashMap.get?_eq_getElem?, allowanceStore_owner]

theorem allowanceStore_spender_getElem? (I : ExecutionEnv) :
    (allowanceStore I)["spender"]? = some (allowanceSpenderValue I) := by
  rw [← Std.HashMap.get?_eq_getElem?, allowanceStore_spender]

def allowanceStorageSlot (I : ExecutionEnv) : UInt256 :=
  allowanceSlot (allowanceOwnerKey I) (allowanceSpenderKey I)

abbrev allowanceEvaledRef (I : ExecutionEnv) : EvaledStorageRef :=
  { base := "allowance",
    steps := [.mindex (allowanceOwnerKey I), .mindex (allowanceSpenderKey I)] }

def allowanceWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩
    (fun acc => acc.storage.getD (allowanceStorageSlot I) ⟨0⟩)

theorem allowanceStorageSlot_eq_mapSlot (I : ExecutionEnv)
    (hcanonOwner : (allowanceOwnerWord I).toNat < EVM.addressModulus)
    (hcanonSpender : (allowanceSpenderWord I).toNat < EVM.addressModulus) :
    allowanceStorageSlot I =
      mapSlot (allowanceSpenderWord I) (mapSlot (allowanceOwnerWord I) ⟨2⟩) := by
  unfold allowanceStorageSlot allowanceSlot allowanceOwnerSlot allowanceOwnerKey allowanceSpenderKey
  rw [keyValueToWord_address_of_canonical _ hcanonOwner,
    keyValueToWord_address_of_canonical _ hcanonSpender]

theorem allowanceStorageSlot_eq_mapSlot_masked (I : ExecutionEnv) :
    allowanceStorageSlot I =
      mapSlot (allowanceSpenderMaskedWord I) (mapSlot (allowanceOwnerMaskedWord I) ⟨2⟩) := by
  unfold allowanceStorageSlot allowanceSlot allowanceOwnerSlot allowanceOwnerKey allowanceSpenderKey
    allowanceOwnerMaskedWord allowanceSpenderMaskedWord
  rw [keyValueToWord_address_ofNat_mask, keyValueToWord_address_ofNat_mask]

theorem uniswapDecode_allowance_ok {I : ExecutionEnv}
    (hsz68 : 68 ≤ I.calldata.size) :
    config.externalABI.decodeCalldata? (allowanceTransition.params.map Param.name)
      (transitionSignature allowanceTransition).paramTypes I.calldata = some (allowanceStore I) := by
  show config.externalABI.decodeCalldata? ["owner", "spender"] [legacyAddr, legacyAddr] I.calldata = _
  simpa [allowanceStore, allowanceOwnerValue, allowanceSpenderValue, allowanceOwnerWord,
    allowanceSpenderWord, calldataWord]
    using! decodeCalldata_legacyAddress_legacyAddress_ok (cd := I.calldata) (x := "owner")
      (y := "spender") hsz68

theorem uniswapDecode_allowance_none_short {I : ExecutionEnv}
    (hsz4 : 4 ≤ I.calldata.size) (hshort : I.calldata.size < 68) :
    config.externalABI.decodeCalldata? (allowanceTransition.params.map Param.name)
      (transitionSignature allowanceTransition).paramTypes I.calldata = none := by
  show config.externalABI.decodeCalldata? ["owner", "spender"] [legacyAddr, legacyAddr] I.calldata = none
  simpa using! decodeCalldata_legacyAddress_legacyAddress_none_short
    (cd := I.calldata) (x := "owner") (y := "spender") hsz4 hshort

/-- The Stele `allowance(address,address)` body returns `allowance[owner][spender]`. -/
theorem uniswapAllowanceBodyReturns (evm : EVM.State) (I : ExecutionEnv)
    (h : evm.executionEnv.weiValue = ⟨0⟩) :
    ExecTransitionBody fork config contract evm (allowanceStore I) allowanceTransition.body
      (.returned { contract := contract, locals := allowanceStore I } evm
        (some [(.int (Int.ofNat
          (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner
            (allowanceStorageSlot I)).toNat))])) := by
  have hgowner := allowanceStore_owner_getElem? I
  have hgspender := allowanceStore_spender_getElem? I
  exact ExecFuncBody.execBlockRet <|
    (ABlock.start.requireStep (evalCallvalueEq_true h)).returns (by
      rw [evalExpr_storage_scalar (hbackend := rfl) (t := .int uint256Int)
        (er := allowanceEvaledRef I)
        (loc := wordLoc (allowanceStorageSlot I))
        (hbase := by simp [allowanceStore, allowanceRef])
        (her := by
          simp only [evalStorageRef, evalStorageRefSteps, evalStorageRefStep, allowanceRef,
            allowanceEvaledRef, evalExpr?, EvalResult.bind, EvalResult.ofOption, bind, pure,
            valueToKey?, Std.HashMap.get?_eq_getElem?, hgowner, hgspender,
            allowanceOwnerValue, allowanceSpenderValue, allowanceOwnerKey, allowanceSpenderKey])
        (hty := by rfl)
        (hloc := by rfl)]
      exact congrArg EvalResult.ok (storageLocLoad_uint256 evm (allowanceStorageSlot I)))

/-! ## EVM trace -/

/-- The optimized external wrapper for `allowance(address,address)` masks both address calldata
    words and jumps to the shared nested-mapping getter routine at pc 5987. -/
theorem uniswapAllowanceX_decoded {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hreach : ∃ k C, RD fork uniswapV2PairBytecode I g
      (initState σ σ₀ g A I) ⟨1421⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork uniswapV2PairBytecode I g (initState σ σ₀ g A I) ⟨5987⟩
        [allowanceSpenderMaskedWord I, allowanceOwnerMaskedWord I, ⟨861⟩, sel]
        solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, rd1443⟩ := RD.uniswapTwoAddressGetterLenOk
    (entry := ⟨1421⟩) (routine := ⟨5987⟩) hreach
    uniswap_two_address_getter_entry_wf (by jump_dest) hsz68 hsize
  obtain ⟨_, _, rd5987⟩ := RD.uniswapTwoAddressGetterMaskAndJumpMasked
    (entry := ⟨1421⟩) (routine := ⟨5987⟩) (R := [sel]) rd1443
    uniswap_two_address_getter_entry_wf (by jump_dest)
    (by simp only [List.length_singleton]; omega)
  exact ⟨_, _, by
    simpa [allowanceOwnerMaskedWord, allowanceSpenderMaskedWord, allowanceOwnerWord,
      allowanceSpenderWord] using rd5987⟩

/-- Short-calldata path for `allowance(address,address)` from the dispatcher body entry.

This covers calldata with a selector present but fewer than two ABI words. The dispatcher-level
`calldatasize < 4` branch remains in `Correct.lean`.
-/
theorem uniswapAllowanceX_shortarg {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hsz4 : 4 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hshort : I.calldata.size < 68)
    (hreach : ∃ k C, RD fork uniswapV2PairBytecode I g
      (initState σ σ₀ g A I) ⟨1421⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork uniswapV2PairBytecode g (initState σ σ₀ g A I) := by
  exact RD.uniswapTwoAddressGetterShort
    (entry := ⟨1421⟩) (routine := ⟨5987⟩)
    hreach uniswap_two_address_getter_entry_wf hsz4 hsize hshort

/-- The EVM `allowance(address,address)` success path loads the explicit nested mapping slot and
    returns it. -/
theorem uniswapX_allowance_ok {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hsz68 : 68 ≤ I.calldata.size) (hsize : I.calldata.size < UInt256.size)
    (hreach : ∃ k C, RD fork uniswapV2PairBytecode I g
      (initState σ σ₀ g A I) ⟨1421⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDret fork uniswapV2PairBytecode g (initState σ σ₀ g A I) σ
      (UInt256.toByteArray (allowanceWord σ I)) := by
  obtain ⟨_, _, rd5987⟩ := uniswapAllowanceX_decoded (g := g) hsz68 hsize hreach
  obtain ⟨_, _, rd6005⟩ := RD.uniswapNestedMappingInnerHash (pc := ⟨5987⟩)
    (baseSlot := ⟨2⟩) (owner := allowanceOwnerMaskedWord I)
    (spender := allowanceSpenderMaskedWord I)
    (ret := ⟨861⟩) (R := [sel]) rd5987 uniswap_nested_mapping_getter_wf
    (by simp only [List.length_singleton]; omega)
  obtain ⟨_, _, rd6013⟩ := RD.uniswapNestedMappingOuterHash (pc := ⟨5987⟩)
    (baseSlot := ⟨2⟩) (owner := allowanceOwnerMaskedWord I)
    (spender := allowanceSpenderMaskedWord I)
    (ret := ⟨861⟩) (R := [sel]) rd6005 uniswap_nested_mapping_getter_wf
    (by simp only [List.length_singleton]; omega)
  obtain ⟨k861, C861, rd861raw⟩ := RD.uniswapNestedMappingLoadAndJump
    (pc := ⟨5987⟩) (baseSlot := ⟨2⟩)
    (slot := mapSlot (allowanceSpenderMaskedWord I) (mapSlot (allowanceOwnerMaskedWord I) ⟨2⟩))
    (ret := ⟨861⟩) (R := [sel]) rd6013 uniswap_nested_mapping_getter_wf (by jump_dest)
    (by simp only [List.length_singleton]; omega)
  have hslot := allowanceStorageSlot_eq_mapSlot_masked I
  have hword :
      (σ.get? I.codeOwner |>.option ⟨0⟩
          (fun acc => acc.storage.getD
            (mapSlot (allowanceSpenderMaskedWord I)
              (mapSlot (allowanceOwnerMaskedWord I) ⟨2⟩)) ⟨0⟩))
        = allowanceWord σ I := by
    unfold allowanceWord
    rw [hslot]
  have rd861 : RD fork uniswapV2PairBytecode I g (initState σ σ₀ g A I) ⟨861⟩
      (allowanceWord σ I :: ⟨861⟩ :: [sel])
      (uniswapNestedMappingHashMem ⟨2⟩ (allowanceOwnerMaskedWord I)
        (allowanceSpenderMaskedWord I))
      (UInt256.ofNat 3) ByteArray.empty σ k861 C861 := by
    simpa only [hword] using rd861raw
  exact RD.uniswapReturnWord861FromMem
    (val := allowanceWord σ I) (ret := ⟨861⟩) (R := [sel])
    (mem := uniswapNestedMappingHashMem ⟨2⟩ (allowanceOwnerMaskedWord I)
      (allowanceSpenderMaskedWord I))
    (memout := uniswapNestedMappingReturnMem ⟨2⟩ (allowanceOwnerMaskedWord I)
      (allowanceSpenderMaskedWord I) (allowanceWord σ I))
    rd861
    (uniswapNestedMappingHashMem_mload64 ⟨2⟩ (allowanceOwnerMaskedWord I)
      (allowanceSpenderMaskedWord I))
    (by rfl)
    (uniswapNestedMappingReturnMem_mload64 ⟨2⟩ (allowanceOwnerMaskedWord I)
      (allowanceSpenderMaskedWord I) (allowanceWord σ I))
    (uniswapNestedMappingReturnMem_read128 ⟨2⟩ (allowanceOwnerMaskedWord I)
      (allowanceSpenderMaskedWord I) (allowanceWord σ I))
    (by simp only [List.length_singleton]; omega)

/-- Success refinement slice for `allowance(address,address)`, including masked noncanonical
address calldata words. -/
theorem uniswapAllowanceBodyCoreOk
    {σ σ₀ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = uniswapV2PairBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩)
    (hsz68 : 68 ≤ I.calldata.size)
    (hdispatch : dispatchMsg contract I.calldata = some allowanceTransition)
    (hdecode :
      config.externalABI.decodeCalldata? (allowanceTransition.params.map Param.name)
        (transitionSignature allowanceTransition).paramTypes I.calldata = some (allowanceStore I))
    (hreach : ∃ k C, RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨1421⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    runtimeRefinementFor fork config contract σ σ₀ g A I := by
  have hbody :
      ExecTransitionBody fork config contract
        (initState σ σ₀ (Sat256.ofUInt256 g) A I)
        (allowanceStore I)
        allowanceTransition.body
        (.returned { contract := contract, locals := allowanceStore I }
          (initState σ σ₀ (Sat256.ofUInt256 g) A I)
          (some [(.int (Int.ofNat (allowanceWord σ I).toNat))])) := by
    simpa [allowanceWord, allowanceStorageSlot, initState, Stele.EVM.storageLoad,
      State.lookupAccount] using!
      uniswapAllowanceBodyReturns
        (initState σ σ₀ (Sat256.ofUInt256 g) A I) I
        (by simp only [initState]; exact hwv)
  exact (uniswapX_allowance_ok (g := Sat256.ofUInt256 g) hsz68 hsize hreach)
    |>.reEquivExecution hcode hdispatch hdecode hbody
      (returnEquiv_of_encode
        (by simpa [uint256] using! uint256ReturnEncoding (allowanceWord σ I)))

/-- Short-calldata decode-failure refinement slice for `allowance(address,address)`.

The matched selector has too few ABI words.
-/
theorem uniswapAllowanceBodyCoreDecodeFailed_short
    {σ σ₀ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = uniswapV2PairBytecode) (hsize : I.calldata.size < UInt256.size)
    (hsz4 : 4 ≤ I.calldata.size) (hshort : I.calldata.size < 68)
    (hdispatch : dispatchMsg contract I.calldata = some allowanceTransition)
    (hreach : ∃ k C, RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨1421⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    runtimeRefinementFor fork config contract σ σ₀ g A I := by
  have hdec := uniswapDecode_allowance_none_short (I := I) hsz4 hshort
  exact (uniswapAllowanceX_shortarg (g := Sat256.ofUInt256 g)
      hsz4 hsize hshort hreach)
    |>.reEquivDecodingFailed hcode hdispatch hdec

/-- Success `allowance(address,address)` refinement slice, packaged from selector
dispatch through the body core. -/
theorem uniswapAllowanceBodyOk
    {σ σ₀ A I} {g : UInt256}
    (hcode : I.code = uniswapV2PairBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩) (hsel : selIs I ⟨#[0xdd, 0x62, 0xed, 0x3e]⟩)
    (hsz68 : 68 ≤ I.calldata.size)
    (hdispatch : dispatchMsg contract I.calldata = some allowanceTransition) :
    runtimeRefinementFor fork config contract σ σ₀ g A I := by
  have hsz4 : 4 ≤ I.calldata.size :=
    calldata_size_ge_of_selIs I ⟨#[0xdd, 0x62, 0xed, 0x3e]⟩ rfl hsel
  exact uniswapAllowanceBodyCoreOk hcode hsize hwv hsz68
    hdispatch
    (uniswapDecode_allowance_ok hsz68)
    (uniswapReachAllowanceBody (g := Sat256.ofUInt256 g) hcode hwv hsz4 hsize hsel)

/-- Short-calldata decode-failure `allowance(address,address)` refinement slice, packaged from
selector dispatch through the body core. -/
theorem uniswapAllowanceBodyDecodeFailed_short
    {σ σ₀ A I} {g : UInt256}
    (hcode : I.code = uniswapV2PairBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩) (hsel : selIs I ⟨#[0xdd, 0x62, 0xed, 0x3e]⟩)
    (hshort : I.calldata.size < 68)
    (hdispatch : dispatchMsg contract I.calldata = some allowanceTransition) :
    runtimeRefinementFor fork config contract σ σ₀ g A I := by
  have hsz4 : 4 ≤ I.calldata.size :=
    calldata_size_ge_of_selIs I ⟨#[0xdd, 0x62, 0xed, 0x3e]⟩ rfl hsel
  exact uniswapAllowanceBodyCoreDecodeFailed_short hcode hsize hsz4 hshort hdispatch
    (uniswapReachAllowanceBody (g := Sat256.ofUInt256 g) hcode hwv hsz4 hsize hsel)

theorem uniswapAllowanceBody
    {σ σ₀ A I} {g : UInt256}
    (hcode : I.code = uniswapV2PairBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩) (hsel : selIs I ⟨#[0xdd, 0x62, 0xed, 0x3e]⟩)
    (hdispatch : dispatchMsg contract I.calldata = some allowanceTransition) :
    runtimeRefinementFor fork config contract σ σ₀ g A I := by
  by_cases hsz68 : 68 ≤ I.calldata.size
  · exact uniswapAllowanceBodyOk hcode hsize hwv hsel hsz68 hdispatch
  · exact uniswapAllowanceBodyDecodeFailed_short hcode hsize hwv hsel (by omega) hdispatch

end UniswapV2Pair
