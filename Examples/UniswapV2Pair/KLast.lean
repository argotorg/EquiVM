import Examples.UniswapV2Pair.Dispatch
import Reasoning.SteleBody

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace UniswapV2Pair

/-! ## `kLast()` getter -/

def kLastWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  solcSlotWordAt ⟨11⟩ σ I

/-- The Stele `kLast()` body returns the uint256 stored in slot 11. -/
theorem uniswapKLastBodyReturns (evm : EVM.State) (locals : Store)
    (h : evm.executionEnv.weiValue = ⟨0⟩)
    (hlocals : locals.get? "kLast" = none) :
    ExecTransitionBody fork config contract evm locals kLastTransition.body
      (.returned { contract := contract, locals := locals } evm
        (some [(.int (Int.ofNat
          (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨11⟩).toNat))])) := by
  simpa [kLastTransition] using
    uniswapUint256GetterBodyReturns (slot := ⟨11⟩) (ref := kLastRef)
      (er := ({ base := "kLast", steps := [] } : EvaledStorageRef)) evm locals h
      (by simpa [kLastRef] using hlocals)
      (by simp [evalStorageRef, evalStorageRefSteps, kLastRef, EvalResult.bind, pure, bind])
      (by decide) (by rfl)

/-- From `kLast()`'s external body entry (pc 1117), the bytecode returns slot 11. -/
theorem uniswapX_kLast {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hreach : ∃ k C, RD fork uniswapV2PairBytecode I g
      (initState σ σ₀ g A I) ⟨1117⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDret fork uniswapV2PairBytecode g (initState σ σ₀ g A I) σ
      (UInt256.toByteArray (kLastWord σ I)) := by
  exact RD.uniswapWordGetterExternal (entry := ⟨1117⟩) (routine := ⟨4069⟩)
    (slot := ⟨11⟩) hreach uniswap_word_getter_entry_wf uniswap_word_slot_getter_wf
    (by jump_dest) (by jump_dest)

theorem uniswapDecode_kLast {I : ExecutionEnv} (hsz : 4 ≤ I.calldata.size) :
    config.externalABI.decodeCalldata? (kLastTransition.params.map Param.name)
      (transitionSignature kLastTransition).paramTypes I.calldata = some ∅ := by
  show config.externalABI.decodeCalldata? [] [] I.calldata = some ∅
  exact decodeCalldata_empty_ok hsz

/-- `kLast()` body core, parameterized by dispatcher/decode facts owned by `Correct`. -/
theorem uniswapKLastBodyCore
    {σ σ₀ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = uniswapV2PairBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hdispatch : dispatchMsg contract I.calldata = some kLastTransition)
    (hdecode :
      config.externalABI.decodeCalldata? (kLastTransition.params.map Param.name)
        (transitionSignature kLastTransition).paramTypes I.calldata = some ∅)
    (hreach : ∃ k C, RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨1117⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    runtimeRefinementFor fork config contract σ σ₀ g A I := by
  have hbody :
      ExecTransitionBody fork config contract
        (initState σ σ₀ (Sat256.ofUInt256 g) A I) ∅ kLastTransition.body
        (.returned { contract := contract, locals := ∅ }
          (initState σ σ₀ (Sat256.ofUInt256 g) A I)
          (some [(.int (Int.ofNat (kLastWord σ I).toNat))])) := by
    simpa [kLastWord, solcSlotWordAt, solcSlotWord, initState, Stele.EVM.storageLoad,
      State.lookupAccount] using!
      uniswapKLastBodyReturns
        (initState σ σ₀ (Sat256.ofUInt256 g) A I) ∅
        (by simp only [initState]; exact hwv) (by simp)
  exact uniswapUint256GetterBodyCore (entry := ⟨1117⟩) (routine := ⟨4069⟩) (slot := ⟨11⟩)
    hcode hdispatch hdecode hreach uniswap_word_getter_entry_wf
    uniswap_word_slot_getter_wf (by jump_dest) (by rfl)
    (by simpa [kLastWord] using hbody)

/-- `kLast()` body wrapper for top-level routing: selector match supplies decode and reach. -/
theorem uniswapKLastBody
    {σ σ₀ A I} {g : UInt256}
    (hcode : I.code = uniswapV2PairBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩) (hsel : selIs I ⟨#[0x74, 0x64, 0xfc, 0x3d]⟩)
    (hdispatch : dispatchMsg contract I.calldata = some kLastTransition) :
    runtimeRefinementFor fork config contract σ σ₀ g A I := by
  have hsz : 4 ≤ I.calldata.size :=
    calldata_size_ge_of_selIs I ⟨#[0x74, 0x64, 0xfc, 0x3d]⟩ rfl hsel
  exact uniswapKLastBodyCore hcode hwv hdispatch (uniswapDecode_kLast hsz)
    (uniswapReachKLastBody (g := Sat256.ofUInt256 g) hcode hwv hsz hsize hsel)

end UniswapV2Pair
