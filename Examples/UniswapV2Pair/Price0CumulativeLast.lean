import Examples.UniswapV2Pair.Dispatch
import Reasoning.SteleBody

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace UniswapV2Pair

/-! ## `price0CumulativeLast()` getter -/

def price0CumulativeLastWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  solcSlotWordAt ⟨9⟩ σ I

/-- The Stele `price0CumulativeLast()` body returns the uint256 stored in slot 9. -/
theorem uniswapPrice0CumulativeLastBodyReturns (evm : EVM.State) (locals : Store)
    (h : evm.executionEnv.weiValue = ⟨0⟩)
    (hlocals : locals.get? "price0CumulativeLast" = none) :
    ExecTransitionBody fork config contract evm locals price0CumulativeLastTransition.body
      (.returned { contract := contract, locals := locals } evm
        (some [(.int (Int.ofNat
          (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨9⟩).toNat))])) := by
  simpa [price0CumulativeLastTransition] using
    uniswapUint256GetterBodyReturns (slot := ⟨9⟩) (ref := price0CumulativeLastRef)
      (er := ({ base := "price0CumulativeLast", steps := [] } : EvaledStorageRef)) evm locals h
      (by simpa [price0CumulativeLastRef] using hlocals)
      (by
        simp [evalStorageRef, evalStorageRefSteps, price0CumulativeLastRef, EvalResult.bind,
          pure, bind])
      (by decide) (by rfl)

/-- From `price0CumulativeLast()`'s body entry (pc 1025), bytecode returns slot 9. -/
theorem uniswapX_price0CumulativeLast {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hreach : ∃ k C, RD fork uniswapV2PairBytecode I g
      (initState σ σ₀ g A I) ⟨1025⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDret fork uniswapV2PairBytecode g (initState σ σ₀ g A I) σ
      (UInt256.toByteArray (price0CumulativeLastWord σ I)) := by
  exact RD.uniswapWordGetterExternal (entry := ⟨1025⟩) (routine := ⟨3271⟩)
    (slot := ⟨9⟩) hreach uniswap_word_getter_entry_wf uniswap_word_slot_getter_wf
    (by jump_dest) (by jump_dest)

theorem uniswapDecode_price0CumulativeLast {I : ExecutionEnv} (hsz : 4 ≤ I.calldata.size) :
    config.externalABI.decodeCalldata? (price0CumulativeLastTransition.params.map Param.name)
      (transitionSignature price0CumulativeLastTransition).paramTypes I.calldata = some ∅ := by
  show config.externalABI.decodeCalldata? [] [] I.calldata = some ∅
  exact decodeCalldata_empty_ok hsz

/-- `price0CumulativeLast()` body core, parameterized by dispatcher/decode facts. -/
theorem uniswapPrice0CumulativeLastBodyCore
    {σ σ₀ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = uniswapV2PairBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hdispatch : dispatchMsg contract I.calldata = some price0CumulativeLastTransition)
    (hdecode :
      config.externalABI.decodeCalldata? (price0CumulativeLastTransition.params.map Param.name)
        (transitionSignature price0CumulativeLastTransition).paramTypes I.calldata = some ∅)
    (hreach : ∃ k C, RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨1025⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    runtimeRefinementFor fork config contract σ σ₀ g A I := by
  have hbody :
      ExecTransitionBody fork config contract
        (initState σ σ₀ (Sat256.ofUInt256 g) A I) ∅
        price0CumulativeLastTransition.body
        (.returned { contract := contract, locals := ∅ }
          (initState σ σ₀ (Sat256.ofUInt256 g) A I)
          (some [(.int (Int.ofNat (price0CumulativeLastWord σ I).toNat))])) := by
    simpa [price0CumulativeLastWord, solcSlotWordAt, solcSlotWord, initState, Stele.EVM.storageLoad,
      State.lookupAccount] using!
      uniswapPrice0CumulativeLastBodyReturns
        (initState σ σ₀ (Sat256.ofUInt256 g) A I) ∅
        (by simp only [initState]; exact hwv) (by simp)
  exact uniswapUint256GetterBodyCore (entry := ⟨1025⟩) (routine := ⟨3271⟩) (slot := ⟨9⟩)
    hcode hdispatch hdecode hreach uniswap_word_getter_entry_wf
    uniswap_word_slot_getter_wf (by jump_dest) (by rfl)
    (by simpa [price0CumulativeLastWord] using hbody)

/-- `price0CumulativeLast()` wrapper: selector match supplies decode and reach. -/
theorem uniswapPrice0CumulativeLastBody
    {σ σ₀ A I} {g : UInt256}
    (hcode : I.code = uniswapV2PairBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩) (hsel : selIs I ⟨#[0x59, 0x09, 0xc0, 0xd5]⟩)
    (hdispatch : dispatchMsg contract I.calldata = some price0CumulativeLastTransition) :
    runtimeRefinementFor fork config contract σ σ₀ g A I := by
  have hsz : 4 ≤ I.calldata.size :=
    calldata_size_ge_of_selIs I ⟨#[0x59, 0x09, 0xc0, 0xd5]⟩ rfl hsel
  exact uniswapPrice0CumulativeLastBodyCore hcode hwv hdispatch
    (uniswapDecode_price0CumulativeLast hsz)
    (uniswapReachPrice0CumulativeLastBody (g := Sat256.ofUInt256 g) hcode hwv hsz hsize hsel)

end UniswapV2Pair
