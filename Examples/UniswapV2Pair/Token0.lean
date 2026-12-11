import Examples.UniswapV2Pair.Dispatch
import Reasoning.SteleBody

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace UniswapV2Pair

/-! ## `token0()` getter -/

def token0Word (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  solcSlotWordAt ⟨6⟩ σ I

abbrev token0ReturnWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  solcAddressSlotWord ⟨6⟩ σ I

/-- The Stele `token0()` body returns the address stored in slot 6. -/
theorem uniswapToken0BodyReturns (evm : EVM.State) (locals : Store)
    (h : evm.executionEnv.weiValue = ⟨0⟩)
    (hlocals : locals.get? "token0" = none) :
    ExecTransitionBody fork config contract evm locals token0Transition.body
      (.returned { contract := contract, locals := locals } evm
        (some [(.address (AccountAddress.ofNat
          (UInt256.land (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner ⟨6⟩)
            solcAddrMask).toNat))])) := by
  simpa [token0Transition] using
    uniswapAddressGetterBodyReturns (slot := ⟨6⟩) (ref := token0Ref)
      (er := ({ base := "token0", steps := [] } : EvaledStorageRef)) evm locals h
      (by simpa [token0Ref] using hlocals)
      (by simp [evalStorageRef, evalStorageRefSteps, token0Ref, EvalResult.bind, pure, bind])
      (by decide) (by rfl)

/-- From `token0()`'s external body entry (pc 817), the bytecode returns slot 6 as an address. -/
theorem uniswapX_token0 {σ σ₀ A I} {g : Sat256} {sel : UInt256}
    (hreach : ∃ k C, RD fork uniswapV2PairBytecode I g
      (initState σ σ₀ g A I) ⟨817⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDret fork uniswapV2PairBytecode g (initState σ σ₀ g A I) σ
      (UInt256.toByteArray (token0ReturnWord σ I)) := by
  exact RD.addressGetterExternal (entry := ⟨817⟩) (routine := ⟨2917⟩)
    (slot := ⟨6⟩) hreach uniswap_address_getter_entry_wf uniswap_address_slot_getter_wf
    (by jump_dest) (by jump_dest)

theorem uniswapDecode_token0 {I : ExecutionEnv} (hsz : 4 ≤ I.calldata.size) :
    config.externalABI.decodeCalldata? (token0Transition.params.map Param.name)
      (transitionSignature token0Transition).paramTypes I.calldata = some ∅ := by
  show config.externalABI.decodeCalldata? [] [] I.calldata = some ∅
  exact decodeCalldata_empty_ok hsz

/-- `token0()` body core, parameterized by the dispatcher/decode facts still owned by `Correct`. -/
theorem uniswapToken0BodyCore
    {σ σ₀ A I} {g : UInt256} {sel : UInt256}
    (hcode : I.code = uniswapV2PairBytecode) (hwv : I.weiValue = ⟨0⟩)
    (hdispatch : dispatchMsg contract I.calldata = some token0Transition)
    (hdecode :
      config.externalABI.decodeCalldata? (token0Transition.params.map Param.name)
        (transitionSignature token0Transition).paramTypes I.calldata = some ∅)
    (hreach : ∃ k C, RD fork uniswapV2PairBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨817⟩ [sel]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    runtimeRefinementFor fork config contract σ σ₀ g A I := by
  have hbody :
      ExecTransitionBody fork config contract
        (initState σ σ₀ (Sat256.ofUInt256 g) A I) ∅ token0Transition.body
        (.returned { contract := contract, locals := ∅ }
          (initState σ σ₀ (Sat256.ofUInt256 g) A I)
          (some [(.address (AccountAddress.ofNat (token0ReturnWord σ I).toNat))])) := by
    simpa [token0Word, token0ReturnWord, initState, Stele.EVM.storageLoad, State.lookupAccount]
      using! uniswapToken0BodyReturns
        (initState σ σ₀ (Sat256.ofUInt256 g) A I) ∅
        (by simp only [initState]; exact hwv) (by simp)
  exact uniswapAddressGetterBodyCore (entry := ⟨817⟩) (routine := ⟨2917⟩) (slot := ⟨6⟩)
    hcode hdispatch hdecode hreach uniswap_address_getter_entry_wf
    uniswap_address_slot_getter_wf (by jump_dest) (by rfl)
    (by simpa [token0ReturnWord] using hbody)

/-- `token0()` body wrapper for top-level routing: selector match supplies decode and reach. -/
theorem uniswapToken0Body
    {σ σ₀ A I} {g : UInt256}
    (hcode : I.code = uniswapV2PairBytecode) (hsize : I.calldata.size < UInt256.size)
    (hwv : I.weiValue = ⟨0⟩) (hsel : selIs I ⟨#[0x0d, 0xfe, 0x16, 0x81]⟩)
    (hdispatch : dispatchMsg contract I.calldata = some token0Transition) :
    runtimeRefinementFor fork config contract σ σ₀ g A I := by
  have hsz : 4 ≤ I.calldata.size :=
    calldata_size_ge_of_selIs I ⟨#[0x0d, 0xfe, 0x16, 0x81]⟩ rfl hsel
  exact uniswapToken0BodyCore hcode hwv hdispatch (uniswapDecode_token0 hsz)
    (uniswapReachToken0Body (g := Sat256.ofUInt256 g) hcode hwv hsz hsize hsel)

end UniswapV2Pair
