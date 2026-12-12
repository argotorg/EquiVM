import Examples.UniswapV2Pair.PairBalanceCallCases
import Examples.UniswapV2Pair.PairBalanceDepthRuntime
import Examples.UniswapV2Pair.BurnInitialSource
import Examples.UniswapV2Pair.BalanceCallSource

variable {fork : Ethereum.Fork}
open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
namespace UniswapV2Pair
set_option maxRecDepth 2000000

set_option maxHeartbeats 1000000 in
theorem uniswapPairBalanceCallRuntimeAnyDepthCases
    {g : Sat256} {s0 : State} {I : ExecutionEnv} {site : PairBalanceCallSite}
    {σ : AccountMap}
    {base rdata : ByteArray} {aw ptr target : UInt256} {R : List UInt256} {k C : Nat}
    (evm : EVM.State) (token : AccountAddress) (locals : Store) (var retVar : Ident)
    (rd : RD fork uniswapV2PairBytecode I g s0 (site.pc)
      (target :: target :: ptr :: ⟨36⟩ :: ptr :: ⟨32⟩ :: (ptr + ⟨36⟩) :: balanceOfSelectorWord :: target :: R)
      (balanceDynamicCalldataMem base ptr (UInt256.ofNat I.codeOwner.val))
      (balanceDynamicCalldataWords aw ptr) rdata σ k C)
    (ha : σ = evm.accountMap) (he : evm.executionEnv = I)
    (hs : evm.executionEnv.tx.σ₀ = s0.executionEnv.tx.σ₀)
    (hreceiver : evalExpr? config { contract := contract, locals := locals } evm (.var var) = .ok (.address token))
    (htoken : token = AccountAddress.ofUInt256 target)
    (hin : 96 ≤ base.size) (hgap : ptr.toNat - base.size < USize.size) (hlo : 96 ≤ ptr.toNat)
    (haw : aw.toNat * 32 < UInt256.size) (hfit : ptr.toNat + 67 < UInt256.size)
    (hread : base.readWithPadding 64 32 = ptr.toByteArray) (hov : R.length + 12 ≤ 1024) :
    (ExecBlock fork config { contract := contract, locals := locals } evm (balanceOfThisStmts (.var var) retVar) .reverted ∧
      RDrev fork uniswapV2PairBytecode g s0) ∨
    ∃ (evm' : EVM.State) (σ' : AccountMap) (out : ByteArray) (k' C' : Nat),
      ExecBlock fork config { contract := contract, locals := locals } evm (balanceOfThisStmts (.var var) retVar)
        (.ok { contract := contract, locals := locals.insert retVar (uniswapUint256Value
          (UInt256.ofNat (fromByteArrayBigEndian (out.extract 0 32)))) } evm') ∧
      σ' = evm'.accountMap ∧ evm'.executionEnv.tx.σ₀ = s0.executionEnv.tx.σ₀ ∧ evm'.executionEnv = I ∧
      32 ≤ out.size ∧ out.size < UInt256.size ∧
      RD fork uniswapV2PairBytecode I g s0 (site.pc + ⟨57⟩)
        (UInt256.ofNat (fromByteArrayBigEndian (out.extract 0 32)) :: R)
        (balanceDynamicReturnMem base ptr (UInt256.ofNat I.codeOwner.val) out)
        (balanceDynamicCalldataWords aw ptr) out σ' k' C' := by
  by_cases hdepth : I.depth.val < 1024
  · exact uniswapPairBalanceCallRuntimeCases evm token locals var retVar rd ha he hs
      hreceiver htoken hdepth hin hgap hlo haw hfit hread hov
  · have hd : I.depth = 1024 := Fin.ext (by have := I.depth.isLt; omega)
    have hguard := evalExpr_uniswap_codeGuard ha htoken hreceiver
    by_cases hcode : extCodeSizeWord σ target = ⟨0⟩
    · refine Or.inl ⟨?_, RD.uniswapPairBalanceNoCodeReverts rd hcode (by simp only [List.length_cons]; omega)⟩
      exact checkedExternalCallVarNoCode (retVar := retVar) (name := "balanceOf")
        (sendVal := 0) (args := [this]) (perm := false) (by simpa only [hcode] using! hguard)
    · have hpos : 0 < (extCodeSizeWord σ target).toNat :=
        Nat.pos_of_ne_zero (fun hz ↦ hcode (uint256_toNat_eq_zero hz))
      have hguard' : evalExpr? config { contract := contract, locals := locals } evm
          (.binary .gt (.extCodeSize (.var var)) (.intLit 0)) = .ok (.bool true) := by
        simpa only [decide_eq_true hpos] using hguard
      have hargs := evalExprs_uniswap_this_single evm locals
      have hcall : typedCallViaEVM fork config evm (EVM.address token) "balanceOf" 0
          [.address evm.executionEnv.codeOwner]
          (false, { evm with substate := (Ethereum.EVM.callSubstate fork
            evm.accountMap (EVM.address token) evm.substate) }, ByteArray.empty) false := by
        refine ⟨_, balanceOfThisCalldataMem_encode evm.executionEnv.codeOwner, ?_⟩
        apply callViaEVM.callNotMade rfl rfl
        rintro ⟨_, hne⟩
        exact hne (by rw [he]; exact hd)
      exact Or.inl ⟨checkedExternalCallFailure (hperm := Or.inl rfl) (retVar := retVar) hguard' hreceiver hargs hcall,
        RD.uniswapPairBalanceDepthReverts rd hcode hd hov⟩

end UniswapV2Pair
