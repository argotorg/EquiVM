import Examples.UniswapV2Pair.BurnUpdatedBalanceCallRuntime
import Examples.UniswapV2Pair.PairBalanceCallCases
import Examples.UniswapV2Pair.BalanceCallSource

variable {fork : Ethereum.Fork}
open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
namespace UniswapV2Pair
set_option maxRecDepth 2000000

set_option maxHeartbeats 1000000 in
theorem uniswapBurnUpdatedBalanceCallRuntimeCases
    {g : Sat256} {s0 : State} {I : ExecutionEnv} {second : Bool}
    {σ : AccountMap}
    {base rdata : ByteArray} {aw ptr target : UInt256} {R : List UInt256} {k C : Nat}
    (evm : EVM.State) (token : AccountAddress) (locals : Store) (var retVar : Ident)
    (rd : RD fork uniswapV2PairBytecode I g s0 (if second then ⟨4815⟩ else ⟨4697⟩)
      (target :: target :: ptr :: ⟨36⟩ :: ptr :: ⟨32⟩ :: (ptr + ⟨36⟩) :: balanceOfSelectorWord :: target :: R)
      (balanceDynamicCalldataMem base ptr (UInt256.ofNat I.codeOwner.val))
      (balanceDynamicCalldataWords aw ptr) rdata σ k C)
    (ha : σ = evm.accountMap) (he : evm.executionEnv = I)
    (hs : evm.executionEnv.tx.σ₀ = s0.executionEnv.tx.σ₀)
    (hreceiver : evalExpr? config { contract := contract, locals := locals } evm (.var var) = .ok (.address token))
    (htoken : token = AccountAddress.ofUInt256 target) (hdepth : I.depth.val < 1024)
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
      RD fork uniswapV2PairBytecode I g s0 (if second then ⟨4872⟩ else ⟨4754⟩)
        (UInt256.ofNat (fromByteArrayBigEndian (out.extract 0 32)) :: R)
        (balanceDynamicReturnMem base ptr (UInt256.ofNat I.codeOwner.val) out)
        (balanceDynamicCalldataWords aw ptr) out σ' k' C' := by
  cases second with
  | false =>
    exact uniswapPairBalanceCallRuntimeCases (site := .burn0) evm token locals var retVar rd
      ha he hs hreceiver htoken hdepth hin hgap hlo haw hfit hread hov
  | true =>
    exact uniswapPairBalanceCallRuntimeCases (site := .burn1) evm token locals var retVar rd
      ha he hs hreceiver htoken hdepth hin hgap hlo haw hfit hread hov

end UniswapV2Pair
