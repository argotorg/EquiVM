import Benchmarks.Auction.Bytecode
import Benchmarks.Auction.CreationBytecode
import Benchmarks.Auction.Spec
import Benchmarks.Auction.Common
import Reasoning.Constructor
import Stele.Refine

variable {fork : Ethereum.Fork}

/-!
# Auction constructor correctness

The creation prefix enforces the nonpayable guard and returns the exact 6150-byte runtime
embedded at offset 29. It preserves the account map.
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 100000

theorem auctionConstructorBodyCore :
    typedConstructorRefinement auctionConfig auctionCreationBytecode Auction.auctionContract
      (fun _ => auctionBytecode) := by
  intro fork _hfork σ σ₀ g A I args deployed hdeploy hcode _hcalldata _hperm
  have hdeployed := emptyCtorDeployment_eq_initcode
    (cfg := auctionConfig) (contract := Auction.auctionContract) rfl rfl hdeploy
  rw [hdeployed] at hcode
  have hlen := emptyCtorDeployment_args_length
    (cfg := auctionConfig) (contract := Auction.auctionContract) rfl rfl hdeploy
  have hargs : args = [] := List.eq_nil_of_length_eq_zero hlen
  subst args
  have rd0 := RD.initState (fork := fork) (σ := σ) (σ₀ := σ₀)
    (A := A) (g := Sat256.ofUInt256 g) hcode
  have rd5 := evm_run rd0 with [
    push1 ⟨128⟩, push1 ⟨64⟩,
    raw mstore 9 solcFreePtrMem (UInt256.ofNat 3) (by native_decide) mem_cost
      (by rw [show (⟨64⟩ : UInt256).toNat = 64 from by decide]; rfl)
      (by decide) (by evm_ov) ]
  have rd8 := evm_run rd5 with [callvalue, dup1, iszero]
  by_cases hwv : I.weiValue = ⟨0⟩
  · have rd25 := evm_run rd8 with [
      push2 ⟨15⟩, jumpiT (by rw [hwv]; decide) (by jump_dest), jumpdest, pop,
      push2 ⟨6150⟩, dup1, push2 ⟨29⟩, push0 ]
    have rd26 := rd25.codecopy 642 auctionBytecode (UInt256.ofNat 193)
      (by native_decide) mem_cost (by native_decide) (by decide) (by evm_ov)
    have hr := evm_run rd26 with [
      push0, raw ret 0 auctionBytecode (by native_decide) mem_cost
        (by native_decide) (by evm_ov) ]
    rcases hr.xiResult hcode with hoog | ⟨g', A', hsuccess⟩
    · exact typedConstructorRefinementFor.outOfGas (by simpa using hoog)
    · have hstele : steleCtorExec fork auctionConfig Auction.auctionContract [] σ σ₀ g A I
          (.returned { contract := Auction.auctionContract, locals := ∅ }
            (initState σ σ₀ (Sat256.ofUInt256 g) A I) none) :=
        steleCtorExec.intro
          (evmState := initState σ σ₀ (Sat256.ofUInt256 g) A I)
          (argsStore := ∅) rfl rfl rfl
          (ExecFuncBody.execBlockOK
            (ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ExecBlock.nil))
      exact typedConstructorRefinementFor.execution hsuccess hstele
        (ctorResultEquiv.success rfl rfl rfl rfl)
  · have hr := evm_run rd8 with [
      push2 ⟨15⟩, jumpiNT (isZero_eq_zero_of_ne hwv),
      raw solcPush0Dup1Revert0 (by native_decide) (by native_decide) (by native_decide) (by evm_ov)
        ]
    rcases hr.xiResult hcode with hoog | ⟨g', o, hrevert⟩
    · exact typedConstructorRefinementFor.outOfGas (by simpa using hoog)
    · refine typedConstructorRefinementFor.execution hrevert ?_ (ctorResultEquiv.revert rfl rfl)
      exact steleCtorExec.intro
        (evmState := initState σ σ₀ (Sat256.ofUInt256 g) A I)
        (argsStore := ∅) rfl rfl rfl (bodyReverts_nonPayable hwv)

theorem auctionConstructorCorrect :
    typedConstructorRefinement auctionConfig auctionCreationBytecode Auction.auctionContract
      (fun _ => auctionBytecode) :=
  auctionConstructorBodyCore
