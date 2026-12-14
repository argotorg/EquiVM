import Reasoning.Reach
import Reasoning.SteleBody
import Stele.SolidityLayout
import Stele.Refine

variable {fork : Ethereum.Fork}

/-!
# Constructor — reusable constructor-equivalence proof skeletons

This module contains contract-agnostic glue for constructors whose Solidity/Stele constructor has no
parameters and no body.  Callers still prove their concrete initcode trace, but the deployment,
Stele-side empty-constructor execution, and final constructor-equivalence wrapper are shared.
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Reach

namespace Reasoning.Theory

/-- Successful Solidity deployment of an empty-parameter constructor implies the argument list has
    the constructor parameter length. -/
theorem emptyCtorDeployment_args_length
    {cfg : Config} {contract : ContractDecl} {initcode deployedInitcode : ByteArray}
    {args : List Value}
    (hself : cfg.selfDeployment = genSolidityConstructorDeployment contract.ctor.params)
    (hparams : contract.ctor.params = [])
    (hdeploy : cfg.selfDeployment initcode args = some deployedInitcode) :
    args.length = contract.ctor.params.length := by
  rw [hself, hparams] at hdeploy
  rw [hparams]
  cases args with
  | nil => rfl
  | cons arg rest =>
      simp [genSolidityConstructorDeployment, encodeABIValues?, encodeABIValuesFrom?,
        abiTupleHeadSize?] at hdeploy

/-- Successful Solidity deployment of an empty-parameter constructor appends no ABI tail. -/
theorem emptyCtorDeployment_eq_initcode
    {cfg : Config} {contract : ContractDecl} {initcode deployedInitcode : ByteArray}
    {args : List Value}
    (hself : cfg.selfDeployment = genSolidityConstructorDeployment contract.ctor.params)
    (hparams : contract.ctor.params = [])
    (hdeploy : cfg.selfDeployment initcode args = some deployedInitcode) :
    deployedInitcode = initcode := by
  rw [hself, hparams] at hdeploy
  cases args with
  | nil =>
      simp [genSolidityConstructorDeployment, encodeABIValues?, encodeABIValuesFrom?,
        abiTupleHeadSize?, ByteArray.append_empty] at hdeploy
      exact hdeploy.symm
  | cons arg rest =>
      simp [genSolidityConstructorDeployment, encodeABIValues?, encodeABIValuesFrom?,
        abiTupleHeadSize?] at hdeploy

theorem emptyCtorBodyReturns
    {cfg : Config} {contract : ContractDecl} (evm : EVM.State) (locals : Store)
    (hbody : contract.ctor.body = []) :
    ExecTransitionBody fork cfg contract evm locals contract.ctor.body
      (.returned { contract := contract, locals := locals } evm none) := by
  rw [hbody]
  exact ExecFuncBody.execBlockOK ExecBlock.nil

theorem emptySteleCtorExec
    {cfg : Config} {contract : ContractDecl}
    {σ : Ethereum.AccountMap}
    {σ₀ : Ethereum.AccountMap}
    {g : Ethereum.UInt256}
    {A : Ethereum.Substate}
    {I : Ethereum.ExecutionEnv}
    {args : List Value}
    {initcode deployedInitcode : ByteArray}
    (hself : cfg.selfDeployment = genSolidityConstructorDeployment contract.ctor.params)
    (hparams : contract.ctor.params = [])
    (hbody : contract.ctor.body = [])
    (hdeploy : cfg.selfDeployment initcode args = some deployedInitcode)
    (himm : contract.immutables = [] := by rfl) :
    steleCtorExec fork cfg contract args σ σ₀ g A I
      (.returned
        { contract := contract
          locals := Std.HashMap.ofList (List.zip (contract.ctor.params.map Param.name) args) }
        (initState σ σ₀ (Sat256.ofUInt256 g) A I)
        none) := by
  refine steleCtorExec.intro
    (evmState := initState σ σ₀ (Sat256.ofUInt256 g) A I)
    (argsStore := Std.HashMap.ofList (List.zip (contract.ctor.params.map Param.name) args))
    ?_ (emptyCtorDeployment_args_length hself hparams hdeploy) rfl ?_
  · rfl
  · rw [initialImmutables_noImmutables himm]
    exact emptyCtorBodyReturns _ _ hbody

/-- Generic constructor-equivalence wrapper for empty constructors.

The caller supplies only the concrete `RDret` trace proving that the initcode returns the runtime
bytecode while preserving the account map, and that a successful run keeps the logs (`RDlogs`).
-/
theorem emptyConstructorCorrect_of_RDret
    {cfg : Config} {contract : ContractDecl} {initcode runtimeCode : ByteArray}
    (hself : cfg.selfDeployment = genSolidityConstructorDeployment contract.ctor.params)
    (hparams : contract.ctor.params = [])
    (hbody : contract.ctor.body = [])
    (hrun : ∀ {fork : Ethereum.Fork} {σ : Ethereum.AccountMap}
        {σ₀ : Ethereum.AccountMap}
        {A : Ethereum.Substate}
        {I : Ethereum.ExecutionEnv}
        {g : Sat256},
      I.code = initcode →
      RDret fork initcode g (initState σ σ₀ g A I) σ runtimeCode)
    (hlogs : ∀ {fork : Ethereum.Fork} {σ : Ethereum.AccountMap}
        {σ₀ : Ethereum.AccountMap}
        {A : Ethereum.Substate}
        {I : Ethereum.ExecutionEnv}
        {g : Sat256},
      I.code = initcode →
      RDlogs fork initcode g (initState σ σ₀ g A I) A.logSeries)
    (himm : contract.immutables = [] := by rfl) :
    typedConstructorRefinement cfg initcode contract (fun _ => runtimeCode) := by
  intro fork _hfork σ σ₀ g A I
      args deployedInitcode hdeploy hcode _hcalldata _hperm
  have hdeployed := emptyCtorDeployment_eq_initcode hself hparams hdeploy
  rw [hdeployed] at hcode
  have hrd := hrun (fork := fork) (σ := σ) (σ₀ := σ₀)
      (A := A) (I := I) (g := Sat256.ofUInt256 g) hcode
  have hlog := hlogs (fork := fork) (σ := σ) (σ₀ := σ₀)
      (A := A) (I := I) (g := Sat256.ofUInt256 g) hcode
  rcases hrd with hoog | ⟨s, hX, hacc⟩
  · exact typedConstructorRefinementFor.outOfGas
      (by simpa using Xi_error_of_X (by rw [← hcode] at hoog; exact hoog))
  · have hxi := Xi_success_of_X (by rw [← hcode] at hX; exact hX)
    rw [hacc] at hxi
    refine typedConstructorRefinementFor.execution (by simpa using hxi)
      (emptySteleCtorExec (cfg := cfg) (contract := contract)
        (σ := σ) (σ₀ := σ₀) (g := g) (A := A) (I := I)
        (args := args) (initcode := initcode) (deployedInitcode := deployedInitcode)
        hself hparams hbody hdeploy himm) ?_ (ctorImmutablesFit_noImmutables himm)
    exact ctorResultEquiv.success rfl rfl rfl (hlog s _ hX) rfl

theorem emptyContractCorrect_of_RDret
    {cfg : Config} {contract : ContractDecl} {initcode runtimeCode : ByteArray}
    (hself : cfg.selfDeployment = genSolidityConstructorDeployment contract.ctor.params)
    (hparams : contract.ctor.params = [])
    (hbody : contract.ctor.body = [])
    (hrun : ∀ {fork : Ethereum.Fork} {σ : Ethereum.AccountMap}
        {σ₀ : Ethereum.AccountMap}
        {A : Ethereum.Substate}
        {I : Ethereum.ExecutionEnv}
        {g : Sat256},
      I.code = initcode →
      RDret fork initcode g (initState σ σ₀ g A I) σ runtimeCode)
    (hlogs : ∀ {fork : Ethereum.Fork} {σ : Ethereum.AccountMap}
        {σ₀ : Ethereum.AccountMap}
        {A : Ethereum.Substate}
        {I : Ethereum.ExecutionEnv}
        {g : Sat256},
      I.code = initcode →
      RDlogs fork initcode g (initState σ σ₀ g A I) A.logSeries)
    (hruntime : runtimeRefinement cfg runtimeCode contract)
    (himm : contract.immutables = [] := by rfl) :
    contractRefinement cfg initcode contract :=
  contractRefinement.of_constant
    (emptyConstructorCorrect_of_RDret hself hparams hbody hrun hlogs himm)
    hruntime himm

theorem steleEmptyParamsCtorExec_of_body {cfg : Config} {decl : ContractDecl}
    {σ σ₀ A I} {g : UInt256} {res : ExecResult}
    (hparams : decl.ctor.params = [])
    (hbody : ExecTransitionBody fork cfg decl (initState σ σ₀ (Sat256.ofUInt256 g) A I)
      ∅ decl.ctor.body res)
    (himm : decl.immutables = [] := by rfl) :
    steleCtorExec fork cfg decl [] σ σ₀ g A I res := by
  have hbody' : ExecTransitionBody fork cfg decl (initState σ σ₀ (Sat256.ofUInt256 g) A I)
      ∅ decl.ctor.body res (initialImmutables decl) := by
    rw [initialImmutables_noImmutables himm]; exact hbody
  refine steleCtorExec.intro rfl ?_ ?_ hbody'
  · rw [hparams]; rfl
  · rw [hparams]; rfl

end Reasoning.Theory

namespace Reasoning.Reach

open Reasoning.Theory

theorem RDret.constructorRefinementEmptyParams {cfg : Config} {decl : ContractDecl}
    {σ σ₀ A I} {g : UInt256} {code runtime : ByteArray}
    {acc : AccountMap} {final : EVM.State} {frame : Frame}
    (rd : RDret fork code (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) acc runtime)
    (hcode : I.code = code) (hparams : decl.ctor.params = [])
    (hbody : ExecTransitionBody fork cfg decl (initState σ σ₀ (Sat256.ofUInt256 g) A I)
      ∅ decl.ctor.body (.returned frame final none))
    (ha : acc = final.accountMap)
    (hlogs : RDlogs fork code (Sat256.ofUInt256 g) (initState σ σ₀ (Sat256.ofUInt256 g) A I)
      final.substate.logSeries)
    (himm : decl.immutables = [] := by rfl) :
    typedConstructorRefinementFor fork cfg decl [] σ σ₀ g A I (fun _ => runtime) := by
  rcases rd with hoog | ⟨s, hX, hacc⟩
  · exact typedConstructorRefinementFor.outOfGas
      (by simpa using Xi_error_of_X (by rw [← hcode] at hoog; exact hoog))
  · have hxi := Xi_success_of_X (by rw [← hcode] at hX; exact hX)
    rw [hacc] at hxi
    exact typedConstructorRefinementFor.execution (by simpa using hxi)
      (steleEmptyParamsCtorExec_of_body hparams hbody himm)
      (ctorResultEquiv.success rfl rfl ha (hlogs s _ hX) rfl)
      (ctorImmutablesFit_noImmutables himm)

theorem RDrev.constructorRefinementEmptyParams {cfg : Config} {decl : ContractDecl}
    {σ σ₀ A I} {g : UInt256} {code runtime : ByteArray}
    (rd : RDrev fork code (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I))
    (hcode : I.code = code) (hparams : decl.ctor.params = [])
    (hbody : ExecTransitionBody fork cfg decl (initState σ σ₀ (Sat256.ofUInt256 g) A I)
      ∅ decl.ctor.body .reverted)
    (himm : decl.immutables = [] := by rfl) :
    typedConstructorRefinementFor fork cfg decl [] σ σ₀ g A I (fun _ => runtime) := by
  rcases rd.xiResult hcode with hoog | ⟨g', o, hxi⟩
  · exact typedConstructorRefinementFor.outOfGas (by simpa using hoog)
  · exact typedConstructorRefinementFor.execution (by simpa using hxi)
      (steleEmptyParamsCtorExec_of_body hparams hbody himm) (ctorResultEquiv.revert rfl rfl)
      (ctorImmutablesFit_noImmutables himm)

end Reasoning.Reach
