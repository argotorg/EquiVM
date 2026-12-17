import <Module>.Common
import <Module>.CreationBytecode
import Stele.Refine

/-!
# Xxx constructor correctness (TEMPLATE)

Creation-code equivalence: the constructor's EVM trace (arg decode, stores, runtime-code
return) against the Stele constructor body.  For non-trivial constructors split the trace into
`ConstructorTrace*` files (args / stores / return) and the Stele side into `ConstructorSource`,
then assemble here through direct account-map equality — see
`EquiVM/Examples/Ballot/Constructor.lean`.

Shape of the capstone piece:

```
theorem xxxConstructorCorrect :
    typedConstructorRefinement config xxxCreationBytecode contract (fun _ => xxxBytecode) := by
  intro σ σ₀ g A I args deployedInitcode
    hdeploy hcode hcalldata hperm
  -- 1. shape of the deployment payload (initcode ++ ABI-encoded args)
  -- 2. by_cases on weiValue: nonzero ⇒ the callvalue guard reverts on both sides
  -- 3. success: run the creation trace, build the stored account map store-by-store,
  --    and match the Stele constructor evaluation
  sorry
```
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace <Namespace>

-- TODO: xxxCtorDeployment_shape, xxxInitcodeSuccess, per-store account maps,
--       theorem xxxConstructorCorrect (see docstring).

end <Namespace>
