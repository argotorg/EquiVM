import Benchmarks.Scaffolds.Klima.Bytecode
import Benchmarks.Scaffolds.Klima.Spec
import Benchmarks.Scaffolds.Klima.CreationBytecode
import Stele.Refine

/-!
# KlimaDAO KlimaToken constructor correctness stub

The optimized creation bytecode deploys the token: `name = "Klima DAO"`, `symbol = "KLIMA"`,
`decimals = 9`, the EIP-712 `DOMAIN_SEPARATOR`, and `_owner = msg.sender`.  There are no immutables,
so the creation bytecode returns the deployed runtime verbatim.  The constructor-equivalence proof is
intentionally left as the benchmark target.
-/

open Stele ABI Ethereum Ethereum.EVM

namespace Benchmarks.Klima

theorem klimaConstructorCorrect :
    typedConstructorRefinement config klimaCreationBytecode contract (fun _ => klimaBytecode) := by
  sorry

end Benchmarks.Klima
