import Benchmarks.Scaffolds.TimelockController.Bytecode
import Benchmarks.Scaffolds.TimelockController.Spec
import Benchmarks.Scaffolds.TimelockController.CreationBytecode
import Stele.Refine

/-!
# OpenZeppelin TimelockController constructor correctness stub

The creation bytecode deploys the concrete payable wrapper with initial delay `1 days`,
`msg.sender` as admin/proposer/canceller, and `address(0)` as open executor.  The
constructor-equivalence proof is the benchmark target.
-/

open Stele ABI Ethereum Ethereum.EVM

namespace OpenZeppelinBench.TimelockController

theorem timelockControllerBenchConstructorCorrect :
    typedConstructorRefinement config timelockControllerBenchCreationBytecode contract
      (fun _ => timelockControllerBenchBytecode) := by
  sorry

end OpenZeppelinBench.TimelockController
