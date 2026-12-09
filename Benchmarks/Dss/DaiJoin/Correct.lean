import Benchmarks.Dss.DaiJoin.Constructor
import Benchmarks.Dss.DaiJoin.Cage
import Benchmarks.Dss.DaiJoin.Dai
import Benchmarks.Dss.DaiJoin.Deny
import Benchmarks.Dss.DaiJoin.ExitRuntime
import Benchmarks.Dss.DaiJoin.Join
import Benchmarks.Dss.DaiJoin.Live
import Benchmarks.Dss.DaiJoin.Rely
import Benchmarks.Dss.DaiJoin.Vat
import Benchmarks.Dss.DaiJoin.Wards
import Stele.Refine

/-!
# MakerDAO/Sky DSS DaiJoin benchmark correctness stub

The upstream Solidity source, optimized runtime bytecode, Stele AST spec, and Stele syntax companion
are present. The runtime-equivalence proof is intentionally left as the benchmark target. This file
also exposes the whole-contract wrapper that combines the constructor and runtime targets.
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace Benchmarks.Dss.DaiJoin

theorem daiJoinCorrect :
    runtimeRefinement config daiJoinBytecode contract := by
  refine runtimeRefinement.intro ?_
  intro σ σ₀ g A I hcode hsize hexists
  by_cases hwv : I.weiValue = ⟨0⟩
  · by_cases hcage : selIs I (daiJoinSelBytes 0)
    · exact daiJoinCageBodyCoreAnyPerm (hexists := hexists) hcode hsize hwv hcage
    · by_cases hdai : selIs I (daiJoinSelBytes 1)
      · exact daiJoinDaiBodyCore hcode hsize hwv hdai
      · by_cases hdeny : selIs I (daiJoinSelBytes 2)
        · exact daiJoinDenyBodyCoreAnyPerm (hexists := hexists) hcode hsize hwv hdeny
        · by_cases hexit : selIs I (daiJoinSelBytes 3)
          · exact daiJoinExitBodyCore hcode hsize hwv hexit
          · by_cases hjoin : selIs I (daiJoinSelBytes 4)
            · exact daiJoinJoinBodyCore hcode hsize hwv hjoin
            · by_cases hlive : selIs I (daiJoinSelBytes 5)
              · exact daiJoinLiveBodyCore hcode hsize hwv hlive
              · by_cases hrely : selIs I (daiJoinSelBytes 6)
                · exact daiJoinRelyBodyCoreAnyPerm (hexists := hexists) hcode hsize hwv hrely
                · by_cases hvat : selIs I (daiJoinSelBytes 7)
                  · exact daiJoinVatBodyCore hcode hsize hwv hvat
                  · by_cases hwards : selIs I (daiJoinSelBytes 8)
                    · exact daiJoinWardsBodyCore hcode hsize hwv hwards
                    · exact daiJoinNoDispatch hcode hsize hwv
                        (daiJoinNoSelectorMatches hcage hdai hdeny hexit hjoin hlive hrely hvat
                          hwards)
  · exact daiJoinNonPayable hcode hwv

theorem daiJoinContractCorrect :
    contractRefinement config daiJoinCreationBytecode contract :=
  contractRefinement.of_constant daiJoinConstructorCorrect daiJoinCorrect

end Benchmarks.Dss.DaiJoin
