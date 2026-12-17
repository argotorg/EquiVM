import Stele.DiffTest.Harness
import EquiVM.Examples.ERC20.Spec
import EquiVM.Examples.ERC20.Bytecode
import EquiVM.Examples.ERC20.Initcode
import EquiVM.Examples.Ballot.Spec
import EquiVM.Examples.Ballot.Bytecode
import EquiVM.Examples.Ballot.Selectors
import EquiVM.Examples.SimpleAuction.Spec
import EquiVM.Examples.SimpleAuction.Bytecode
import EquiVM.Examples.SimpleAuction.Initcode
import EquiVM.Examples.BlindAuction.Spec
import EquiVM.Examples.BlindAuction.Bytecode
import EquiVM.Examples.BlindAuction.Initcode
import EquiVM.Examples.Caller.Spec
import EquiVM.Examples.Caller.Bytecode
import EquiVM.Examples.Caller.Selectors
import EquiVM.Examples.Caller.Initcode
import EquiVM.Examples.Pow.Spec
import EquiVM.Examples.Pow.Bytecode
import EquiVM.Examples.Pow.Selectors
import EquiVM.Examples.Pow.Initcode
import EquiVM.Examples.Truth.Spec
import EquiVM.Examples.Truth.Bytecode
import EquiVM.Examples.Truth.Selectors
import EquiVM.Examples.StringStoreLite.Spec
import EquiVM.Examples.StringStoreLite.Bytecode
import EquiVM.Examples.StringStoreLite.Selectors
import EquiVM.Examples.StringStoreLite.Initcode
import EquiVM.Examples.Reuse.Spec
import EquiVM.Examples.Reuse.Bytecode
import EquiVM.Examples.Reuse.Selectors
import EquiVM.Examples.Reuse.Initcode
import EquiVM.Examples.TinyImmutable.Spec
import EquiVM.Examples.TinyImmutable.Bytecode
import EquiVM.Examples.TinyImmutable.CreationBytecode
import EquiVM.Examples.TinyImmutable.ImmutableCode
import EquiVM.Tests.DiffTest.Generated
import EquiVM.Examples.UniswapV2Pair.Spec
import EquiVM.Examples.UniswapV2Pair.Bytecode
import EquiVM.Examples.UniswapV2Pair.Selectors
import EquiVM.Examples.VyperERC20.Spec
import EquiVM.Examples.VyperERC20.Bytecode
import EquiVM.Examples.VyperERC20.Selectors
import EquiVM.Examples.VyperERC20.Initcode
import EquiVM.Examples.CtorStore.Spec
import EquiVM.Examples.CtorStore.Bytecode
import EquiVM.Examples.CtorStore.Initcode
import EquiVM.Examples.CtorTruth.Spec
import EquiVM.Examples.CtorTruth.Bytecode
import EquiVM.Examples.CtorTruth.Selectors
import EquiVM.Examples.CtorTruth.Initcode

/-!
# Differential test targets

Every registered specification with its compiled artifact.  Add a target here to put a contract
under the differential suite; `Main.lean` runs them all.
-/

namespace EquiVM.Tests.DiffTest

open Stele Stele.DiffTest Ethereum

def erc20 : Target :=
  { name := "ERC20", contract := ERC20.erc20Contract, config := erc20Config,
    runtime := erc20Bytecode, initcode := some erc20Initcode,
    callees := standardCallees, words := [10 ^ 18, 10 ^ 6] }

def ballot : Target :=
  { name := "Ballot", contract := Ballot.ballotContract, config := ballotConfig,
    runtime := ballotBytecode, callees := standardCallees, words := [0, 1, 2, 3, 7] }

def simpleAuction : Target :=
  { name := "SimpleAuction", contract := SimpleAuction.simpleAuctionContract,
    config := simpleAuctionConfig, runtime := simpleAuctionBytecode,
    initcode := some simpleAuctionInitcode, callees := standardCallees,
    words := [0, 1, 60, 3600, 10 ^ 18] }

def blindAuction : Target :=
  { name := "BlindAuction", contract := BlindAuction.blindAuctionContract,
    config := blindAuctionConfig, runtime := blindAuctionBytecode,
    initcode := some blindAuctionInitcode, callees := standardCallees,
    words := [0, 1, 60, 3600, 10 ^ 18] }

/-- `Caller.run(t, n)` calls `pow2(n)` on `t`: the callee pool includes a real `Pow` deployment. -/
def caller : Target :=
  { name := "Caller", contract := Caller.callerContract, config := callerConfig,
    runtime := callerBytecode, initcode := some callerInitcode,
    callees := (EVM.address 0x5100, powBytecode) :: standardCallees, words := [0, 1, 2, 7, 255, 256] }

def pow : Target :=
  { name := "Pow", contract := Pow.powContract, config := powConfig,
    runtime := powBytecode, initcode := some powInitcode, words := [0, 1, 2, 7, 255, 256, 257] }

def truth : Target :=
  { name := "Truth", contract := truthContract, config := truthConfig, runtime := truthBytecode }

def stringStoreLite : Target :=
  { name := "StringStoreLite", contract := StringStoreLite.stringStoreLiteContract,
    config := stringStoreLiteConfig, runtime := stringStoreLiteBytecode,
    initcode := some stringStoreLiteInitcode }

def reuse : Target :=
  { name := "Reuse", contract := Reuse.cContract, config := cConfig,
    runtime := cBytecode, initcode := some cInitcode }

/-- TinyImmutable at one valuation: the runtime is the template patched with the immutables, and a
    constructor must return the template patched with its final immutables. -/
def tinyImmutable : Target :=
  let store : Store := ((∅ : Store).insert "owner" (.address (EVM.address 0x2000))).insert "scale" (.int 3)
  { name := "TinyImmutable", contract := TinyImmutable.contract, config := TinyImmutable.config,
    runtime := TinyImmutable.immutableLayout.deployed TinyImmutable.tinyImmutableBytecode store,
    immutables := store, initcode := some TinyImmutable.tinyImmutableCreationBytecode,
    runtimeCodeOf := some fun imms => TinyImmutable.immutableLayout.deployed TinyImmutable.tinyImmutableBytecode imms,
    words := [0, 1, 3, 2 ^ 128, 2 ^ 256 - 1] }

def uniswapV2Pair : Target :=
  { name := "UniswapV2Pair", contract := UniswapV2Pair.contract, config := UniswapV2Pair.config,
    runtime := UniswapV2Pair.uniswapV2PairBytecode, callees := standardCallees,
    words := [10 ^ 3, 10 ^ 18, 2 ^ 112 - 1] }

/-- The ERC20 specification against Vyper's compiler output. -/
def vyperERC20 : Target :=
  { name := "VyperERC20", contract := VyperERC20.erc20Contract, config := vyperERC20Config,
    runtime := vyperERC20Bytecode, initcode := some vyperERC20Initcode,
    words := [10 ^ 18, 10 ^ 6] }

def ctorStore : Target :=
  { name := "CtorStore", contract := CtorStore.contract, config := ctorStoreConfig,
    runtime := ctorStoreRuntimeBytecode, initcode := some ctorStoreInitcode }

def ctorTruth : Target :=
  { name := "CtorTruth", contract := CtorTruth.contract, config := ctorTruthConfig,
    runtime := ctorTruthRuntimeBytecode, initcode := some ctorTruthInitcode }

/-! ## Fixtures (contracts written for the suite) -/

/-- `Factory`: `new` with and without salt, `for`/`break`/`continue`, `try`/`catch`, `pop`, `delete`.
    The generated target, with a deployed `Child` in the callee pool so `tryGet` can succeed. -/
def factory : Target :=
  { Fixtures.Factory.diffTarget with
    callees := (EVM.address 0x5200, Fixtures.Factory.childRuntimeBytecode) :: standardCallees,
    words := [0, 1, 2, 3, 4, 5, 7] }

def fixtures : List Target := [factory]

def examples : List Target :=
  [truth, pow, reuse, erc20, caller, stringStoreLite, tinyImmutable, ballot, simpleAuction, blindAuction,
   ctorStore, ctorTruth, vyperERC20, uniswapV2Pair]

/-- Every target: the ones above, then the generated ones (`Generated.lean`) not already named. -/
def allTargets : List Target :=
  let manual := fixtures ++ examples
  manual ++ generatedTargets.filter fun t => !manual.any (·.name == t.name)

end EquiVM.Tests.DiffTest
