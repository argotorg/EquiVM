import Reasoning.Storage
import Benchmarks.Auction.OwnerGuard

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace Auction


theorem ownerWord_canonical (s : SlotMap) :
    (ownerWordOf s).toNat < EVM.addressModulus := by
  rw [ownerWordOf, u256_land_comm]
  exact solcAddrMask_result_canonical _

theorem ownerRead (evm : EVM.State) (locals : Store)
    (hbase : locals.get? "_owner" = none) :
    evalExpr? auctionConfig { contract := auctionContract, locals := locals } evm
      (.storage ownerRef) = .ok (.address
        (AccountAddress.ofNat (ownerWordOf evm.storage).toNat)) := by
  rw [ownerRef, scalarRead evm locals "_owner" .address (auctionAddrLoc ⟨151⟩)
    hbase (by native_decide) rfl, loadAddress]
  congr 3
  exact congrArg UInt256.toNat (u256_land_comm _ _)

theorem evalOwnerEq_true (evm : EVM.State) (locals : Store)
    (hbase : locals.get? "_owner" = none)
    (ho : solcSourceWord evm.executionEnv = ownerWordOf evm.storage) :
    evalExpr? auctionConfig { contract := auctionContract, locals := locals } evm
      (.binary .eq sender (.storage ownerRef)) = .ok (.bool true) := by
  have ha := (sourceAddress_eq_iff evm.executionEnv _
    (ownerWord_canonical evm.storage)).mpr ho
  have hv : (Value.address evm.executionEnv.source == Value.address
      (AccountAddress.ofNat (ownerWordOf evm.storage).toNat)) = true := by
    rw [ha]
    exact beq_self_eq_true _
  simp only [sender, evalExpr?, ownerRead evm locals hbase, EvalResult.bind,
    bind, pure, envValue, evalBinaryOp?, hv]

theorem evalOwnerEq_false (evm : EVM.State) (locals : Store)
    (hbase : locals.get? "_owner" = none)
    (ho : solcSourceWord evm.executionEnv ≠ ownerWordOf evm.storage) :
    evalExpr? auctionConfig { contract := auctionContract, locals := locals } evm
      (.binary .eq sender (.storage ownerRef)) = .ok (.bool false) := by
  have ha : evm.executionEnv.source ≠
      AccountAddress.ofNat (ownerWordOf evm.storage).toNat := by
    exact fun h => ho ((sourceAddress_eq_iff evm.executionEnv _
      (ownerWord_canonical evm.storage)).mp h)
  have hv : (Value.address evm.executionEnv.source == Value.address
      (AccountAddress.ofNat (ownerWordOf evm.storage).toNat)) = false := by
    rw [beq_eq_false_iff_ne]
    exact fun h => ha (Value.address.inj h)
  simp only [sender, evalExpr?, ownerRead evm locals hbase, EvalResult.bind,
    bind, pure, envValue, evalBinaryOp?, hv]

end Auction
