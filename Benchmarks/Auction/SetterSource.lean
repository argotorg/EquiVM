import Benchmarks.Auction.OwnerSource

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace Auction

theorem scalarWrite (evm evm' : EVM.State) (locals : Store) (name : Ident)
    (ty : StorageType) (loc : StorageLoc) (value : Value)
    (hbase : locals.get? name = none)
    (hty : storageTypeAt? auctionContract.storage { base := name } = some ty)
    (hloc : auctionConfig.storageBackend.locate? { base := name } = some (.leaf loc))
    (hleaf : (∃ t, ty = .elem t) ∨ (∃ name, ty = .contract name))
    (hstore : (storageLocStore evm.storage loc value).map evm.setStorage = some evm') :
    assignStorageRef? auctionConfig { contract := auctionContract, locals := locals } evm
      .storage { base := name } value =
        .ok ({ contract := auctionContract, locals := locals }, evm') := by
  apply assignStorageRef_storage_scalar_value (hbackend := rfl) hbase _ hty hloc hleaf hstore
  simp [evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind]

theorem ownerSetUint256Split {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (locals : Store) (name param : Ident) (slot value : UInt256)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩)
    (ho : solcSourceWord evm₀.executionEnv = ownerWordOf s)
    (howner : locals.get? "_owner" = none) (hbase : locals.get? name = none)
    (hparam : locals.get? param = some (.int (Int.ofNat value.toNat)))
    (hty : storageTypeAt? auctionContract.storage { base := name } =
      some (.elem (.int uint256Int)))
    (hloc : auctionConfig.storageBackend.locate? { base := name } =
      some (.leaf (auctionUint256Loc slot))) :
    (evm₀.executionEnv.perm = true → ExecTransitionBody auctionConfig auctionContract
      (evm₀.setStorage s) locals
      [nonpayable, .require (.binary .eq sender (.storage ownerRef)),
        .assign .storage { base := name } (.var param)]
      (.returned { contract := auctionContract, locals := locals }
        (evm₀.setStorage (s.store slot value)) none)) ∧
      (evm₀.executionEnv.perm = false → ExecTransitionBody auctionConfig auctionContract
        (evm₀.setStorage s) locals
        [nonpayable, .require (.binary .eq sender (.storage ownerRef)),
          .assign .storage { base := name } (.var param)] .staticViolation) := by
  have hownerEval := evalOwnerEq_true (evm₀.setStorage s) locals howner
    (by rw [storage_setStorage hex, setStorage_executionEnv]; exact ho)
  have hvalue : evalExpr? auctionConfig { contract := auctionContract, locals := locals }
      (evm₀.setStorage s) (.var param) = .ok (.int (Int.ofNat value.toNat)) := by
    simp only [evalExpr?, hparam, EvalResult.ofOption]
  have hassign := scalarWrite (evm₀.setStorage s) _ locals name
    (.elem (.int uint256Int)) (auctionUint256Loc slot) _ hbase hty hloc
    (by exact Or.inl ⟨_, rfl⟩)
    (storageLocStore_threaded hex (storageLocStore_uint256 s slot value))
  have hwv' : (evm₀.setStorage s).executionEnv.weiValue = ⟨0⟩ := by
    simpa only [setStorage_executionEnv] using hwv
  constructor
  · intro hperm
    exact ExecFuncBody.execBlockOK
      (nonpayableRequireAssignStorageBlock hwv' hownerEval hvalue hassign
        (by simpa only [setStorage_executionEnv] using hperm))
  · intro hperm
    exact ExecFuncBody.execBlockStatic
      (nonpayableRequireAssignStorageBlockStatic hwv' hownerEval hvalue hassign
        (by simpa only [setStorage_executionEnv] using hperm))

theorem ownerBodyReverts (evm : EVM.State) (locals : Store) (rest : List Stmt)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (ho : solcSourceWord evm.executionEnv ≠ ownerWordOf evm.storage)
    (howner : locals.get? "_owner" = none) :
    ExecTransitionBody auctionConfig auctionContract evm locals
      (nonpayable :: .require (.binary .eq sender (.storage ownerRef)) :: rest) .reverted :=
  ExecFuncBody.execBlockRevert <|
    nonpayableSecondRequireReverts hwv (evalOwnerEq_false evm locals howner ho)

end Auction
