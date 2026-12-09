import Benchmarks.Safe.V1_0227664.OwnerStorage

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace Benchmarks.Safe.V1_0227664

def ownerCount (s : SlotMap) : UInt256 :=
  s.load ⟨3⟩

def storedThreshold (s : SlotMap) : UInt256 :=
  s.load ⟨4⟩

theorem safeEvalOwnerCount (evm : EVM.State) {s : SlotMap} (hs : evm.storage = s)
    (locals : Store)
    (hb : locals["ownerCount"]? = none) :
    evalExpr? config { contract := contract, locals := locals } evm (.storage ownerCountRef) =
      .ok (.int (Int.ofNat (ownerCount s).toNat)) := by
  apply evalExpr_storage_scalar_value (er := { base := "ownerCount" }) (loc := uint256Loc ⟨3⟩)
  · exact hb
  · simp [evalStorageRef, evalStorageRefSteps, ownerCountRef, EvalResult.bind, bind, pure]
  · rfl
  · rfl
  · rfl
  · rw [hs]
    exact storageLocLoad_uint256 s ⟨3⟩

theorem safeAssignOwnerCount {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (locals : Store) (value : UInt256)
    (hb : locals["ownerCount"]? = none) :
    assignStorageRef? config { contract := contract, locals := locals }
      (evm₀.setStorage s) .storage ownerCountRef
      (.int (Int.ofNat value.toNat)) = .ok ({ contract := contract, locals := locals },
        evm₀.setStorage (s.store ⟨3⟩ value)) := by
  apply assignStorageRef_storage_scalar_value (er := { base := "ownerCount" })
    (loc := uint256Loc ⟨3⟩)
  · exact hb
  · simp [evalStorageRef, evalStorageRefSteps, ownerCountRef, EvalResult.bind, bind, pure]
  · rfl
  · rfl
  · rfl
  · exact .inl ⟨_, rfl⟩
  · exact storageLocStore_threaded hex (storageLocStore_uint256 s ⟨3⟩ value)

theorem safeAssignOwnerCountOn (evm : EVM.State) (locals : Store) (value : UInt256)
    (hb : locals["ownerCount"]? = none) :
    assignStorageRef? config { contract := contract, locals := locals } evm .storage ownerCountRef
      (.int (Int.ofNat value.toNat)) = .ok ({ contract := contract, locals := locals },
        evm.setStorage (evm.storage.store ⟨3⟩ value)) := by
  apply assignStorageRef_storage_scalar_value (er := { base := "ownerCount" })
    (loc := uint256Loc ⟨3⟩)
  · exact hb
  · simp [evalStorageRef, evalStorageRefSteps, ownerCountRef, EvalResult.bind, bind, pure]
  · rfl
  · rfl
  · rfl
  · exact .inl ⟨_, rfl⟩
  · exact storageLocStore_plain (storageLocStore_uint256 evm.storage ⟨3⟩ value)

theorem safeEvalStoredThreshold (evm : EVM.State) {s : SlotMap} (hs : evm.storage = s)
    (locals : Store)
    (hb : locals["threshold"]? = none) :
    evalExpr? config { contract := contract, locals := locals } evm (.storage thresholdRef) =
      .ok (.int (Int.ofNat (storedThreshold s).toNat)) := by
  apply evalExpr_storage_scalar_value (er := { base := "threshold" }) (loc := uint256Loc ⟨4⟩)
  · exact hb
  · simp [evalStorageRef, evalStorageRefSteps, thresholdRef, EvalResult.bind, bind, pure]
  · rfl
  · rfl
  · rfl
  · rw [hs]
    exact storageLocLoad_uint256 s ⟨4⟩

theorem safeEvalOwnerSentinel (evm : EVM.State) (locals : Store) :
    evalExpr? config { contract := contract, locals := locals } evm sentinelAddr =
      .ok (.address (AccountAddress.ofNat (⟨1⟩ : UInt256).toNat)) := by
  simp [sentinelAddr, addrSt, evalExpr?, castValue?, EvalResult.bind, EvalResult.ofOption,
    bind, pure]
  rfl

end Benchmarks.Safe.V1_0227664
