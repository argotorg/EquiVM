import Benchmarks.Dss.Clipper.Rely

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
open Benchmarks.Dss.Clipper.Immutables

namespace Benchmarks.Dss.Clipper

/-!
Shared source-side facts for Clipper's `auth` and `lockPrefix` guards.

These are local library candidates for the repeated mutating-function pattern; they are
parameterized by `locals` so ABI-specific files do not need near-identical copies.
-/

-- LIBRARY CANDIDATE: generic storage-ref evaluation for `wards[msg.sender]` auth guards.
theorem evalStorageRef_clipperAuth (v : ClipperImmutables) (evm : EVM.State)
    (I : ExecutionEnv) (locals : Store) (hsrc : evm.executionEnv.source = I.source) :
    evalStorageRef config { contract := contract, locals := locals, immutables := immStore v } evm
      (wardsRef sender) = .ok (clipperRelyAuthEvaledRef I) := by
  simp [evalStorageRef, evalStorageRefStep, wardsRef, sender, envValue,
    clipperRelyAuthEvaledRef, clipperRelyAuthKey, hsrc, valueToKey?, EvalResult.bind,
    EvalResult.ofOption, bind, pure, evalExpr?]

-- LIBRARY CANDIDATE: generic source evaluation of a true `wards[msg.sender] == 1` auth guard.
theorem evalExpr_clipperAuth_true (v : ClipperImmutables) (evm : EVM.State)
    (I : ExecutionEnv) (locals : Store) (hsrc : evm.executionEnv.source = I.source)
    (hbase : locals.get? "wards" = none)
    (hload :
      evm.storage.load
        (clipperRelyAuthStorageSlot I) = ⟨1⟩) :
    evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evm
      (.binary .eq (.storage (wardsRef sender)) (.intLit 1)) = .ok (.bool true) := by
  have hstorage :
      evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evm
        (.storage (wardsRef sender)) = .ok (.int 1) := by
    rw [evalExpr_storage_scalar_value (hbackend := rfl)
      (cfg := config)
      (stele := { contract := contract, locals := locals, immutables := immStore v })
      (slot := wardsRef sender)
      (er := clipperRelyAuthEvaledRef I)
      (t := .int uint256Int)
      (loc := wordLoc (clipperRelyAuthStorageSlot I))
      (value := .int 1)
      (hbase := hbase)
      (her := evalStorageRef_clipperAuth v evm I locals hsrc)
      (hty := by simp [storageTypeAt?, storageTypeStep?, contract, storageDecls, uint256St])
      (hloc := by rfl)
      (hload := by
        simpa [hload] using storageLocLoad_uint256 evm.storage
          (clipperRelyAuthStorageSlot I))]
  simp only [evalExpr?, hstorage, EvalResult.bind, bind, pure]
  rfl

-- LIBRARY CANDIDATE: generic source evaluation of a false `wards[msg.sender] == 1` auth guard.
theorem evalExpr_clipperAuth_false (v : ClipperImmutables) (evm : EVM.State)
    (I : ExecutionEnv) (locals : Store) (hsrc : evm.executionEnv.source = I.source)
    (hbase : locals.get? "wards" = none)
    (hload :
      evm.storage.load
        (clipperRelyAuthStorageSlot I) ≠ ⟨1⟩) :
    evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evm
      (.binary .eq (.storage (wardsRef sender)) (.intLit 1)) = .ok (.bool false) := by
  have hstorage :
      evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evm
        (.storage (wardsRef sender)) =
          .ok (.int (Int.ofNat
            (evm.storage.load
              (clipperRelyAuthStorageSlot I)).toNat)) := by
    exact evalExpr_storage_scalar_value (hbackend := rfl)
      (cfg := config)
      (stele := { contract := contract, locals := locals, immutables := immStore v })
      (slot := wardsRef sender)
      (er := clipperRelyAuthEvaledRef I)
      (t := .int uint256Int)
      (loc := wordLoc (clipperRelyAuthStorageSlot I))
      (hbase := hbase)
      (her := evalStorageRef_clipperAuth v evm I locals hsrc)
      (hty := by simp [storageTypeAt?, storageTypeStep?, contract, storageDecls, uint256St])
      (hloc := by rfl)
      (hload := by
        exact storageLocLoad_uint256 evm.storage (clipperRelyAuthStorageSlot I))
  have hne :
      Value.int (Int.ofNat
          (evm.storage.load
            (clipperRelyAuthStorageSlot I)).toNat) ≠ Value.int 1 := by
    intro hbad
    rw [Value.int.injEq] at hbad
    apply hload
    exact uInt256_toNat_eq_one (Int.ofNat.inj hbad)
  have hbeq :
      (Value.int (Int.ofNat
          (evm.storage.load
            (clipperRelyAuthStorageSlot I)).toNat) == Value.int 1) = false := by
    exact beq_eq_false_iff_ne.mpr hne
  simp only [evalExpr?, hstorage, EvalResult.bind, bind, pure]
  change evalBinaryOp? BinaryOp.eq
      (Value.int (Int.ofNat
        (evm.storage.load
          (clipperRelyAuthStorageSlot I)).toNat))
      (Value.int 1) = .ok (.bool false)
  simp only [evalBinaryOp?]
  rw [hbeq]

-- LIBRARY CANDIDATE: generic storage-ref evaluation for the `locked` guard slot.
theorem evalStorageRef_clipperLocked (v : ClipperImmutables) (evm : EVM.State)
    (locals : Store) :
    evalStorageRef config { contract := contract, locals := locals, immutables := immStore v } evm
      lockedRef = .ok { base := "locked", steps := [] } := by
  simp [lockedRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind]

-- LIBRARY CANDIDATE: generic source evaluation of a true `locked == 0` guard.
theorem evalExpr_clipperLocked_zero_true (v : ClipperImmutables) (evm : EVM.State)
    (locals : Store) (hbase : locals.get? "locked" = none)
    (hload : evm.storage.load ⟨13⟩ = ⟨0⟩) :
    evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evm
      (.binary .eq (.storage lockedRef) (.intLit 0)) = .ok (.bool true) := by
  have hstorage :
      evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evm
        (.storage lockedRef) = .ok (.int 0) := by
    rw [evalExpr_storage_scalar_value (hbackend := rfl)
      (cfg := config)
      (stele := { contract := contract, locals := locals, immutables := immStore v })
      (slot := lockedRef)
      (er := { base := "locked", steps := [] })
      (t := .int uint256Int)
      (loc := wordLoc ⟨13⟩)
      (value := .int 0)
      (hbase := hbase)
      (her := evalStorageRef_clipperLocked v evm locals)
      (hty := by simp [storageTypeAt?, contract, storageDecls, uint256St])
      (hloc := by rfl)
      (hload := by simpa [hload] using storageLocLoad_uint256 evm.storage ⟨13⟩)]
  simp only [evalExpr?, hstorage, EvalResult.bind, bind, pure]
  rfl

-- LIBRARY CANDIDATE: generic source evaluation of a false `locked == 0` guard.
theorem evalExpr_clipperLocked_zero_false (v : ClipperImmutables) (evm : EVM.State)
    (locals : Store) (hbase : locals.get? "locked" = none)
    (hload : evm.storage.load ⟨13⟩ ≠ ⟨0⟩) :
    evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evm
      (.binary .eq (.storage lockedRef) (.intLit 0)) = .ok (.bool false) := by
  have hstorage :
      evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evm
        (.storage lockedRef) =
          .ok (.int (Int.ofNat
            (evm.storage.load ⟨13⟩).toNat)) := by
    exact evalExpr_storage_scalar_value (hbackend := rfl)
      (cfg := config)
      (stele := { contract := contract, locals := locals, immutables := immStore v })
      (slot := lockedRef)
      (er := { base := "locked", steps := [] })
      (t := .int uint256Int)
      (loc := wordLoc ⟨13⟩)
      (hbase := hbase)
      (her := evalStorageRef_clipperLocked v evm locals)
      (hty := by simp [storageTypeAt?, contract, storageDecls, uint256St])
      (hloc := by rfl)
      (hload := by exact storageLocLoad_uint256 evm.storage ⟨13⟩)
  have hne :
      Value.int (Int.ofNat
          (evm.storage.load ⟨13⟩).toNat) ≠
        Value.int 0 := by
    intro hbad
    rw [Value.int.injEq] at hbad
    apply hload
    exact uint256_toNat_eq_zero (Int.ofNat.inj hbad)
  have hbeq :
      (Value.int (Int.ofNat
          (evm.storage.load ⟨13⟩).toNat) ==
        Value.int 0) = false := by
    exact beq_eq_false_iff_ne.mpr hne
  simp only [evalExpr?, hstorage, EvalResult.bind, bind, pure]
  change evalBinaryOp? BinaryOp.eq
      (Value.int (Int.ofNat
        (evm.storage.load ⟨13⟩).toNat))
      (Value.int 0) = .ok (.bool false)
  simp only [evalBinaryOp?]
  rw [hbeq]

-- LIBRARY CANDIDATE: generic source assignment for `locked := value` on a threaded state.
theorem assign_clipperLocked (v : ClipperImmutables) {evm₀ : EVM.State}
    (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (locals : Store) (hbase : locals.get? "locked" = none) (value : UInt256) :
    assignStorageRef? config { contract := contract, locals := locals, immutables := immStore v }
      (evm₀.setStorage s) .storage lockedRef (.int (Int.ofNat value.toNat)) =
        .ok ({ contract := contract, locals := locals, immutables := immStore v },
          evm₀.setStorage (s.store ⟨13⟩ value)) := by
  apply assignStorageRef_storage_scalar (hbackend := rfl)
      (ty := uint256St)
      (loc := wordLoc ⟨13⟩) (hleaf := by first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
      (hbase := hbase)
      (her := evalStorageRef_clipperLocked v _ locals)
      (hty := by simp [storageTypeAt?, contract, storageDecls, uint256St])
      (hloc := by rfl)
  exact storageLocStore_threaded hex (storageLocStore_uint256 s ⟨13⟩ value)

-- LIBRARY CANDIDATE: generic source assignment for `locked := value` on a state that is not
-- threaded from the entry state (e.g. one returned by an external call).
theorem assign_clipperLockedPlain (v : ClipperImmutables) (evm : EVM.State)
    (locals : Store) (hbase : locals.get? "locked" = none) (value : UInt256) :
    assignStorageRef? config { contract := contract, locals := locals, immutables := immStore v } evm
      .storage lockedRef (.int (Int.ofNat value.toNat)) =
        .ok ({ contract := contract, locals := locals, immutables := immStore v },
          evm.setStorage (evm.storage.store ⟨13⟩ value)) := by
  apply assignStorageRef_storage_scalar (hbackend := rfl)
      (ty := uint256St)
      (loc := wordLoc ⟨13⟩) (hleaf := by first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
      (hbase := hbase)
      (her := evalStorageRef_clipperLocked v _ locals)
      (hty := by simp [storageTypeAt?, contract, storageDecls, uint256St])
      (hloc := by rfl)
  exact storageLocStore_plain (storageLocStore_uint256 evm.storage ⟨13⟩ value)

end Benchmarks.Dss.Clipper
