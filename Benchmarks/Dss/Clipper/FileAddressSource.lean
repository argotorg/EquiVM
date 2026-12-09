import Benchmarks.Dss.Clipper.FileAddressBase

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
open Benchmarks.Dss.Clipper.Immutables

namespace Benchmarks.Dss.Clipper

set_option linter.unusedTactic false

section Stele

variable {evm₀ : EVM.State}

theorem clipperFileAddressAuthSourceReverts (v : ClipperImmutables) (hex : CodeOwnerExists evm₀) (s : SlotMap) {I : ExecutionEnv}
    (henv : evm₀.executionEnv = I) (hwv : I.weiValue = ⟨0⟩)
    (hauth : s.load (clipperRelyAuthStorageSlot I) ≠ ⟨1⟩) :
    let locals := clipperFileAddressLocals I
    let evm0 := evm₀.setStorage s
    ExecTransitionBody config contract evm0 locals fileAddressTransition.body
      .reverted (immStore v) := by
  intro locals evm0
  have hauthEval :
      evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evm0
        (.binary .eq (.storage (wardsRef sender)) (.intLit 1)) = .ok (.bool false) := by
    exact evalExpr_clipperFileAddress_auth_false v hex s I (by rw [henv]) hauth
  have hblock :
      ExecBlock config { contract := contract, locals := locals, immutables := immStore v } evm0
        fileAddressTransition.body .reverted := by
    simpa [fileAddressTransition, nonpayable, auth, lockPrefix] using
      nonpayableSecondRequireReverts
        (cfg := config)
        (stele := { contract := contract, locals := locals, immutables := immStore v })
        (evm := evm0)
        (guard := .binary .eq (.storage (wardsRef sender)) (.intLit 1))
        (rest := lockPrefix ++
          [.ite (.binary .eq (.var "what") spotterParamLit)
            [.assign .storage spotterRef (.var "data")]
            [.ite (.binary .eq (.var "what") dogParamLit)
              [.assign .storage dogRef (.var "data")]
              [.ite (.binary .eq (.var "what") vowParamLit)
                [.assign .storage vowRef (.var "data")]
                [.ite (.binary .eq (.var "what") calcParamLit)
                  [.assign .storage calcRef (.var "data")]
                  [.require (.boolLit false)]]]],
            .assign .storage lockedRef (.intLit 0)])
        (by simpa [evm0, henv] using hwv)
        hauthEval
  simpa [ExecTransitionBody, locals, evm0] using ExecFuncBody.execBlockRevert hblock

theorem clipperFileAddressLockedSourceReverts (v : ClipperImmutables) (hex : CodeOwnerExists evm₀) (s : SlotMap) {I : ExecutionEnv}
    (henv : evm₀.executionEnv = I) (hwv : I.weiValue = ⟨0⟩)
    (hauth : s.load (clipperRelyAuthStorageSlot I) = ⟨1⟩)
    (hlocked : s.load ⟨13⟩ ≠ ⟨0⟩) :
    let locals := clipperFileAddressLocals I
    let evm0 := evm₀.setStorage s
    ExecTransitionBody config contract evm0 locals fileAddressTransition.body
      .reverted (immStore v) := by
  intro locals evm0
  have hauthEval :
      evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evm0
        (.binary .eq (.storage (wardsRef sender)) (.intLit 1)) = .ok (.bool true) := by
    exact evalExpr_clipperFileAddress_auth_true v hex s I (by rw [henv]) hauth
  have hlockedEval :
      evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evm0
        (.binary .eq (.storage lockedRef) (.intLit 0)) = .ok (.bool false) := by
    exact evalExpr_clipperFileAddress_locked_zero_false v hex s I hlocked
  have hblock :
      ExecBlock config { contract := contract, locals := locals, immutables := immStore v } evm0
        fileAddressTransition.body .reverted := by
    refine ExecBlock.consNormal (ExecStmt.requireTrue ?_) ?_
    · exact evalCallvalueEq_true (by simpa [evm0, henv] using hwv)
    refine ExecBlock.consNormal (ExecStmt.requireTrue hauthEval) ?_
    exact ExecBlock.consRevert (ExecStmt.requireFalse hlockedEval)
  simpa [ExecTransitionBody, locals, evm0] using ExecFuncBody.execBlockRevert hblock

set_option maxHeartbeats 1000000 in
theorem clipperFileAddressSpotterSourceBodySplit (v : ClipperImmutables) (hex : CodeOwnerExists evm₀) (s : SlotMap) {I : ExecutionEnv}
    (henv : evm₀.executionEnv = I) (hwv : I.weiValue = ⟨0⟩)
    (hauth : s.load (clipperRelyAuthStorageSlot I) = ⟨1⟩)
    (hlocked : s.load ⟨13⟩ = ⟨0⟩) :
    let locals := clipperFileAddressLocals I
    let evm0 := evm₀.setStorage s
    let evm2 := evm₀.setStorage (clipperFileAddressSlots s ⟨3⟩ (clipperFileAddressDataMaskedWord I))
    (I.perm = true → clipperFileAddressWhat I = clipperFileAddressSpotterBytes →
    ExecTransitionBody config contract evm0 locals fileAddressTransition.body
      (.returned { contract := contract, locals := locals, immutables := immStore v } evm2 none) (immStore v)) ∧
    (I.perm = false →
      ExecTransitionBody config contract evm0 locals
        fileAddressTransition.body .staticViolation (immStore v)) := by
  intro locals evm0 evm2
  let evmLock := evm₀.setStorage (clipperFileAddressLockedSlots s)
  let evmStore := evm₀.setStorage
    ((clipperFileAddressLockedSlots s).store ⟨3⟩
      (setAddressOffset0Word ((clipperFileAddressLockedSlots s).load ⟨3⟩)
        (clipperFileAddressDataMaskedWord I)))
  have hauthEval :
      evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evm0
        (.binary .eq (.storage (wardsRef sender)) (.intLit 1)) = .ok (.bool true) := by
    exact evalExpr_clipperFileAddress_auth_true v hex s I (by rw [henv]) hauth
  have hlockedEval :
      evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evm0
        (.binary .eq (.storage lockedRef) (.intLit 0)) = .ok (.bool true) := by
    exact evalExpr_clipperFileAddress_locked_zero_true v hex s I hlocked
  have hlockRhs :
      evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evm0 (.intLit 1) =
        .ok (.int 1) := by
    simp [evalExpr?, pure]
  have hlockAssign :
      assignStorageRef? config { contract := contract, locals := locals, immutables := immStore v } evm0
        .storage lockedRef (.int 1) =
          .ok ({ contract := contract, locals := locals, immutables := immStore v }, evmLock) := by
    exact assign_clipperFileAddress_locked v hex s I ⟨1⟩
  have hprefix {result : ExecResult}
      (hrest : ExecBlock config { contract := contract, locals := locals, immutables := immStore v } evm0
        (fileAddressTransition.body.drop 3) result) :
      ExecBlock config { contract := contract, locals := locals, immutables := immStore v } evm0
        fileAddressTransition.body result := by
    refine ExecBlock.consNormal (ExecStmt.requireTrue ?_) ?_
    · exact evalCallvalueEq_true (by simpa [evm0, henv] using hwv)
    refine ExecBlock.consNormal (ExecStmt.requireTrue hauthEval) ?_
    refine ExecBlock.consNormal (ExecStmt.requireTrue hlockedEval) ?_
    exact hrest
  constructor
  · intro hperm hwhat
    have hspotterCond :
        evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evmLock
          (.binary .eq (.var "what") spotterParamLit) = .ok (.bool true) := by
      simpa [spotterParamLit, clipperFileAddressSpotterBytes, locals] using
        evalExpr_clipperFileAddress_what_eq_true (v := v) (evm := evmLock) (I := I)
          (locals := locals) (bs := clipperFileAddressSpotterBytes)
          (by simpa [locals] using clipperFileAddressLocals_get_what I) hwhat
    have hdata :
        evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evmLock (.var "data") =
          .ok (.address (clipperFileAddressData I)) := by
      simpa [locals] using
        evalExpr_clipperFileAddress_data (v := v) (evm := evmLock) (I := I)
          (locals := locals) (by simp [locals])
    have hspotterAssign :
        assignStorageRef? config { contract := contract, locals := locals, immutables := immStore v } evmLock
          .storage spotterRef (.address (clipperFileAddressData I)) =
            .ok ({ contract := contract, locals := locals, immutables := immStore v }, evmStore) := by
      exact assign_clipperFileAddress_spotter v hex (clipperFileAddressLockedSlots s) I
    have hthen :
        ExecBlock config { contract := contract, locals := locals, immutables := immStore v } evmLock
          [.assign .storage spotterRef (.var "data")]
          (.ok { contract := contract, locals := locals, immutables := immStore v } evmStore) := by
      exact ExecBlock.consNormal (ExecStmt.assign (hperm := Or.inr (by simpa [evm0, evmLock, evmStore, henv] using hperm)) hdata hspotterAssign) ExecBlock.nil
    have hunlockRhs :
        evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evmStore (.intLit 0) =
          .ok (.int 0) := by
      simp [evalExpr?, pure]
    have hunlockAssign :
        assignStorageRef? config { contract := contract, locals := locals, immutables := immStore v } evmStore
          .storage lockedRef (.int 0) =
            .ok ({ contract := contract, locals := locals, immutables := immStore v }, evm2) := by
      exact assign_clipperFileAddress_locked v hex _ I ⟨0⟩
    have hrest :
        ExecBlock config { contract := contract, locals := locals, immutables := immStore v } evmLock
          [.ite (.binary .eq (.var "what") spotterParamLit)
            [.assign .storage spotterRef (.var "data")]
            [.ite (.binary .eq (.var "what") dogParamLit)
              [.assign .storage dogRef (.var "data")]
              [.ite (.binary .eq (.var "what") vowParamLit)
                [.assign .storage vowRef (.var "data")]
                [.ite (.binary .eq (.var "what") calcParamLit)
                  [.assign .storage calcRef (.var "data")]
                  [.require (.boolLit false)]]]],
            .assign .storage lockedRef (.intLit 0)]
          (.ok { contract := contract, locals := locals, immutables := immStore v } evm2) := by
      exact ExecBlock.consNormal (ExecStmt.iteTrue hspotterCond hthen)
        (ExecBlock.consNormal (ExecStmt.assign (hperm := Or.inr (by simpa [evm0, evmLock, evmStore, henv] using hperm)) hunlockRhs hunlockAssign) ExecBlock.nil)
    have hblock :
        ExecBlock config { contract := contract, locals := locals, immutables := immStore v } evm0
          fileAddressTransition.body (.ok { contract := contract, locals := locals, immutables := immStore v } evm2) := by
      apply hprefix
      exact ExecBlock.consNormal (ExecStmt.assign (hperm := Or.inr (by simpa [evm0, evmLock, evmStore, henv] using hperm)) hlockRhs hlockAssign) hrest
    simpa [ExecTransitionBody, locals, evm0, evm2] using ExecFuncBody.execBlockOK hblock
  · intro hperm
    exact ExecFuncBody.execBlockStatic (hprefix
      (ExecBlock.consStatic (ExecStmt.assignStatic hlockRhs hlockAssign
        (by simpa [evm0, henv] using hperm))))

theorem clipperFileAddressSpotterSourceBody (v : ClipperImmutables) (hex : CodeOwnerExists evm₀) (s : SlotMap) {I : ExecutionEnv}
    (henv : evm₀.executionEnv = I) (hwv : I.weiValue = ⟨0⟩)
    (hauth : s.load (clipperRelyAuthStorageSlot I) = ⟨1⟩)
    (hlocked : s.load ⟨13⟩ = ⟨0⟩)
    (hwhat : clipperFileAddressWhat I = clipperFileAddressSpotterBytes)
    (hperm : I.perm = true) :
    let locals := clipperFileAddressLocals I
    let evm0 := evm₀.setStorage s
    let evm2 := evm₀.setStorage (clipperFileAddressSlots s ⟨3⟩ (clipperFileAddressDataMaskedWord I))
    ExecTransitionBody config contract evm0 locals fileAddressTransition.body
      (.returned { contract := contract, locals := locals, immutables := immStore v } evm2 none) (immStore v) :=
  (clipperFileAddressSpotterSourceBodySplit v hex s henv hwv hauth hlocked).1 hperm hwhat

set_option maxHeartbeats 1000000 in
theorem clipperFileAddressDogSourceBody (v : ClipperImmutables) (hex : CodeOwnerExists evm₀) (s : SlotMap) {I : ExecutionEnv}
    (henv : evm₀.executionEnv = I) (hwv : I.weiValue = ⟨0⟩)
    (hauth : s.load (clipperRelyAuthStorageSlot I) = ⟨1⟩)
    (hlocked : s.load ⟨13⟩ = ⟨0⟩)
    (hnotSpotter : clipperFileAddressWhat I ≠ clipperFileAddressSpotterBytes)
    (hwhat : clipperFileAddressWhat I = clipperFileAddressDogBytes)
    (hperm : I.perm = true) :
    let locals := clipperFileAddressLocals I
    let evm0 := evm₀.setStorage s
    let evm2 := evm₀.setStorage (clipperFileAddressSlots s ⟨1⟩ (clipperFileAddressDataMaskedWord I))
    ExecTransitionBody config contract evm0 locals fileAddressTransition.body
      (.returned { contract := contract, locals := locals, immutables := immStore v } evm2 none) (immStore v) := by
  intro locals evm0 evm2
  let evmLock := evm₀.setStorage (clipperFileAddressLockedSlots s)
  let evmStore := evm₀.setStorage
    ((clipperFileAddressLockedSlots s).store ⟨1⟩
      (setAddressOffset0Word ((clipperFileAddressLockedSlots s).load ⟨1⟩)
        (clipperFileAddressDataMaskedWord I)))
  have hauthEval :
      evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evm0
        (.binary .eq (.storage (wardsRef sender)) (.intLit 1)) = .ok (.bool true) := by
    exact evalExpr_clipperFileAddress_auth_true v hex s I (by rw [henv]) hauth
  have hlockedEval :
      evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evm0
        (.binary .eq (.storage lockedRef) (.intLit 0)) = .ok (.bool true) := by
    exact evalExpr_clipperFileAddress_locked_zero_true v hex s I hlocked
  have hlockRhs :
      evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evm0 (.intLit 1) =
        .ok (.int 1) := by
    simp [evalExpr?, pure]
  have hlockAssign :
      assignStorageRef? config { contract := contract, locals := locals, immutables := immStore v } evm0
        .storage lockedRef (.int 1) =
          .ok ({ contract := contract, locals := locals, immutables := immStore v }, evmLock) := by
    exact assign_clipperFileAddress_locked v hex s I ⟨1⟩
  have hspotterCond :
      evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evmLock
        (.binary .eq (.var "what") spotterParamLit) = .ok (.bool false) := by
    simpa [spotterParamLit, clipperFileAddressSpotterBytes, locals] using
      evalExpr_clipperFileAddress_what_eq_false (v := v) (evm := evmLock) (I := I)
        (locals := locals) (bs := clipperFileAddressSpotterBytes)
        (by simpa [locals] using clipperFileAddressLocals_get_what I) hnotSpotter
  have hdogCond :
      evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evmLock
        (.binary .eq (.var "what") dogParamLit) = .ok (.bool true) := by
    simpa [dogParamLit, clipperFileAddressDogBytes, locals] using
      evalExpr_clipperFileAddress_what_eq_true (v := v) (evm := evmLock) (I := I)
        (locals := locals) (bs := clipperFileAddressDogBytes)
        (by simpa [locals] using clipperFileAddressLocals_get_what I) hwhat
  have hdata :
      evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evmLock (.var "data") =
        .ok (.address (clipperFileAddressData I)) := by
    simpa [locals] using
      evalExpr_clipperFileAddress_data (v := v) (evm := evmLock) (I := I)
        (locals := locals) (by simp [locals])
  have hdogAssign :
      assignStorageRef? config { contract := contract, locals := locals, immutables := immStore v } evmLock
        .storage dogRef (.address (clipperFileAddressData I)) =
          .ok ({ contract := contract, locals := locals, immutables := immStore v }, evmStore) := by
    exact assign_clipperFileAddress_dog v hex (clipperFileAddressLockedSlots s) I
  have hthen :
      ExecBlock config { contract := contract, locals := locals, immutables := immStore v } evmLock
        [.assign .storage dogRef (.var "data")]
        (.ok { contract := contract, locals := locals, immutables := immStore v } evmStore) := by
    exact ExecBlock.consNormal (ExecStmt.assign (hperm := Or.inr (by simpa [evm0, evmLock, evmStore, henv] using hperm)) hdata hdogAssign) ExecBlock.nil
  have hdogElse :
      ExecBlock config { contract := contract, locals := locals, immutables := immStore v } evmLock
        [.ite (.binary .eq (.var "what") dogParamLit)
          [.assign .storage dogRef (.var "data")]
          [.ite (.binary .eq (.var "what") vowParamLit)
            [.assign .storage vowRef (.var "data")]
            [.ite (.binary .eq (.var "what") calcParamLit)
              [.assign .storage calcRef (.var "data")]
              [.require (.boolLit false)]]]]
        (.ok { contract := contract, locals := locals, immutables := immStore v } evmStore) := by
    exact ExecBlock.consNormal (ExecStmt.iteTrue hdogCond hthen) ExecBlock.nil
  have hunlockRhs :
      evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evmStore (.intLit 0) =
        .ok (.int 0) := by
    simp [evalExpr?, pure]
  have hunlockAssign :
      assignStorageRef? config { contract := contract, locals := locals, immutables := immStore v } evmStore
        .storage lockedRef (.int 0) =
          .ok ({ contract := contract, locals := locals, immutables := immStore v }, evm2) := by
    exact assign_clipperFileAddress_locked v hex _ I ⟨0⟩
  have hrest :
      ExecBlock config { contract := contract, locals := locals, immutables := immStore v } evmLock
        [.ite (.binary .eq (.var "what") spotterParamLit)
          [.assign .storage spotterRef (.var "data")]
          [.ite (.binary .eq (.var "what") dogParamLit)
            [.assign .storage dogRef (.var "data")]
            [.ite (.binary .eq (.var "what") vowParamLit)
              [.assign .storage vowRef (.var "data")]
              [.ite (.binary .eq (.var "what") calcParamLit)
                [.assign .storage calcRef (.var "data")]
                [.require (.boolLit false)]]]],
          .assign .storage lockedRef (.intLit 0)]
        (.ok { contract := contract, locals := locals, immutables := immStore v } evm2) := by
    exact ExecBlock.consNormal (ExecStmt.iteFalse hspotterCond hdogElse)
      (ExecBlock.consNormal (ExecStmt.assign (hperm := Or.inr (by simpa [evm0, evmLock, evmStore, henv] using hperm)) hunlockRhs hunlockAssign) ExecBlock.nil)
  have hblock :
      ExecBlock config { contract := contract, locals := locals, immutables := immStore v } evm0
        fileAddressTransition.body (.ok { contract := contract, locals := locals, immutables := immStore v } evm2) := by
    refine ExecBlock.consNormal (ExecStmt.requireTrue ?_) ?_
    · exact evalCallvalueEq_true (by simpa [evm0, henv] using hwv)
    refine ExecBlock.consNormal (ExecStmt.requireTrue hauthEval) ?_
    refine ExecBlock.consNormal (ExecStmt.requireTrue hlockedEval) ?_
    exact ExecBlock.consNormal (ExecStmt.assign (hperm := Or.inr (by simpa [evm0, evmLock, evmStore, henv] using hperm)) hlockRhs hlockAssign) hrest
  simpa [ExecTransitionBody, locals, evm0, evm2] using ExecFuncBody.execBlockOK hblock

set_option maxHeartbeats 1000000 in
theorem clipperFileAddressVowSourceBody (v : ClipperImmutables) (hex : CodeOwnerExists evm₀) (s : SlotMap) {I : ExecutionEnv}
    (henv : evm₀.executionEnv = I) (hwv : I.weiValue = ⟨0⟩)
    (hauth : s.load (clipperRelyAuthStorageSlot I) = ⟨1⟩)
    (hlocked : s.load ⟨13⟩ = ⟨0⟩)
    (hnotSpotter : clipperFileAddressWhat I ≠ clipperFileAddressSpotterBytes)
    (hnotDog : clipperFileAddressWhat I ≠ clipperFileAddressDogBytes)
    (hwhat : clipperFileAddressWhat I = clipperFileAddressVowBytes)
    (hperm : I.perm = true) :
    let locals := clipperFileAddressLocals I
    let evm0 := evm₀.setStorage s
    let evm2 := evm₀.setStorage (clipperFileAddressSlots s ⟨2⟩ (clipperFileAddressDataMaskedWord I))
    ExecTransitionBody config contract evm0 locals fileAddressTransition.body
      (.returned { contract := contract, locals := locals, immutables := immStore v } evm2 none) (immStore v) := by
  intro locals evm0 evm2
  let evmLock := evm₀.setStorage (clipperFileAddressLockedSlots s)
  let evmStore := evm₀.setStorage
    ((clipperFileAddressLockedSlots s).store ⟨2⟩
      (setAddressOffset0Word ((clipperFileAddressLockedSlots s).load ⟨2⟩)
        (clipperFileAddressDataMaskedWord I)))
  have hauthEval :
      evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evm0
        (.binary .eq (.storage (wardsRef sender)) (.intLit 1)) = .ok (.bool true) := by
    exact evalExpr_clipperFileAddress_auth_true v hex s I (by rw [henv]) hauth
  have hlockedEval :
      evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evm0
        (.binary .eq (.storage lockedRef) (.intLit 0)) = .ok (.bool true) := by
    exact evalExpr_clipperFileAddress_locked_zero_true v hex s I hlocked
  have hlockRhs :
      evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evm0 (.intLit 1) =
        .ok (.int 1) := by
    simp [evalExpr?, pure]
  have hlockAssign :
      assignStorageRef? config { contract := contract, locals := locals, immutables := immStore v } evm0
        .storage lockedRef (.int 1) =
          .ok ({ contract := contract, locals := locals, immutables := immStore v }, evmLock) := by
    exact assign_clipperFileAddress_locked v hex s I ⟨1⟩
  have hspotterCond :
      evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evmLock
        (.binary .eq (.var "what") spotterParamLit) = .ok (.bool false) := by
    simpa [spotterParamLit, clipperFileAddressSpotterBytes, locals] using
      evalExpr_clipperFileAddress_what_eq_false (v := v) (evm := evmLock) (I := I)
        (locals := locals) (bs := clipperFileAddressSpotterBytes)
        (by simpa [locals] using clipperFileAddressLocals_get_what I) hnotSpotter
  have hdogCond :
      evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evmLock
        (.binary .eq (.var "what") dogParamLit) = .ok (.bool false) := by
    simpa [dogParamLit, clipperFileAddressDogBytes, locals] using
      evalExpr_clipperFileAddress_what_eq_false (v := v) (evm := evmLock) (I := I)
        (locals := locals) (bs := clipperFileAddressDogBytes)
        (by simpa [locals] using clipperFileAddressLocals_get_what I) hnotDog
  have hvowCond :
      evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evmLock
        (.binary .eq (.var "what") vowParamLit) = .ok (.bool true) := by
    simpa [vowParamLit, clipperFileAddressVowBytes, locals] using
      evalExpr_clipperFileAddress_what_eq_true (v := v) (evm := evmLock) (I := I)
        (locals := locals) (bs := clipperFileAddressVowBytes)
        (by simpa [locals] using clipperFileAddressLocals_get_what I) hwhat
  have hdata :
      evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evmLock (.var "data") =
        .ok (.address (clipperFileAddressData I)) := by
    simpa [locals] using
      evalExpr_clipperFileAddress_data (v := v) (evm := evmLock) (I := I)
        (locals := locals) (by simp [locals])
  have hvowAssign :
      assignStorageRef? config { contract := contract, locals := locals, immutables := immStore v } evmLock
        .storage vowRef (.address (clipperFileAddressData I)) =
          .ok ({ contract := contract, locals := locals, immutables := immStore v }, evmStore) := by
    exact assign_clipperFileAddress_vow v hex (clipperFileAddressLockedSlots s) I
  have hthen :
      ExecBlock config { contract := contract, locals := locals, immutables := immStore v } evmLock
        [.assign .storage vowRef (.var "data")]
        (.ok { contract := contract, locals := locals, immutables := immStore v } evmStore) := by
    exact ExecBlock.consNormal (ExecStmt.assign (hperm := Or.inr (by simpa [evm0, evmLock, evmStore, henv] using hperm)) hdata hvowAssign) ExecBlock.nil
  have hvowElse :
      ExecBlock config { contract := contract, locals := locals, immutables := immStore v } evmLock
        [.ite (.binary .eq (.var "what") vowParamLit)
          [.assign .storage vowRef (.var "data")]
          [.ite (.binary .eq (.var "what") calcParamLit)
            [.assign .storage calcRef (.var "data")]
            [.require (.boolLit false)]]]
        (.ok { contract := contract, locals := locals, immutables := immStore v } evmStore) := by
    exact ExecBlock.consNormal (ExecStmt.iteTrue hvowCond hthen) ExecBlock.nil
  have hdogElse :
      ExecBlock config { contract := contract, locals := locals, immutables := immStore v } evmLock
        [.ite (.binary .eq (.var "what") dogParamLit)
          [.assign .storage dogRef (.var "data")]
          [.ite (.binary .eq (.var "what") vowParamLit)
            [.assign .storage vowRef (.var "data")]
            [.ite (.binary .eq (.var "what") calcParamLit)
              [.assign .storage calcRef (.var "data")]
              [.require (.boolLit false)]]]]
        (.ok { contract := contract, locals := locals, immutables := immStore v } evmStore) := by
    exact ExecBlock.consNormal (ExecStmt.iteFalse hdogCond hvowElse) ExecBlock.nil
  have hunlockRhs :
      evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evmStore (.intLit 0) =
        .ok (.int 0) := by
    simp [evalExpr?, pure]
  have hunlockAssign :
      assignStorageRef? config { contract := contract, locals := locals, immutables := immStore v } evmStore
        .storage lockedRef (.int 0) =
          .ok ({ contract := contract, locals := locals, immutables := immStore v }, evm2) := by
    exact assign_clipperFileAddress_locked v hex _ I ⟨0⟩
  have hrest :
      ExecBlock config { contract := contract, locals := locals, immutables := immStore v } evmLock
        [.ite (.binary .eq (.var "what") spotterParamLit)
          [.assign .storage spotterRef (.var "data")]
          [.ite (.binary .eq (.var "what") dogParamLit)
            [.assign .storage dogRef (.var "data")]
            [.ite (.binary .eq (.var "what") vowParamLit)
              [.assign .storage vowRef (.var "data")]
              [.ite (.binary .eq (.var "what") calcParamLit)
                [.assign .storage calcRef (.var "data")]
                [.require (.boolLit false)]]]],
          .assign .storage lockedRef (.intLit 0)]
        (.ok { contract := contract, locals := locals, immutables := immStore v } evm2) := by
    exact ExecBlock.consNormal (ExecStmt.iteFalse hspotterCond hdogElse)
      (ExecBlock.consNormal (ExecStmt.assign (hperm := Or.inr (by simpa [evm0, evmLock, evmStore, henv] using hperm)) hunlockRhs hunlockAssign) ExecBlock.nil)
  have hblock :
      ExecBlock config { contract := contract, locals := locals, immutables := immStore v } evm0
        fileAddressTransition.body (.ok { contract := contract, locals := locals, immutables := immStore v } evm2) := by
    refine ExecBlock.consNormal (ExecStmt.requireTrue ?_) ?_
    · exact evalCallvalueEq_true (by simpa [evm0, henv] using hwv)
    refine ExecBlock.consNormal (ExecStmt.requireTrue hauthEval) ?_
    refine ExecBlock.consNormal (ExecStmt.requireTrue hlockedEval) ?_
    exact ExecBlock.consNormal (ExecStmt.assign (hperm := Or.inr (by simpa [evm0, evmLock, evmStore, henv] using hperm)) hlockRhs hlockAssign) hrest
  simpa [ExecTransitionBody, locals, evm0, evm2] using ExecFuncBody.execBlockOK hblock

set_option maxHeartbeats 1000000 in
theorem clipperFileAddressCalcSourceBody (v : ClipperImmutables) (hex : CodeOwnerExists evm₀) (s : SlotMap) {I : ExecutionEnv}
    (henv : evm₀.executionEnv = I) (hwv : I.weiValue = ⟨0⟩)
    (hauth : s.load (clipperRelyAuthStorageSlot I) = ⟨1⟩)
    (hlocked : s.load ⟨13⟩ = ⟨0⟩)
    (hnotSpotter : clipperFileAddressWhat I ≠ clipperFileAddressSpotterBytes)
    (hnotDog : clipperFileAddressWhat I ≠ clipperFileAddressDogBytes)
    (hnotVow : clipperFileAddressWhat I ≠ clipperFileAddressVowBytes)
    (hwhat : clipperFileAddressWhat I = clipperFileAddressCalcBytes)
    (hperm : I.perm = true) :
    let locals := clipperFileAddressLocals I
    let evm0 := evm₀.setStorage s
    let evm2 := evm₀.setStorage (clipperFileAddressSlots s ⟨4⟩ (clipperFileAddressDataMaskedWord I))
    ExecTransitionBody config contract evm0 locals fileAddressTransition.body
      (.returned { contract := contract, locals := locals, immutables := immStore v } evm2 none) (immStore v) := by
  intro locals evm0 evm2
  let evmLock := evm₀.setStorage (clipperFileAddressLockedSlots s)
  let evmStore := evm₀.setStorage
    ((clipperFileAddressLockedSlots s).store ⟨4⟩
      (setAddressOffset0Word ((clipperFileAddressLockedSlots s).load ⟨4⟩)
        (clipperFileAddressDataMaskedWord I)))
  have hauthEval :
      evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evm0
        (.binary .eq (.storage (wardsRef sender)) (.intLit 1)) = .ok (.bool true) := by
    exact evalExpr_clipperFileAddress_auth_true v hex s I (by rw [henv]) hauth
  have hlockedEval :
      evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evm0
        (.binary .eq (.storage lockedRef) (.intLit 0)) = .ok (.bool true) := by
    exact evalExpr_clipperFileAddress_locked_zero_true v hex s I hlocked
  have hlockRhs :
      evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evm0 (.intLit 1) =
        .ok (.int 1) := by
    simp [evalExpr?, pure]
  have hlockAssign :
      assignStorageRef? config { contract := contract, locals := locals, immutables := immStore v } evm0
        .storage lockedRef (.int 1) =
          .ok ({ contract := contract, locals := locals, immutables := immStore v }, evmLock) := by
    exact assign_clipperFileAddress_locked v hex s I ⟨1⟩
  have hspotterCond :
      evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evmLock
        (.binary .eq (.var "what") spotterParamLit) = .ok (.bool false) := by
    simpa [spotterParamLit, clipperFileAddressSpotterBytes, locals] using
      evalExpr_clipperFileAddress_what_eq_false (v := v) (evm := evmLock) (I := I)
        (locals := locals) (bs := clipperFileAddressSpotterBytes)
        (by simpa [locals] using clipperFileAddressLocals_get_what I) hnotSpotter
  have hdogCond :
      evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evmLock
        (.binary .eq (.var "what") dogParamLit) = .ok (.bool false) := by
    simpa [dogParamLit, clipperFileAddressDogBytes, locals] using
      evalExpr_clipperFileAddress_what_eq_false (v := v) (evm := evmLock) (I := I)
        (locals := locals) (bs := clipperFileAddressDogBytes)
        (by simpa [locals] using clipperFileAddressLocals_get_what I) hnotDog
  have hvowCond :
      evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evmLock
        (.binary .eq (.var "what") vowParamLit) = .ok (.bool false) := by
    simpa [vowParamLit, clipperFileAddressVowBytes, locals] using
      evalExpr_clipperFileAddress_what_eq_false (v := v) (evm := evmLock) (I := I)
        (locals := locals) (bs := clipperFileAddressVowBytes)
        (by simpa [locals] using clipperFileAddressLocals_get_what I) hnotVow
  have hcalcCond :
      evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evmLock
        (.binary .eq (.var "what") calcParamLit) = .ok (.bool true) := by
    simpa [calcParamLit, clipperFileAddressCalcBytes, locals] using
      evalExpr_clipperFileAddress_what_eq_true (v := v) (evm := evmLock) (I := I)
        (locals := locals) (bs := clipperFileAddressCalcBytes)
        (by simpa [locals] using clipperFileAddressLocals_get_what I) hwhat
  have hdata :
      evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evmLock (.var "data") =
        .ok (.address (clipperFileAddressData I)) := by
    simpa [locals] using
      evalExpr_clipperFileAddress_data (v := v) (evm := evmLock) (I := I)
        (locals := locals) (by simp [locals])
  have hcalcAssign :
      assignStorageRef? config { contract := contract, locals := locals, immutables := immStore v } evmLock
        .storage calcRef (.address (clipperFileAddressData I)) =
          .ok ({ contract := contract, locals := locals, immutables := immStore v }, evmStore) := by
    exact assign_clipperFileAddress_calc v hex (clipperFileAddressLockedSlots s) I
  have hthen :
      ExecBlock config { contract := contract, locals := locals, immutables := immStore v } evmLock
        [.assign .storage calcRef (.var "data")]
        (.ok { contract := contract, locals := locals, immutables := immStore v } evmStore) := by
    exact ExecBlock.consNormal (ExecStmt.assign (hperm := Or.inr (by simpa [evm0, evmLock, evmStore, henv] using hperm)) hdata hcalcAssign) ExecBlock.nil
  have hcalcElse :
      ExecBlock config { contract := contract, locals := locals, immutables := immStore v } evmLock
        [.ite (.binary .eq (.var "what") calcParamLit)
          [.assign .storage calcRef (.var "data")]
          [.require (.boolLit false)]]
        (.ok { contract := contract, locals := locals, immutables := immStore v } evmStore) := by
    exact ExecBlock.consNormal (ExecStmt.iteTrue hcalcCond hthen) ExecBlock.nil
  have hvowElse :
      ExecBlock config { contract := contract, locals := locals, immutables := immStore v } evmLock
        [.ite (.binary .eq (.var "what") vowParamLit)
          [.assign .storage vowRef (.var "data")]
          [.ite (.binary .eq (.var "what") calcParamLit)
            [.assign .storage calcRef (.var "data")]
            [.require (.boolLit false)]]]
        (.ok { contract := contract, locals := locals, immutables := immStore v } evmStore) := by
    exact ExecBlock.consNormal (ExecStmt.iteFalse hvowCond hcalcElse) ExecBlock.nil
  have hdogElse :
      ExecBlock config { contract := contract, locals := locals, immutables := immStore v } evmLock
        [.ite (.binary .eq (.var "what") dogParamLit)
          [.assign .storage dogRef (.var "data")]
          [.ite (.binary .eq (.var "what") vowParamLit)
            [.assign .storage vowRef (.var "data")]
            [.ite (.binary .eq (.var "what") calcParamLit)
              [.assign .storage calcRef (.var "data")]
              [.require (.boolLit false)]]]]
        (.ok { contract := contract, locals := locals, immutables := immStore v } evmStore) := by
    exact ExecBlock.consNormal (ExecStmt.iteFalse hdogCond hvowElse) ExecBlock.nil
  have hunlockRhs :
      evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evmStore (.intLit 0) =
        .ok (.int 0) := by
    simp [evalExpr?, pure]
  have hunlockAssign :
      assignStorageRef? config { contract := contract, locals := locals, immutables := immStore v } evmStore
        .storage lockedRef (.int 0) =
          .ok ({ contract := contract, locals := locals, immutables := immStore v }, evm2) := by
    exact assign_clipperFileAddress_locked v hex _ I ⟨0⟩
  have hrest :
      ExecBlock config { contract := contract, locals := locals, immutables := immStore v } evmLock
        [.ite (.binary .eq (.var "what") spotterParamLit)
          [.assign .storage spotterRef (.var "data")]
          [.ite (.binary .eq (.var "what") dogParamLit)
            [.assign .storage dogRef (.var "data")]
            [.ite (.binary .eq (.var "what") vowParamLit)
              [.assign .storage vowRef (.var "data")]
              [.ite (.binary .eq (.var "what") calcParamLit)
                [.assign .storage calcRef (.var "data")]
                [.require (.boolLit false)]]]],
          .assign .storage lockedRef (.intLit 0)]
        (.ok { contract := contract, locals := locals, immutables := immStore v } evm2) := by
    exact ExecBlock.consNormal (ExecStmt.iteFalse hspotterCond hdogElse)
      (ExecBlock.consNormal (ExecStmt.assign (hperm := Or.inr (by simpa [evm0, evmLock, evmStore, henv] using hperm)) hunlockRhs hunlockAssign) ExecBlock.nil)
  have hblock :
      ExecBlock config { contract := contract, locals := locals, immutables := immStore v } evm0
        fileAddressTransition.body (.ok { contract := contract, locals := locals, immutables := immStore v } evm2) := by
    refine ExecBlock.consNormal (ExecStmt.requireTrue ?_) ?_
    · exact evalCallvalueEq_true (by simpa [evm0, henv] using hwv)
    refine ExecBlock.consNormal (ExecStmt.requireTrue hauthEval) ?_
    refine ExecBlock.consNormal (ExecStmt.requireTrue hlockedEval) ?_
    exact ExecBlock.consNormal (ExecStmt.assign (hperm := Or.inr (by simpa [evm0, evmLock, evmStore, henv] using hperm)) hlockRhs hlockAssign) hrest
  simpa [ExecTransitionBody, locals, evm0, evm2] using ExecFuncBody.execBlockOK hblock

set_option maxHeartbeats 1000000 in
theorem clipperFileAddressUnrecognizedSourceBody (v : ClipperImmutables) (hex : CodeOwnerExists evm₀) (s : SlotMap) {I : ExecutionEnv}
    (henv : evm₀.executionEnv = I) (hwv : I.weiValue = ⟨0⟩)
    (hauth : s.load (clipperRelyAuthStorageSlot I) = ⟨1⟩)
    (hlocked : s.load ⟨13⟩ = ⟨0⟩)
    (hnotSpotter : clipperFileAddressWhat I ≠ clipperFileAddressSpotterBytes)
    (hnotDog : clipperFileAddressWhat I ≠ clipperFileAddressDogBytes)
    (hnotVow : clipperFileAddressWhat I ≠ clipperFileAddressVowBytes)
    (hnotCalc : clipperFileAddressWhat I ≠ clipperFileAddressCalcBytes)
    (hperm : I.perm = true) :
    let locals := clipperFileAddressLocals I
    let evm0 := evm₀.setStorage s
    ExecTransitionBody config contract evm0 locals fileAddressTransition.body
      .reverted (immStore v) := by
  intro locals evm0
  let evmLock := evm₀.setStorage (clipperFileAddressLockedSlots s)
  have hauthEval :
      evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evm0
        (.binary .eq (.storage (wardsRef sender)) (.intLit 1)) = .ok (.bool true) := by
    exact evalExpr_clipperFileAddress_auth_true v hex s I (by rw [henv]) hauth
  have hlockedEval :
      evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evm0
        (.binary .eq (.storage lockedRef) (.intLit 0)) = .ok (.bool true) := by
    exact evalExpr_clipperFileAddress_locked_zero_true v hex s I hlocked
  have hlockRhs :
      evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evm0 (.intLit 1) =
        .ok (.int 1) := by
    simp [evalExpr?, pure]
  have hlockAssign :
      assignStorageRef? config { contract := contract, locals := locals, immutables := immStore v } evm0
        .storage lockedRef (.int 1) =
          .ok ({ contract := contract, locals := locals, immutables := immStore v }, evmLock) := by
    exact assign_clipperFileAddress_locked v hex s I ⟨1⟩
  have hspotterCond :
      evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evmLock
        (.binary .eq (.var "what") spotterParamLit) = .ok (.bool false) := by
    simpa [spotterParamLit, clipperFileAddressSpotterBytes, locals] using
      evalExpr_clipperFileAddress_what_eq_false (v := v) (evm := evmLock) (I := I)
        (locals := locals) (bs := clipperFileAddressSpotterBytes)
        (by simpa [locals] using clipperFileAddressLocals_get_what I) hnotSpotter
  have hdogCond :
      evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evmLock
        (.binary .eq (.var "what") dogParamLit) = .ok (.bool false) := by
    simpa [dogParamLit, clipperFileAddressDogBytes, locals] using
      evalExpr_clipperFileAddress_what_eq_false (v := v) (evm := evmLock) (I := I)
        (locals := locals) (bs := clipperFileAddressDogBytes)
        (by simpa [locals] using clipperFileAddressLocals_get_what I) hnotDog
  have hvowCond :
      evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evmLock
        (.binary .eq (.var "what") vowParamLit) = .ok (.bool false) := by
    simpa [vowParamLit, clipperFileAddressVowBytes, locals] using
      evalExpr_clipperFileAddress_what_eq_false (v := v) (evm := evmLock) (I := I)
        (locals := locals) (bs := clipperFileAddressVowBytes)
        (by simpa [locals] using clipperFileAddressLocals_get_what I) hnotVow
  have hcalcCond :
      evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evmLock
        (.binary .eq (.var "what") calcParamLit) = .ok (.bool false) := by
    simpa [calcParamLit, clipperFileAddressCalcBytes, locals] using
      evalExpr_clipperFileAddress_what_eq_false (v := v) (evm := evmLock) (I := I)
        (locals := locals) (bs := clipperFileAddressCalcBytes)
        (by simpa [locals] using clipperFileAddressLocals_get_what I) hnotCalc
  have hreqFalse :
      evalExpr? config { contract := contract, locals := locals, immutables := immStore v } evmLock
        (.boolLit false) = .ok (.bool false) := by
    simp [evalExpr?, pure]
  have hcalcElse :
      ExecBlock config { contract := contract, locals := locals, immutables := immStore v } evmLock
        [.ite (.binary .eq (.var "what") calcParamLit)
          [.assign .storage calcRef (.var "data")]
          [.require (.boolLit false)]]
        .reverted := by
    exact ExecBlock.consRevert (ExecStmt.iteFalse hcalcCond
      (ExecBlock.consRevert (ExecStmt.requireFalse hreqFalse)))
  have hvowElse :
      ExecBlock config { contract := contract, locals := locals, immutables := immStore v } evmLock
        [.ite (.binary .eq (.var "what") vowParamLit)
          [.assign .storage vowRef (.var "data")]
          [.ite (.binary .eq (.var "what") calcParamLit)
            [.assign .storage calcRef (.var "data")]
            [.require (.boolLit false)]]]
        .reverted := by
    exact ExecBlock.consRevert (ExecStmt.iteFalse hvowCond hcalcElse)
  have hdogElse :
      ExecBlock config { contract := contract, locals := locals, immutables := immStore v } evmLock
        [.ite (.binary .eq (.var "what") dogParamLit)
          [.assign .storage dogRef (.var "data")]
          [.ite (.binary .eq (.var "what") vowParamLit)
            [.assign .storage vowRef (.var "data")]
            [.ite (.binary .eq (.var "what") calcParamLit)
              [.assign .storage calcRef (.var "data")]
              [.require (.boolLit false)]]]]
        .reverted := by
    exact ExecBlock.consRevert (ExecStmt.iteFalse hdogCond hvowElse)
  have hrest :
      ExecBlock config { contract := contract, locals := locals, immutables := immStore v } evmLock
        [.ite (.binary .eq (.var "what") spotterParamLit)
          [.assign .storage spotterRef (.var "data")]
          [.ite (.binary .eq (.var "what") dogParamLit)
            [.assign .storage dogRef (.var "data")]
            [.ite (.binary .eq (.var "what") vowParamLit)
              [.assign .storage vowRef (.var "data")]
              [.ite (.binary .eq (.var "what") calcParamLit)
                [.assign .storage calcRef (.var "data")]
                [.require (.boolLit false)]]]],
          .assign .storage lockedRef (.intLit 0)]
        .reverted := by
    exact ExecBlock.consRevert (ExecStmt.iteFalse hspotterCond hdogElse)
  have hblock :
      ExecBlock config { contract := contract, locals := locals, immutables := immStore v } evm0
        fileAddressTransition.body .reverted := by
    refine ExecBlock.consNormal (ExecStmt.requireTrue ?_) ?_
    · exact evalCallvalueEq_true (by simpa [evm0, henv] using hwv)
    refine ExecBlock.consNormal (ExecStmt.requireTrue hauthEval) ?_
    refine ExecBlock.consNormal (ExecStmt.requireTrue hlockedEval) ?_
    exact ExecBlock.consNormal (ExecStmt.assign (hperm := Or.inr (by simpa [evm0, evmLock, henv] using hperm)) hlockRhs hlockAssign) hrest
  simpa [ExecTransitionBody, locals, evm0] using ExecFuncBody.execBlockRevert hblock

end Stele

end Benchmarks.Dss.Clipper
