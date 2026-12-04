import Reasoning.Reach

open Ethereum Ethereum.EVM Reasoning.Reach Reasoning.Theory

namespace Tests.Reasoning.TerminalResults

private def owner : AccountAddress := .ofNat 0x100
private def budget : Sat256 := 30000
private def initialSubstate : Substate := default

private def fixtureEnv (code : ByteArray) : ExecutionEnv :=
  { (default : ExecutionEnv) with codeOwner := owner, code := code, perm := true }

private def world (code : ByteArray) : AccountMap :=
  (∅ : AccountMap).insert owner { (default : Account) with balance := ⟨1⟩, code := code }

-- PUSH1 2A; PUSH0; SSTORE; PUSH1 CD; PUSH0; MSTORE8; PUSH1 01; PUSH0; RETURN.
private def returnCode : ByteArray := ⟨#[0x60, 0x2a, 0x5f, 0x55, 0x60, 0xcd, 0x5f, 0x53,
  0x60, 0x01, 0x5f, 0xf3]⟩

-- PUSH1 AB; PUSH0; MSTORE8; PUSH1 01; PUSH0; REVERT.
private def revertImmediate : UInt8 := 0xab
private def revertCode : ByteArray := ⟨#[0x60, revertImmediate, 0x5f, 0x53, 0x60, 0x01, 0x5f, 0xfd]⟩

private def initial (code : ByteArray) : State :=
  initState (world code) (world code) budget initialSubstate (fixtureEnv code)

private def finalAccounts : AccountMap :=
  (∅ : AccountMap).insert owner
    { (default : Account) with
      balance := ⟨1⟩
      code := returnCode
      storage := (∅ : Storage).insert ⟨0⟩ ⟨42⟩ }

private def slotZero (accounts : AccountMap) : UInt256 :=
  (accounts.get? owner).option ⟨0⟩ (fun account => account.storage.getD ⟨0⟩ ⟨0⟩)

private def byteCursor (s : State) (byte : UInt256) : State :=
  stPush0 (stPush1 (stMStore8 (stPush0 (stPush1 s byte)) ⟨0⟩ byte []) ⟨1⟩)

private theorem byteCursorPayload (s : State) (byte : UInt256) :
    (byteCursor s byte).machineState.memory.readWithPadding 0 1 = ⟨#[UInt8.ofNat byte.toNat]⟩ := by
  change ((⟨#[_]⟩ : ByteArray).write 0 s.machineState.memory 0 1).readWithPadding 0 1 = _
  rw [write0_read_back_gen _ _ _ (by decide) (Nat.le_refl 1) (by decide)]
  apply ByteArray.ext
  rw [ByteArray.data_extract, Array.extract_eq_self_of_le (Nat.le_refl 1)]

private def returnCursor : State :=
  byteCursor (stSStore (stPush0 (stPush1 (initial returnCode) ⟨42⟩)) ⟨0⟩ ⟨42⟩ []) ⟨0xcd⟩

private def revertCursor : State :=
  byteCursor (initial revertCode) (.ofNat revertImmediate.toNat)

private theorem fundedContinue {f : Nat} {s next : State} {jumps : Array UInt256} {result}
    {cost : Nat}
    (step : Xstep .cancun jumps s =
      if s.machineState.gasAvailable.toNat < cost then .error .OutOfGass else .ok (next, none))
    (funded : ¬ s.machineState.gasAvailable.toNat < cost)
    (rest : X .cancun f jumps next = result) :
    X .cancun (f + 1) jumps s = result :=
  Xstep_X_X_continue f s next jumps result (by rw [step, if_neg funded]) rest

-- Each peel uses a semantic opcode lemma and independently checks the gas guard for that step.
local macro "peelFixtureStep" fuel:num step:term : tactic => `(tactic|
  refine fundedContinue (f := $fuel) $step (by decide) ?_ <;> try rfl)

private theorem decodePush1 {code : ByteArray} {pc : UInt256} {byte : UInt8}
    (opcode : code.get? pc.toNat = some 0x60)
    (payload : (code.extract pc.toNat.succ (pc.toNat.succ + 1)).data.toList = [byte])
    (hsize : pc.toNat.succ + 1 ≤ code.size) :
    decode code pc = some (.Push .PUSH1, some (.ofNat byte.toNat, 1)) := by
  unfold decode
  rw [opcode]
  change some (Operation.Push .PUSH1, some (uInt256OfByteArray (code.readWithPadding pc.toNat.succ 1), 1)) = _
  rw [readWithPadding_eq_extract_unbounded _ _ _ (by decide) hsize]
  unfold uInt256OfByteArray
  rw [payload]
  rfl

local macro "decodeFixturePush" byte:term : tactic => `(tactic|
  exact decodePush1 (byte := $byte) rfl (by rw [ByteArray.data_extract, Array.toList_extract]; rfl)
    (by decide))

private theorem returnProgress :
    X .cancun (budget.toNat + 1) (D_J returnCode 0) (initial returnCode) =
      X .cancun (budget.toNat + 1 - 8) (D_J returnCode 0) returnCursor := by
  peelFixtureStep 30000 (push1_xstep (argv := ⟨42⟩) rfl rfl (by decodeFixturePush 0x2a) rfl (by decide))
  peelFixtureStep 29999 (push0_xstep rfl rfl (by decide) rfl (by decide))
  peelFixtureStep 29998
    (sstore_xstep (slot := ⟨0⟩) (val := ⟨42⟩) (t := []) rfl rfl (by decide) rfl rfl (by decide))
  peelFixtureStep 29997 (push1_xstep (argv := ⟨0xcd⟩) rfl rfl (by decodeFixturePush 0xcd) rfl (by decide))
  peelFixtureStep 29996 (push0_xstep rfl rfl (by decide) rfl (by decide))
  peelFixtureStep 29995
    (mstore8_xstep (a := ⟨0⟩) (b := ⟨0xcd⟩) (t := []) rfl rfl (by decide) rfl (by decide))
  peelFixtureStep 29994 (push1_xstep (argv := ⟨1⟩) rfl rfl (by decodeFixturePush 1) rfl (by decide))
  peelFixtureStep 29993 (push0_xstep rfl rfl (by decide) rfl (by decide))

private theorem revertProgress :
    X .cancun (budget.toNat + 1) (D_J revertCode 0) (initial revertCode) =
      X .cancun (budget.toNat + 1 - 5) (D_J revertCode 0) revertCursor := by
  peelFixtureStep 30000 (push1_xstep (argv := .ofNat revertImmediate.toNat) rfl rfl
    (by decodeFixturePush revertImmediate) rfl (by decide))
  peelFixtureStep 29999 (push0_xstep rfl rfl (by decide) rfl (by decide))
  peelFixtureStep 29998 (mstore8_xstep (a := ⟨0⟩) (b := .ofNat revertImmediate.toNat) (t := [])
    rfl rfl (by decide) rfl (by decide))
  peelFixtureStep 29997 (push1_xstep (argv := ⟨1⟩) rfl rfl (by decodeFixturePush 1) rfl (by decide))
  peelFixtureStep 29996 (push0_xstep rfl rfl (by decide) rfl (by decide))

private theorem returnNotOOG :
    Ξ .cancun (world returnCode) (world returnCode) budget.toUInt256 initialSubstate
      (fixtureEnv returnCode) ≠ .error .OutOfGass := by
  have step := return_xstep (fork := .cancun) (s := returnCursor) (a := ⟨0⟩) (b := ⟨1⟩) (t := [])
    rfl rfl (by decide) rfl (by decide)
  rw [if_neg (by decide)] at step
  have halt := returnProgress.trans (Xstep_X_X_halt_success 29992 _ _ _ _ step)
  have result := Xi_success_of_X (g := budget.toUInt256) (I := fixtureEnv returnCode)
    (σ := world returnCode) (σ₀ := world returnCode) (A := initialSubstate) halt
  rw [result]
  intro h
  cases h

private theorem revertNotOOG :
    Ξ .cancun (world revertCode) (world revertCode) budget.toUInt256 initialSubstate
      (fixtureEnv revertCode) ≠ .error .OutOfGass := by
  have step := revert_xstep (fork := .cancun) (s := revertCursor) (a := ⟨0⟩) (b := ⟨1⟩) (t := [])
    rfl rfl (by decide) rfl (by decide)
  rw [if_neg (by decide)] at step
  have halt := revertProgress.trans (Xstep_X_X_halt_revert 29995 _ _ _ _ step)
  have result := Xi_revert_of_X (g := budget.toUInt256) (I := fixtureEnv revertCode)
    (σ := world revertCode) (σ₀ := world revertCode) (A := initialSubstate) halt
  rw [result]
  intro h
  cases h

/-- The actual return commits slot zero from 0 to 42 and returns the byte CD. -/
theorem fundedStoreReturn :
    finalAccounts ≠ world returnCode ∧
      ∃ g' A', Ξ .cancun (world returnCode) (world returnCode) budget.toUInt256
        initialSubstate (fixtureEnv returnCode) = .ok (.success (finalAccounts, g', A') ⟨#[0xcd]⟩) := by
  constructor
  · intro h
    have slots := congrArg slotZero h
    change (⟨42⟩ : UInt256) = ⟨0⟩ at slots
    exact (by decide : (⟨42⟩ : UInt256) ≠ ⟨0⟩) slots
  have cursor := RD.start (s := returnCursor) (g := budget) (k := 8) (C := 22121)
    rfl rfl rfl rfl (by decide) (by decide) returnProgress rfl
  have terminal : RDret .cancun returnCode budget (initial returnCode) finalAccounts ⟨#[0xcd]⟩ :=
    cursor.ret 0 ⟨#[0xcd]⟩ (by decide) rfl (byteCursorPayload _ ⟨0xcd⟩) (by decide)
  exact RDret.xiResultOfNotOOG rfl terminal returnNotOOG

/-- The funded revert retains exactly AB across the public RD-to-Ξ bridge. -/
theorem fundedExactRevert :
    ∃ g', Ξ .cancun (world revertCode) (world revertCode) budget.toUInt256 initialSubstate
      (fixtureEnv revertCode) = .ok (.revert g' ⟨#[0xab]⟩) := by
  have cursor := RD.start (s := revertCursor) (g := budget) (k := 5) (C := 16)
    rfl rfl rfl rfl (by decide) (by decide) revertProgress rfl
  have terminal := cursor.revExact 0 (by decide) rfl (by decide)
  obtain ⟨g', result⟩ := RDrevExact.xiResultOfNotOOG rfl terminal revertNotOOG
  -- Independent literal expectation: changing the PUSH1 immediate must break this check.
  have payload := byteCursorPayload (initial revertCode) (.ofNat revertImmediate.toNat)
  have expected : (⟨#[UInt8.ofNat (UInt256.ofNat revertImmediate.toNat).toNat]⟩ : ByteArray) =
      ⟨#[0xab]⟩ := by
    rfl
  exact ⟨g', result.trans
    (congrArg (fun bytes => Except.ok (ExecutionResult.revert g' bytes)) (payload.trans expected))⟩

-- Execute the pinned evaluator as well as checking the kernel proofs above.
#guard match Ξ .cancun (world returnCode) (world returnCode) ⟨30000⟩ initialSubstate
    (fixtureEnv returnCode) with
  | .ok (.success (accounts, gas, _) bytes) =>
    slotZero accounts == (⟨42⟩ : UInt256) && gas == (⟨7879⟩ : UInt256) && bytes == ⟨#[0xcd]⟩
  | _ => false

#guard match Ξ .cancun (world revertCode) (world revertCode) ⟨30000⟩ initialSubstate
    (fixtureEnv revertCode) with
  | .ok (.revert gas _) => gas == (⟨29984⟩ : UInt256)
  | _ => false

#guard match Ξ .cancun (world revertCode) (world revertCode) ⟨30000⟩ initialSubstate
    (fixtureEnv revertCode) with
  | .ok (.revert _ bytes) => bytes == ⟨#[0xab]⟩
  | _ => false

end Tests.Reasoning.TerminalResults
