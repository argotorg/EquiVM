import Reasoning.OperationalPrefix
import Reasoning.Stepping

/-!
# Occurrence versus continuation equality

A pre-instruction cursor must be connected to the entry by actual continuing steps.
The PUSH0, POP and STOP step equations give a counterexample: POP erases the
difference between a real and invented stack, so terminal `X` equality cannot
tell them apart.
-/

open Ethereum Ethereum.EVM Reasoning.Theory Reasoning.OperationalPrefix

namespace Tests.Reasoning.OperationalPrefix

private def code : ByteArray := ⟨#[0x5f, 0x50, 0x00]⟩
private def jumps := D_J code 0
private def entry : State :=
  { (default : State) with
    executionEnv.code := code
    machineState.gasAvailable := .ofUInt256 ⟨8⟩ }
private def actual := stPush0 entry
private def invented : State := { actual with machineState.stack := [⟨7⟩] }
private def preStop := stPop actual []

variable {fork : Fork}

private theorem push : Xstep fork jumps entry = .ok (actual, none) := by
  rw [jumps, push0_xstep (code := code) (pcv := ⟨0⟩) (rest := []) rfl rfl
    (by decide) rfl (by decide)]
  exact ite_eq_right (by decide)

private theorem pop : Xstep fork jumps actual = .ok (preStop, none) := by
  rw [jumps, pop_xstep (code := code) (pcv := ⟨1⟩) (a := ⟨0⟩) (t := []) rfl rfl
    (by decide) rfl (by decide)]
  exact ite_eq_right (by decide)

private theorem popInvented : Xstep fork jumps invented = .ok (preStop, none) := by
  rw [jumps, pop_xstep (code := code) (pcv := ⟨1⟩) (a := ⟨7⟩) (t := []) rfl rfl
    (by decide) rfl (by decide)]
  exact ite_eq_right (by decide)

private theorem stop : Xstep fork jumps preStop = .ok (stStop preStop, some (.success, .empty)) := by
  exact stop_xstep (code := code) (pcv := ⟨2⟩) (stk := []) rfl rfl
    (by decide) rfl (by decide)

/-- The actual cursor at POP has stack `[0]`. -/
theorem realPrePopReached :
    ∃ cursor, Reached fork jumps 1 9 entry 8 cursor ∧ cursor.machineState.stack = [⟨0⟩] :=
  ⟨actual, ⟨rfl, .step _ _ push⟩, rfl⟩

/-- At that same step, no cursor with stack `[7]` is reached. -/
theorem inventedPrePopExcluded {cursor : State}
    (h : Reached fork jumps 1 9 entry 8 cursor) : cursor.machineState.stack ≠ [⟨7⟩] := by
  have found : cursorAt fork jumps 1 9 entry = some cursor := cursorAt_iff.mpr h
  have correct : cursorAt fork jumps 1 9 entry = some actual :=
    cursorAt_iff.mpr ⟨rfl, .step _ _ push⟩
  rw [correct] at found
  cases found
  decide

/-- Nevertheless the terminal-result equality used by RD accepts the invented cursor:
POP discards the forged word and the very same STOP state results. -/
theorem inventedContinuationAgrees :
    X fork 9 jumps entry = X fork 8 jumps invented := by
  exact (Xstep_X_X_continue 8 entry actual jumps _ push rfl).trans
    ((Xstep_X_X_continue 7 actual preStop jumps _ pop rfl).trans
      (Xstep_X_X_continue 7 invented preStop jumps _ popInvented rfl).symm)

/-- Even with fuel to spare, a halting instruction does not yield another cursor. -/
theorem noCursorAfterStop : cursorAt fork jumps 3 9 entry = none := by
  rw [cursorAt_succ 2 8, push]
  change cursorAt fork jumps 2 8 actual = none
  rw [cursorAt_succ 1 7, pop]
  change cursorAt fork jumps 1 7 preStop = none
  rw [cursorAt_succ 0 6, stop]

/-- Reaching a live cursor at zero remaining fuel does not execute its opcode. -/
theorem noCursorAfterFuelEnds :
    Reached fork jumps 1 1 entry 0 actual ∧ cursorAt fork jumps 2 1 entry = none :=
  ⟨⟨rfl, .step _ _ push⟩, rfl⟩

end Tests.Reasoning.OperationalPrefix
