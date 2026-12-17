import Ethereum.Theory.ProgressLemmas

/-!
# Fuel-indexed native prefixes

The missing premise for occurrence evidence is that the cursor actually occurs in the
entry state's execution, not just that its `X` result agrees (as in `Reasoning.Reach.RD`).
`XstepN` records native instruction steps. A successful `Xstep` preserves the
execution environment, so its successor already has the depth normalization
performed by `X`. Exact-step checks and cursor search use those same native transitions.
-/

open Ethereum Ethereum.EVM

namespace Reasoning.OperationalPrefix

/-- `steps` continuing transitions reached `cursor`; each consumes one unit of `fuel`.
The cursor at remaining fuel zero is reached but cannot execute an instruction. -/
def Reached (fork : Fork) (validJumps : Array UInt256) (steps fuel : Nat)
    (entry : State) (remaining : Nat) (cursor : State) : Prop :=
  fuel = remaining + steps ∧
    match steps with
    | 0 => entry = cursor
    | n + 1 => XstepN fork validJumps entry (.ok (cursor, none)) (n + 1)

private def walk (fork : Fork) (validJumps : Array UInt256) : Nat → State → Option State
  | 0, s => some s
  | n + 1, s =>
    match Xstep fork validJumps s with
    | .ok (next, none) => walk fork validJumps n next
    | _ => none

/-- Return the cursor after exactly `steps` continuing instructions, or fail on an
exception, a halt (including revert), or insufficient fuel. -/
def cursorAt (fork : Fork) (validJumps : Array UInt256) (steps fuel : Nat)
    (entry : State) : Option State :=
  if steps ≤ fuel then walk fork validJumps steps entry else none

variable {fork : Fork} {validJumps : Array UInt256}

@[simp] theorem cursorAt_zero (fuel : Nat) (entry : State) :
    cursorAt fork validJumps 0 fuel entry = some entry := by
  simp [cursorAt, walk]

/-- Peel a continuing step, spending exactly one unit of fuel. -/
theorem cursorAt_succ (n fuel : Nat) (entry : State) :
    cursorAt fork validJumps (n + 1) (fuel + 1) entry =
      match Xstep fork validJumps entry with
      | .ok (next, none) => cursorAt fork validJumps n fuel next
      | _ => none := by
  simp only [cursorAt, Nat.succ_le_succ_iff]
  split
  · rw [walk]
  · split <;> rfl

private theorem walk_iff {steps : Nat} {entry cursor : State} :
    walk fork validJumps steps entry = some cursor ↔
      match steps with
      | 0 => entry = cursor
      | n + 1 => XstepN fork validJumps entry (.ok (cursor, none)) (n + 1) := by
  induction steps generalizing entry with
  | zero => simp [walk]
  | succ n ih =>
    constructor
    · intro h
      rw [walk] at h
      split at h
      next next hstep =>
        cases n with
        | zero =>
          cases (ih.mp h)
          exact .step _ _ hstep
        | succ k => exact .trans _ _ _ _ hstep (ih.mp h)
      next => contradiction
    · intro h
      cases h with
      | step _ _ hstep => simp [walk, hstep]
      | trans _ next _ _ hstep htail =>
          simpa only [walk, hstep] using (ih (entry := next)).mpr (by
            cases n with
            | zero => cases htail
            | succ k => exact htail)

/-- The executable exact-step check characterizes the native prefix, with its remaining fuel. -/
theorem cursorAt_iff {steps fuel : Nat} {entry cursor : State} :
    cursorAt fork validJumps steps fuel entry = some cursor ↔
      Reached fork validJumps steps fuel entry (fuel - steps) cursor := by
  by_cases h : steps ≤ fuel
  · simp [cursorAt, Reached, h, Nat.sub_add_cancel h, walk_iff]
  · simp [cursorAt, Reached, h, show fuel ≠ fuel - steps + steps by omega]

private theorem walk_add (m n : Nat) (entry : State) :
    walk fork validJumps (m + n) entry =
      (walk fork validJumps m entry).bind (walk fork validJumps n) := by
  induction m generalizing entry with
  | zero => simp [walk]
  | succ m ih =>
    rw [Nat.succ_add, walk, walk]
    split
    · exact ih _
    · rfl

/-- Split one actual continuing run at its first `m` instructions. -/
theorem cursorAt_split {m n fuel : Nat} {entry out : State}
    (run : cursorAt fork validJumps (m + n) fuel entry = some out) :
    ∃ middle, cursorAt fork validJumps m fuel entry = some middle ∧
      cursorAt fork validJumps n (fuel - m) middle = some out := by
  have fits : m + n ≤ fuel := by
    by_contra insufficient
    simp [cursorAt, insufficient] at run
  rw [cursorAt, ite_eq_left fits, walk_add] at run
  obtain ⟨middle, first, rest⟩ := Option.bind_eq_some_iff.mp run
  exact ⟨middle, by simpa only [cursorAt, ite_eq_left (show m ≤ fuel by omega)] using first,
    by simpa only [cursorAt, ite_eq_left (show n ≤ fuel - m by omega)] using rest⟩

/-- Peel a verified instruction whose only alternative is exhaustion. -/
theorem cursorAt_peel {n fuel : Nat} {s next out : State} {bad : Prop} [Decidable bad]
    (run : cursorAt fork validJumps (n + 1) (fuel + 1) s = some out)
    (step : Xstep fork validJumps s = if bad then .error .OutOfGass else .ok (next, none)) :
    cursorAt fork validJumps n fuel next = some out := by
  by_cases rejected : bad
  · simp [cursorAt_succ, step, rejected] at run
  · simpa only [cursorAt_succ, step, ite_eq_right rejected] using run

/-- Concatenate prefixes at the same native cursor and remaining fuel. -/
theorem Reached.trans {m n fuel midFuel remaining : Nat} {entry mid cursor : State}
    (h₁ : Reached fork validJumps m fuel entry midFuel mid)
    (h₂ : Reached fork validJumps n midFuel mid remaining cursor) :
    Reached fork validJumps (m + n) fuel entry remaining cursor := by
  obtain ⟨hf, hp⟩ := h₁
  obtain ⟨hg, hq⟩ := h₂
  refine ⟨by omega, walk_iff.mp ?_⟩
  rw [walk_add, walk_iff.mpr hp]
  exact walk_iff.mpr hq

/-- The entry cursor is reached without spending fuel. -/
theorem Reached.refl (fuel : Nat) (entry : State) :
    Reached fork validJumps 0 fuel entry fuel entry :=
  ⟨rfl, rfl⟩

/-- Append a continuing step, spending one unit of remaining fuel. -/
theorem Reached.advance {steps fuel remaining : Nat} {entry cursor next : State}
    (path : Reached fork validJumps steps fuel entry remaining cursor)
    (room : 0 < remaining)
    (step : Xstep fork validJumps cursor = .ok (next, none)) :
    Reached fork validJumps (steps + 1) fuel entry (remaining - 1) next :=
  path.trans ⟨by omega, .step _ _ step⟩

/-- Each continuing instruction charges at least one unit of machine gas. -/
theorem Reached.gas {steps fuel remaining : Nat} {entry cursor : State}
    (path : Reached fork validJumps steps fuel entry remaining cursor) :
    cursor.machineState.gasAvailable.toNat + steps ≤ entry.machineState.gasAvailable.toNat := by
  cases steps with
  | zero => cases path.2; exact Nat.le_refl _
  | succ n =>
    exact Nat.le_of_not_gt fun h =>
      (Nat.lt_irrefl _) (XstepN_gas_lt_fuel_of_Xstep_ret_none validJumps h path.2)

/-- An operational prefix implies continuation equality; the converse need not hold. -/
theorem Reached.continuation {steps fuel remaining : Nat} {entry cursor : State}
    (h : Reached fork validJumps steps fuel entry remaining cursor) :
    X fork fuel validJumps entry = X fork remaining validJumps cursor := by
  obtain ⟨rfl, hp⟩ := h
  cases steps with
  | zero => cases hp; rfl
  | succ n => exact XstepN_X_continue validJumps hp rfl

/-- The block and transaction environments, including the original account map,
are fixed throughout the frame. -/
theorem Reached.environment {steps fuel remaining : Nat} {entry cursor : State}
    (path : Reached fork validJumps steps fuel entry remaining cursor) :
    entry.executionEnv = cursor.executionEnv := by
  obtain ⟨_, path⟩ := path
  cases steps with
  | zero => exact congrArg State.executionEnv path
  | succ n =>
    change XstepN fork validJumps entry (.ok (cursor, none)) (n + 1) at path
    generalize n + 1 = count at path
    generalize result : Except.ok (cursor, none) = last
    rw [result] at path
    induction path with
    | step _ _ h => exact Xstep_env_unchanged _ _ _ _ (h.trans result.symm)
    | trans _ _ _ _ h _ ih => exact (Xstep_env_unchanged _ _ _ _ h).trans (ih result)

theorem Reached.original {steps fuel remaining : Nat} {entry cursor : State}
    (path : Reached fork validJumps steps fuel entry remaining cursor) :
    cursor.executionEnv.tx.σ₀ = entry.executionEnv.tx.σ₀ :=
  congrArg (fun env => env.tx.σ₀) path.environment.symm

/-- Find the first matching instruction cursor among at most `limit` probes.
Halt, fault and zero remaining fuel stop the search before another probe. -/
def findBeforeHalt (fork : Fork) (validJumps : Array UInt256) (accept : State → Bool) :
    Nat → Nat → State → Option (Nat × State)
  | 0, _, _ | _, 0, _ => none
  | limit + 1, fuel + 1, entry =>
    if accept entry then some (0, entry)
    else match Xstep fork validJumps entry with
      | .ok (next, none) => (findBeforeHalt fork validJumps accept limit fuel next).map fun (n, cursor) => (n + 1, cursor)
      | _ => none

theorem findBeforeHalt_sound {accept : State → Bool} {limit fuel steps : Nat} {entry cursor : State}
    (found : findBeforeHalt fork validJumps accept limit fuel entry = some (steps, cursor)) :
    steps < fuel ∧ accept cursor = true ∧
      Reached fork validJumps steps fuel entry (fuel - steps) cursor := by
  induction limit generalizing fuel entry steps with
  | zero => simp [findBeforeHalt] at found
  | succ limit ih =>
    cases fuel with
    | zero => simp [findBeforeHalt] at found
    | succ fuel =>
      rw [findBeforeHalt] at found
      split at found
      · cases found
        exact ⟨Nat.zero_lt_succ _, by assumption, cursorAt_iff.mp (cursorAt_zero _ _)⟩
      · split at found
        next next step =>
          cases tail : findBeforeHalt fork validJumps accept limit fuel next with
          | none => simp [tail] at found
          | some point =>
            obtain ⟨n, there⟩ := point
            simp only [tail, Option.map_some, Option.some.injEq, Prod.mk.injEq] at found
            obtain ⟨rfl, rfl⟩ := found
            obtain ⟨remaining, picked, path⟩ := ih tail
            refine ⟨Nat.succ_lt_succ remaining, picked, cursorAt_iff.mp ?_⟩
            rw [cursorAt_succ, step]
            exact cursorAt_iff.mpr path
        next => contradiction

end Reasoning.OperationalPrefix
