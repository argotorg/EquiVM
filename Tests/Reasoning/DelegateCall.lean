import EquiVM

open Ethereum Ethereum.EVM Reasoning.Reach Reasoning.OperationalPrefix

namespace Tests.Reasoning.DelegateCall

/-- The state accepted by the next step is the same state observed by this
consumer. Losing the state index on `after` breaks these projections even if the
weaker existential `RDc` continuation is still provable. -/
theorem observes {a : DelegateCall} {fork code env gas start s next cur steps cost tail result}
    (checked : a.Occurred fork code env gas start s next cur steps cost tail result) :
    Xstep fork (D_J code 0) s = .ok (next, none) ∧
    next.accountMap = result.1 ∧ next.substate = result.2.2.1 ∧
    next.executionEnv = env ∧ next.executionEnv.tx.σ₀ = start.executionEnv.tx.σ₀ ∧
    next.machineState.pc = cur.pc + ⟨1⟩ ∧
    next.machineState.stack = (if result.2.2.2.1 then ⟨1⟩ else ⟨0⟩) :: tail ∧
    next.machineState.memory = result.2.2.2.2.write 0 cur.mem a.outOffset.toNat
      (min a.outSize (UInt256.ofNat result.2.2.2.2.size)).toNat ∧
    next.machineState.activeWords = UInt256.ofNat (MachineState.M
      (MachineState.M cur.aw.toNat a.inOffset.toNat a.inSize.toNat) a.outOffset.toNat a.outSize.toNat) ∧
    next.machineState.returnData = result.2.2.2.2 ∧
    next.machineState.gasAvailable = gas.subNat (cost + a.charge fork s result.2.1) ∧
    next.machineState.execLength = s.machineState.execLength + 1 := by
  have step := checked.localStep
  exact ⟨step.step, step.after.accounts_eq, step.substate_eq, step.after.env_eq,
    checked.nextReached.original, step.after.pc_eq, step.after.stack_eq, step.after.memory_eq,
    step.after.activeWords_eq, step.after.returndata_eq, step.after.gas_eq, step.execLength_eq⟩

-- A cold non-precompile STOP child needs no child gas. The threshold is
-- 2,600 access + 3 memory expansion. Zero child gas here is not a child fault.
private def args : DelegateCall := ⟨⟨100⟩, ⟨0x55⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨1⟩⟩
private def outerCode : ByteArray := ⟨#[0xf4, 0x00]⟩
private def stopCode : ByteArray := ⟨#[0x00]⟩
private def owner : AccountAddress := .ofNat 0x44
private def target : AccountAddress := .ofNat 0x55
private def world : AccountMap :=
  (∅ : AccountMap).insert owner { (default : Account) with balance := ⟨17⟩ }
    |>.insert target { (default : Account) with balance := ⟨23⟩, code := stopCode }

private def entry (gas : Nat) : State :=
  { (default : State) with
    accountMap := world
    executionEnv := { (default : ExecutionEnv) with
      code := outerCode, codeOwner := owner, perm := true, tx.σ₀ := world }
    machineState := { (default : MachineState) with
      gasAvailable := .ofUInt256 (.ofNat gas), stack := args.stack [] } }

private theorem guard_eq (gas : Nat) :
    Xstep .cancun (D_J outerCode 0) (entry gas) =
      if (entry gas).machineState.gasAvailable.toNat < args.upfrontCost .cancun (entry gas) then
        .error .OutOfGass
      else .ok (args.update .cancun (entry gas) [] (args.child .cancun (entry gas)), none) :=
  args.xstep rfl (by rfl) rfl (by change 0 < 1024; decide) (by decide)

theorem oneShort : Xstep .cancun (D_J outerCode 0) (entry 2602) = .error .OutOfGass := by
  rw [guard_eq, ite_eq_left (by decide)]

private theorem thresholdOccurrence :
    let s := entry 2603
    let r := args.child .cancun s
    args.Occurred .cancun outerCode s.executionEnv (.ofUInt256 ⟨2603⟩) s s
      (args.update .cancun s [] r) (Cursor.ofState s) 0 0 [] r :=
  args.fundedAt (Reached.refl _ _) rfl rfl (Sat256.subNat_zero _).symm (by decide)
    rfl rfl (by decide) (by decide) (by decide)

theorem atThreshold :
    Xstep .cancun (D_J outerCode 0) (entry 2603) =
      .ok (args.update .cancun (entry 2603) [] (args.child .cancun (entry 2603)), none) := by
  exact thresholdOccurrence.localStep.step

example : Reached .cancun (D_J outerCode 0) 1 2604 (entry 2603) 2603
    (args.update .cancun (entry 2603) [] (args.child .cancun (entry 2603))) :=
  thresholdOccurrence.nextReached

example : args.upfrontCost .cancun (entry 2603) = 2603 := by decide
example : args.childGas .cancun (entry 2603) = 0 := by decide

#guard (match Xstep .cancun (D_J outerCode 0) (entry 2602) with
  | .error .OutOfGass => true
  | _ => false)
#guard (match Xstep .cancun (D_J outerCode 0) (entry 2603) with
  | .ok (next, none) => next.machineState.stack == [⟨1⟩] && next.machineState.gasAvailable.toNat == 0 &&
      next.machineState.activeWords.toNat == 1 && next.machineState.returnData.isEmpty &&
      next.accountMap == world && next.substate.accessedAccounts.contains target
  | _ => false)

private def matchesCall (s : State) (callee : AccountAddress)
    (status : UInt256) (gasLeft : Nat) (output memory : ByteArray) : Bool :=
  match Xstep .cancun (D_J outerCode 0) s with
  | .ok (next, none) =>
    next.machineState.stack == [status] && next.machineState.gasAvailable.toNat == gasLeft &&
      next.machineState.returnData == output && next.machineState.memory == memory &&
      next.machineState.activeWords.toNat == 1 && next.accountMap == s.accountMap &&
      next.executionEnv.tx.σ₀ == s.executionEnv.tx.σ₀ && next.substate.accessedAccounts.contains callee
  | _ => false

private def oneByte : ByteArray := ⟨#[0xab]⟩

private def depthFixture (depth : Fin 1025) (terminal : UInt8 := 0xf3) : State :=
  let code : ByteArray := ⟨#[0x60, 0xab, 0x5f, 0x53, 0x60, 0x01, 0x5f, terminal]⟩
  let accounts := world.insert target { (world.getD target default) with code := code }
  { entry 5000 with
    accountMap := accounts, executionEnv.tx.σ₀ := accounts, executionEnv.depth := depth }

-- Only the depth changes. The below-limit child spends 16 gas and returns AB;
-- at the limit the call returns failure without running the child. Both warm B.
#guard matchesCall (depthFixture 1023) target ⟨1⟩ 2381 oneByte oneByte
#guard matchesCall (depthFixture 1024) target ⟨0⟩ 2397 .empty .empty

/-- The child can revert and return bytes while the parent takes an ordinary step. -/
example :
    let s := depthFixture 1023 0xfd
    let next := args.update .cancun s [] (args.child .cancun s)
    Reached .cancun (D_J outerCode 0) 1 5001 s 5000 next ∧
      next.machineState.stack = [⟨0⟩] ∧ next.machineState.returnData = oneByte := by
  let s := depthFixture 1023 0xfd
  have h := args.fundedAt (fork := .cancun) (code := outerCode) (gas := s.machineState.gasAvailable)
    (s := s) (cost := 0) (tail := [])
    (Reached.refl _ s) rfl rfl (Sat256.subNat_zero _).symm (by decide)
    rfl rfl (by decide) (by decide) (by decide)
  exact ⟨h.nextReached, by native_decide, by native_decide⟩

private def identityAddr : AccountAddress := .ofNat 4

private def precompileFixture : State :=
  let accounts := world.insert identityAddr { (default : Account) with code := ⟨#[0xfe]⟩ }
  { entry 5000 with
    accountMap := accounts
    executionEnv.tx.σ₀ := accounts
    substate := A0 .cancun
    machineState.stack := [⟨100⟩, ⟨4⟩, ⟨0⟩, ⟨3⟩, ⟨1⟩, ⟨2⟩]
    machineState.memory := ⟨#[0xa1, 0xb2, 0xc3, 0xe4]⟩
    machineState.activeWords := ⟨1⟩ }

-- Supply conflicting bytecode so treating this as an ordinary code call would
-- fail. Cancun selects identity at address 4 even with that supplied code.
theorem selectsIdentityPrecompile :
    toExecute .cancun precompileFixture.accountMap identityAddr = .Precompiled identityAddr :=
  rfl

-- The warm account costs 100 gas and identity costs 18 for the three bytes.
-- The output window copies two bytes; returndata still contains all three.
#guard matchesCall precompileFixture identityAddr ⟨1⟩ 4882
  ⟨#[0xa1, 0xb2, 0xc3]⟩ ⟨#[0xa1, 0xa1, 0xb2, 0xe4]⟩

end Tests.Reasoning.DelegateCall
