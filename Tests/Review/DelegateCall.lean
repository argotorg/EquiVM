import Reasoning.DelegateCall

open Ethereum Ethereum.EVM Reasoning.Reach

namespace Tests.Review.DelegateCall

/-- The state accepted by the next step is the same state observed by this
consumer. Losing the state index on `after` breaks these projections even if the
weaker existential `RDc` continuation is still provable. -/
theorem observes {a : DelegateCall} {fork code env gas start s next cur steps cost tail result}
    (checked : a.Step fork code env gas start s next cur steps cost tail result) :
    Xstep fork (D_J code 0) s = .ok (next, none) ∧
    next.accountMap = result.1 ∧ next.substate = result.2.2.1 ∧
    next.executionEnv = env ∧ next.σ₀ = start.σ₀ ∧
    next.machineState.pc = cur.pc + ⟨1⟩ ∧
    next.machineState.stack = (if result.2.2.2.1 then ⟨1⟩ else ⟨0⟩) :: tail ∧
    next.machineState.memory = result.2.2.2.2.write 0 cur.mem a.outOffset.toNat
      (min a.outSize (UInt256.ofNat result.2.2.2.2.size)).toNat ∧
    next.machineState.activeWords = UInt256.ofNat (MachineState.M
      (MachineState.M cur.aw.toNat a.inOffset.toNat a.inSize.toNat) a.outOffset.toNat a.outSize.toNat) ∧
    next.machineState.returnData = result.2.2.2.2 ∧
    next.machineState.gasAvailable = gas.subNat (cost + a.charge fork s result.2.1) ∧
    next.machineState.execLength = s.machineState.execLength + 1 :=
  ⟨checked.step, checked.after.accounts_eq, checked.substate_eq, checked.after.env_eq,
    checked.after.original_eq, checked.after.pc_eq, checked.after.stack_eq, checked.after.memory_eq,
    checked.after.activeWords_eq, checked.after.returndata_eq, checked.after.gas_eq, checked.execLength_eq⟩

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
    σ₀ := world
    executionEnv := { (default : ExecutionEnv) with code := outerCode, codeOwner := owner, perm := true }
    machineState := { (default : MachineState) with
      gasAvailable := .ofUInt256 (.ofNat gas), stack := args.stack [] } }

private theorem guard_eq (gas : Nat) :
    Xstep .cancun (D_J outerCode 0) (entry gas) =
      if (entry gas).machineState.gasAvailable.toNat < args.upfrontCost .cancun (entry gas) then
        .error .OutOfGass
      else .ok (args.update .cancun (entry gas) [] (args.child .cancun (entry gas)), none) :=
  args.xstep rfl (by rfl) rfl (by change 0 < 1024; decide) (by decide)

theorem oneShort : Xstep .cancun (D_J outerCode 0) (entry 2602) = .error .OutOfGass := by
  rw [guard_eq, if_pos (by decide)]

theorem atThreshold :
    Xstep .cancun (D_J outerCode 0) (entry 2603) =
      .ok (args.update .cancun (entry 2603) [] (args.child .cancun (entry 2603)), none) := by
  rw [guard_eq, if_neg (by decide)]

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

end Tests.Review.DelegateCall
