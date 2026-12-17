import Tests.Reasoning.DelegateCall

open Ethereum Ethereum.EVM Reasoning.Reach Reasoning.Theory Reasoning.OperationalPrefix

namespace Tests.Reasoning.DelegateCallComposition

set_option maxRecDepth 10000

private def ownerAddr : AccountAddress := .ofNat 0x44
private def targetAddr : AccountAddress := .ofNat 0x55
private def sourceAddr : AccountAddress := .ofNat 0x11
private def originAddr : AccountAddress := .ofNat 0x22

-- Increment slot 0; then return ADDRESS, CALLER, ORIGIN, and CALLVALUE as four words.
private def childCode : ByteArray := ⟨#[
  0x5f, 0x54, 0x60, 0x01, 0x01, 0x5f, 0x55,
  0x30, 0x5f, 0x52, 0x33, 0x60, 0x20, 0x52, 0x32, 0x60, 0x40, 0x52,
  0x34, 0x60, 0x60, 0x52, 0x60, 0x80, 0x5f, 0xf3]⟩

private def code : ByteArray := ⟨#[0xf4, 0x50, 0xf4, 0x00]⟩

private def owner (slot : UInt256) : Account :=
  { (default : Account) with balance := ⟨17⟩, storage := (∅ : Storage).insert ⟨0⟩ slot }

private def world (slot : UInt256) : AccountMap :=
  (∅ : AccountMap).insert ownerAddr (owner slot)
    |>.insert targetAddr { (default : Account) with
      balance := ⟨23⟩, storage := (∅ : Storage).insert ⟨0⟩ ⟨99⟩, code := childCode }
    |>.insert sourceAddr { (default : Account) with balance := ⟨29⟩ }
    |>.insert originAddr { (default : Account) with balance := ⟨31⟩ }

-- Keep a distinct original map without changing the pricing baseline at the written slot.
private def original : AccountMap :=
  (world ⟨9⟩).insert originAddr { (default : Account) with balance := ⟨37⟩ }

private def env : ExecutionEnv :=
  { (default : ExecutionEnv) with
    code := code, codeOwner := ownerAddr, source := sourceAddr,
    tx.origin := originAddr, tx.σ₀ := original, weiValue := ⟨7⟩, perm := true }

private def initialSubstate : Substate :=
  { (default : Substate) with
    logSeries := #[{ address := sourceAddr, topics := #[], data := ⟨#[0xa5]⟩ }] }

def firstArgs : DelegateCall := ⟨⟨12000⟩, ⟨0x55⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨32⟩⟩
private def secondArgs : DelegateCall := ⟨⟨12000⟩, ⟨0x55⟩, ⟨0⟩, ⟨0⟩, ⟨32⟩, ⟨32⟩⟩
private def secondStack : List UInt256 := secondArgs.stack []
private def gas : Sat256 := .ofUInt256 ⟨40000⟩
private def fillBytes : ByteArray := ⟨Array.replicate 32 0xee⟩
private def initialMemory : ByteArray := fillBytes ++ fillBytes

def start : State :=
  { (default : State) with
    accountMap := world ⟨9⟩, executionEnv := env, substate := initialSubstate,
    machineState := { (default : MachineState) with
      stack := firstArgs.stack secondStack, memory := initialMemory,
      gasAvailable := gas, activeWords := ⟨2⟩, returnData := ⟨#[0xcc]⟩ } }

private theorem popFlag {s : State} {cur : Cursor} {steps cost : Nat} {flag : UInt256}
    (pre : CursorBound .cancun code env gas start s cur steps cost)
    (stack : cur.stack = flag :: secondStack) (opcode : decode code cur.pc = some (.POP, .none))
    (funded : cost + 2 ≤ gas.toNat) :
    let next := stPop s secondStack
    Xstep .cancun (D_J code 0) s = .ok (next, none) ∧
      next.machineState.gasAvailable = gas.subNat (cost + 2) := by
  dsimp only
  have step := pop_xstep (fork := .cancun) pre.code_eq pre.pc_eq opcode (pre.stack_eq.trans stack) (by decide)
  have enough : ¬ s.machineState.gasAvailable.toNat < 2 := by
    rw [pre.gas_eq, Sat256.subNat_toNat]
    omega
  refine ⟨by simpa only [ite_eq_right enough] using step, ?_⟩
  change (s.machineState.gasAvailable.subNat 2) = gas.subNat (cost + 2)
  rw [pre.gas_eq, Sat256.subNat_sub_add_of_sub_sub]

private theorem cancunExtra_le (s : State) :
    Cextra .cancun secondArgs.targetAddress s.executionEnv.codeOwner ⟨0⟩ s.accountMap s.substate ≤ 2600 := by
  simp only [Cextra, Cdelegation, show Fork.cancun.spec.eip7702 = false from rfl, Bool.false_eq_true,
    ite_false, Cxfer, Cnew, show ((⟨0⟩ : UInt256) != ⟨0⟩) = false from rfl, Bool.and_false, Nat.add_zero]
  unfold Caccess
  split <;> decide

private theorem secondUpfront_le {s : State} (stk : s.machineState.stack = secondStack)
    (aw : s.machineState.activeWords = ⟨2⟩) : secondArgs.upfrontCost .cancun s ≤ 14600 := by
  have mc : memoryExpansionCost s .DELEGATECALL = 0 := by
    simp only [memoryExpansionCost, memoryExpansionCost.μᵢ', stk, aw]
    decide
  have cap : Cgascap .cancun secondArgs.targetAddress s.executionEnv.codeOwner ⟨0⟩
      secondArgs.gasArg s.accountMap (DelegateCall.expanded s) s.substate ≤ 12000 := by
    unfold Cgascap
    split
    · exact Nat.min_le_right ..
    · decide
  have extra := cancunExtra_le s
  unfold DelegateCall.upfrontCost DelegateCall.callCost Ccall
  omega

/-- Compose through the reached first successor and the intervening POP,
without using a continuation equality as a prefix witness. -/
theorem sameSuccessor :
    let r₁ := firstArgs.child .cancun start
    let next₁ := firstArgs.update .cancun start secondStack r₁
    let cost₁ := firstArgs.charge .cancun start r₁.2.1
    let ready := stPop next₁ secondStack
    let r₂ := secondArgs.child .cancun ready
    let next₂ := secondArgs.update .cancun ready [] r₂
    firstArgs.Occurred .cancun code env gas start start next₁ (Cursor.ofState start) 0 0 secondStack r₁ ∧
    Xstep .cancun (D_J code 0) next₁ = .ok (ready, none) ∧
    ready.substate = next₁.substate ∧
    secondArgs.Occurred .cancun code env gas start ready next₂ (Cursor.ofState ready) 2 (cost₁ + 2) [] r₂ ∧
    Reached .cancun (D_J code 0) 3 (gas.toNat + 1) start (gas.toNat + 1 - 3) next₂ := by
  dsimp only
  have entryPath : Reached .cancun (D_J code 0) 0 (gas.toNat + 1) start (gas.toNat + 1) start :=
    Reached.refl _ _
  have first : firstArgs.upfrontCost .cancun start = 14600 := by decide
  have call₁ := firstArgs.fundedAt (gas := gas) (cost := 0)
    entryPath rfl rfl (Sat256.subNat_zero _).symm (by decide)
    rfl (tail := secondStack) rfl (by decide) (by decide)
    (by change 0 + firstArgs.upfrontCost .cancun start ≤ 40000; rw [first]; decide)
  let r₁ := firstArgs.child .cancun start
  let cost₁ := firstArgs.charge .cancun start r₁.2.1
  let next₁ := firstArgs.update .cancun start secondStack r₁
  have hc : cost₁ ≤ 14600 := by
    rw [← first]
    exact Nat.add_le_add_left (Nat.sub_le _ _) _
  obtain ⟨_, _, _, _, _, _, _, _, active, _, _, _⟩ := Tests.Reasoning.DelegateCall.observes call₁
  have bound₁ : CursorBound .cancun code env gas start next₁
      (firstArgs.outCursor (Cursor.ofState start) secondStack r₁) 1 cost₁ := by
    simpa only [Nat.zero_add] using! call₁.localStep.after
  have ⟨popped, charged⟩ := popFlag bound₁ rfl rfl (by change cost₁ + 2 ≤ 40000; omega)
  have readyPath : Reached .cancun (D_J code 0) 2 (gas.toNat + 1) start
      (gas.toNat + 1 - 2) (stPop next₁ secondStack) :=
    call₁.nextReached.advance (by decide) popped
  have limit := secondUpfront_le (s := stPop next₁ secondStack) rfl active
  have call₂ := secondArgs.fundedAt (gas := gas) (cost := cost₁ + 2) readyPath rfl rfl charged (by omega)
    rfl (tail := []) rfl (by decide) (by decide)
    (by change cost₁ + 2 + secondArgs.upfrontCost .cancun (stPop next₁ secondStack) ≤ 40000; omega)
  exact ⟨call₁, popped, rfl, call₂, call₂.nextReached⟩

/-- The pinned fork selects the installed code, not a precompile or an EIP-7702 redirection. -/
theorem selectsFixtureCode : toExecute .cancun start.accountMap firstArgs.targetAddress = .Code childCode := by
  rfl

private def childEntry : ExecutionEnv :=
  { (default : ExecutionEnv) with
    code := childCode, codeOwner := ownerAddr, source := sourceAddr,
    tx.origin := originAddr, tx.σ₀ := original, weiValue := ⟨7⟩, depth := 1, perm := true }

/-- Raw execution of the first child, also used by the zero-value bridge regression. -/
def rawFirstChild : Except ExecutionException (ExecutionResult (AccountMap × UInt256 × Substate)) :=
  Ξ .cancun start.accountMap ⟨12000⟩
    (callSubstate .cancun start.accountMap targetAddr start.substate) childEntry

-- Expectations are independent of UInt256 serialization, child environment,
-- or output-copy helpers. A remains the storage owner, B is only a code target.
private def wordByte (b : UInt8) : ByteArray := ⟨(Array.replicate 31 0).push b⟩
private def expectedOutput : ByteArray := wordByte 0x44 ++ wordByte 0x11 ++ wordByte 0x22 ++ wordByte 7
private def accrued : Substate :=
  { (callSubstate .cancun (world ⟨9⟩) targetAddr initialSubstate) with
    accessedStorageKeys := initialSubstate.accessedStorageKeys.insert (ownerAddr, ⟨0⟩) }

#guard (match rawFirstChild with
  | .ok (.success (post, left, after) output) =>
    !post.isEmpty && post == world ⟨10⟩ && left.toNat == 6942 && after == accrued && output == expectedOutput
  | _ => false)

-- Execute the actual three Xsteps from the supplied cursor, passing each actual
-- successor to the next step. Check both credits against separately fixed numbers.
private def checkCalls : Bool := Id.run do
  let jumps := D_J code 0
  let .ok (next₁, none) := Xstep .cancun jumps start | return false
  let .ok (ready, none) := Xstep .cancun jumps next₁ | return false
  let .ok (next₂, none) := Xstep .cancun jumps ready | return false
  let first := !start.substate.accessedAccounts.contains targetAddr &&
    next₁.accountMap == world ⟨10⟩ && next₁.substate == accrued && next₁.executionEnv.tx.σ₀ == original &&
    next₁.machineState.gasAvailable.toNat == 32342 && next₁.machineState.activeWords.toNat == 2 &&
    next₁.machineState.pc.toNat == 1 && next₁.machineState.execLength == 1 &&
    next₁.machineState.stack == ⟨1⟩ :: secondStack &&
    next₁.machineState.memory == wordByte 0x44 ++ fillBytes && next₁.machineState.returnData == expectedOutput
  let warm := ready.substate == next₁.substate && ready.substate.accessedAccounts.contains targetAddr &&
    ready.machineState.gasAvailable.toNat == 32340 &&
    secondArgs.childGas .cancun ready == 12000 && secondArgs.upfrontCost .cancun ready == 12100
  let second := next₂.accountMap == world ⟨11⟩ && next₂.substate == accrued && next₂.executionEnv.tx.σ₀ == original &&
    next₂.executionEnv.codeOwner == ownerAddr && next₂.executionEnv.source == sourceAddr &&
    next₂.executionEnv.tx.origin == originAddr && next₂.executionEnv.weiValue == ⟨7⟩ && next₂.executionEnv.perm &&
    next₂.machineState.gasAvailable.toNat == 31982 && next₂.machineState.pc.toNat == 3 &&
    next₂.machineState.execLength == 3 && next₂.machineState.stack == [⟨1⟩] &&
    next₂.machineState.memory == wordByte 0x44 ++ wordByte 0x44 && next₂.machineState.returnData == expectedOutput
  return first && warm && second

#guard checkCalls

end Tests.Reasoning.DelegateCallComposition
