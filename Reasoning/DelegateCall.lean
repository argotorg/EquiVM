import Reasoning.Reach
import Reasoning.OperationalPrefix

open Ethereum Ethereum.EVM

namespace Reasoning.Reach

open Reasoning.Theory
open Reasoning.OperationalPrefix

/-- The live part of `RDc`, indexed by the state that supplies every observation.
`trace` is an eventual-result equality, not a proof of historical reachability. -/
structure CursorBound (fork : Fork) (code : ByteArray) (env : ExecutionEnv) (gas : Sat256)
    (start state : State) (cursor : Cursor) (steps cost : Nat) : Prop where
  trace : X fork (gas.toNat + 1) (D_J code 0) start =
    X fork (gas.toNat + 1 - steps) (D_J code 0) state
  code_eq : state.executionEnv.code = code
  pc_eq : state.machineState.pc = cursor.pc
  stack_eq : state.machineState.stack = cursor.stack
  gas_eq : state.machineState.gasAvailable = gas.subNat cost
  steps_le_cost : steps ≤ cost
  cost_le_gas : cost ≤ gas.toNat
  memory_eq : state.machineState.memory = cursor.mem
  activeWords_eq : state.machineState.activeWords = cursor.aw
  returndata_eq : state.machineState.returnData = cursor.rdata
  accounts_eq : state.accountMap = cursor.world
  env_eq : state.executionEnv = env
  original_eq : state.σ₀ = start.σ₀

theorem CursorBound.toRD {fork code env gas start state cursor steps cost}
    (h : CursorBound fork code env gas start state cursor steps cost) :
    RDc fork code env gas start cursor steps cost :=
  RD.startWith (s := state) h.code_eq h.pc_eq h.stack_eq h.gas_eq h.steps_le_cost
    h.cost_le_gas h.trace h.memory_eq h.activeWords_eq h.returndata_eq h.accounts_eq
    h.env_eq h.original_eq

/-- Take the cursor observations directly from a single native state. -/
def Cursor.ofState (s : State) : Cursor :=
  ⟨s.machineState.pc, s.machineState.stack, s.machineState.memory, s.machineState.activeWords,
    s.machineState.returnData, s.accountMap⟩

/-- The six operands consumed by `DELEGATECALL`, in stack order. -/
structure DelegateCall where
  gasArg : UInt256
  target : UInt256
  inOffset : UInt256
  inSize : UInt256
  outOffset : UInt256
  outSize : UInt256

namespace DelegateCall

abbrev Outcome := AccountMap × UInt256 × Substate × Bool × ByteArray

def stack (a : DelegateCall) (tail : List UInt256) : List UInt256 :=
  a.gasArg :: a.target :: a.inOffset :: a.inSize :: a.outOffset :: a.outSize :: tail

abbrev targetAddress (a : DelegateCall) : AccountAddress := AccountAddress.ofUInt256 a.target

def expanded (s : State) : MachineState :=
  { s.machineState with
    gasAvailable := s.machineState.gasAvailable.subNat (memoryExpansionCost s .DELEGATECALL) }

def callCost (a : DelegateCall) (fork : Fork) (s : State) : Nat :=
  Ccall fork a.targetAddress s.executionEnv.codeOwner ⟨0⟩ a.gasArg s.accountMap
    (expanded s) s.substate

def childGas (a : DelegateCall) (fork : Fork) (s : State) : Nat :=
  Ccallgas fork a.targetAddress s.executionEnv.codeOwner ⟨0⟩ a.gasArg s.accountMap
    { expanded s with execLength := s.machineState.execLength + 1 } s.substate

/-- Run the target's selected code in the parent's storage and message context.
The same predecessor supplies the call cost, accrued substate, and original map. -/
def child (a : DelegateCall) (fork : Fork) (s : State) : Outcome :=
  let env := s.executionEnv
  Θ fork s.accountMap s.σ₀ (callSubstate fork s.accountMap a.targetAddress s.substate)
    env.source env.sender env.codeOwner (toExecute fork s.accountMap a.targetAddress)
    (UInt256.ofNat (a.childGas fork s)) (UInt256.ofNat env.gasPrice) ⟨0⟩ env.weiValue
    (s.machineState.memory.readWithPadding a.inOffset.toNat a.inSize.toNat)
    (env.depth + 1) env.header env.blobVersionedHashes env.blocks env.perm

def upfrontCost (a : DelegateCall) (fork : Fork) (s : State) : Nat :=
  memoryExpansionCost s .DELEGATECALL + a.callCost fork s

def charge (a : DelegateCall) (fork : Fork) (s : State) (gasLeft : UInt256) : Nat :=
  memoryExpansionCost s .DELEGATECALL + (a.callCost fork s - gasLeft.toNat)

def outCursor (a : DelegateCall) (cur : Cursor) (tail : List UInt256)
    (result : Outcome) : Cursor :=
  let output := result.2.2.2.2
  { pc := cur.pc + ⟨1⟩
    stack := (if result.2.2.2.1 then ⟨1⟩ else ⟨0⟩) :: tail
    mem := output.write 0 cur.mem a.outOffset.toNat (min a.outSize (UInt256.ofNat output.size)).toNat
    aw := UInt256.ofNat (MachineState.M (MachineState.M cur.aw.toNat a.inOffset.toNat a.inSize.toNat)
      a.outOffset.toNat a.outSize.toNat)
    rdata := output
    world := result.1 }

def update (a : DelegateCall) (fork : Fork) (s : State) (tail : List UInt256)
    (result : Outcome) : State :=
  let cur := a.outCursor (Cursor.ofState s) tail result
  { s with
    accountMap := cur.world
    substate := result.2.2.1
    machineState := { s.machineState with
      pc := cur.pc
      stack := cur.stack
      memory := cur.mem
      activeWords := cur.aw
      returnData := cur.rdata
      gasAvailable := (expanded s).gasAvailable.subNat (a.callCost fork s - result.2.1.toNat)
      execLength := s.machineState.execLength + 1 } }

/-- The local opcode step below the depth limit. Affordability is checked before
accounting for returned gas; full child output becomes returndata. -/
theorem xstep (a : DelegateCall) {fork : Fork} {code : ByteArray} {s : State}
    {tail : List UInt256} (hcode : s.executionEnv.code = code)
    (decoded : decode s.executionEnv.code s.machineState.pc = some (.DELEGATECALL, .none))
    (hstack : s.machineState.stack = a.stack tail)
    (depth : s.executionEnv.depth.val < 1024) (hov : tail.length + 1 ≤ 1024) :
    Xstep fork (D_J code 0) s =
      if s.machineState.gasAvailable.toNat < a.upfrontCost fork s then .error .OutOfGass
      else .ok (a.update fork s tail (a.child fork s), .none) := by
  rcases a with ⟨gasArg, target, inOffset, inSize, outOffset, outSize⟩
  change s.machineState.stack = gasArg :: target :: inOffset :: inSize :: outOffset :: outSize :: tail at hstack
  have depthLt : s.executionEnv.depth < 1024 := depth
  have depthNe : (s.executionEnv.depth == 1024) = false :=
    beq_eq_false_iff_ne.mpr (ne_of_lt depthLt)
  have fits : ¬ (gasArg :: target :: inOffset :: inSize :: outOffset :: outSize :: tail).length
      - 6 + 1 > 1024 := by
    simp only [List.length_cons]
    omega
  let a : DelegateCall := ⟨gasArg, target, inOffset, inSize, outOffset, outSize⟩
  let result := a.child fork s
  let next := a.update fork s tail result
  rw [← hcode, step_delegatecall s decoded]
  have zeroLe : ∀ b : UInt256, (⟨0⟩ : UInt256) ≤ b := fun _ => Fin.zero_le _
  have notLtZero : ∀ b : UInt256, ¬ b < (⟨0⟩ : UInt256) := fun _ => Fin.not_lt_zero _
  simp only [hstack, fits, zeroLe, notLtZero, depthLt, depthNe, and_true, if_true, if_false,
    decide_false, Bool.or_false, AccountAddress.ofUInt256_ofNat]
  rw [collapse_two_stage]
  simp only [← hstack]
  change (if s.machineState.gasAvailable.toNat < a.upfrontCost fork s then
      Except.error ExecutionException.OutOfGass
    else Except.ok ({ next with
      machineState.stack := (if !result.2.2.2.1 then ⟨0⟩ else ⟨1⟩) :: tail }, none)) =
    (if s.machineState.gasAvailable.toNat < a.upfrontCost fork s then
      Except.error ExecutionException.OutOfGass else Except.ok (next, none))
  cases ok : result.2.2.2.1 <;> simp [next, update, outCursor, ok]

/-- Both witnesses of an exact local step, bound to the same eventual-result
equality. Use `after` to continue from `next` without re-opening an `RD` existential. -/
structure Step (a : DelegateCall) (fork : Fork) (code : ByteArray) (env : ExecutionEnv)
    (gas : Sat256) (start s next : State) (cur : Cursor) (steps cost : Nat)
    (tail : List UInt256) (result : Outcome) : Prop where
  before : CursorBound fork code env gas start s cur steps cost
  operands_eq : s.machineState.stack = a.stack tail
  child_eq : result = a.child fork s
  next_eq : next = a.update fork s tail result
  step : Xstep fork (D_J code 0) s = .ok (next, .none)
  after : CursorBound fork code env gas start next (a.outCursor cur tail result)
    (steps + 1) (cost + a.charge fork s result.2.1)
  substate_eq : next.substate = result.2.2.1
  execLength_eq : next.machineState.execLength = s.machineState.execLength + 1
  affordable : cost + a.upfrontCost fork s ≤ gas.toNat
  returnedGas_le : result.2.1.toNat ≤ (UInt256.ofNat (a.childGas fork s)).toNat
  output_fits : result.2.2.2.2.size < UInt256.size

/-- Continue a specific predecessor when the **upfront** cost is affordable.
The resulting `CursorBound` retains the exact successor, including its substate. -/
theorem funded (a : DelegateCall) {fork code env gas start s cur steps cost tail}
    (pre : CursorBound fork code env gas start s cur steps cost)
    (hstack : cur.stack = a.stack tail) (hdec : decode code cur.pc = some (.DELEGATECALL, .none))
    (depth : env.depth.val < 1024) (hov : tail.length + 1 ≤ 1024)
    (enough : cost + a.upfrontCost fork s ≤ gas.toNat) :
    let result := a.child fork s
    let next := a.update fork s tail result
    a.Step fork code env gas start s next cur steps cost tail result := by
  dsimp only
  let result := a.child fork s
  let next := a.update fork s tail result
  have decoded : decode s.executionEnv.code s.machineState.pc = some (.DELEGATECALL, .none) := by
    rwa [pre.code_eq, pre.pc_eq]
  have hstep := a.xstep (fork := fork) pre.code_eq decoded (pre.stack_eq.trans hstack) (pre.env_eq ▸ depth) hov
  have hcharged : a.charge fork s result.2.1 ≤ a.upfrontCost fork s :=
    Nat.add_le_add_left (Nat.sub_le _ _) _
  have hret : result.2.1.toNat ≤ (UInt256.ofNat (a.childGas fork s)).toNat :=
    Theta_returnedGas_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hword : (UInt256.ofNat (a.childGas fork s)).toNat ≤ a.childGas fork s := Nat.mod_le _ _
  let extra := Cextra fork a.targetAddress s.executionEnv.codeOwner ⟨0⟩ s.accountMap s.substate
  have hcost : a.callCost fork s = a.childGas fork s + extra := rfl
  have hce : 1 ≤ extra := by
    have access : 1 ≤ Caccess a.targetAddress s.substate := by unfold Caccess; split <;> decide
    change 1 ≤ Caccess a.targetAddress s.substate + _ + _ + _
    omega
  have hpos : 1 ≤ a.charge fork s result.2.1 := by unfold charge; omega
  have valid : ¬ s.machineState.gasAvailable.toNat < a.upfrontCost fork s := by
    rw [pre.gas_eq, Sat256.subNat_toNat]
    omega
  have hnextGas : next.machineState.gasAvailable = gas.subNat (cost + a.charge fork s result.2.1) := by
    change (s.machineState.gasAvailable.subNat (memoryExpansionCost s .DELEGATECALL)).subNat
      (a.callCost fork s - result.2.1.toNat) = _
    rw [pre.gas_eq, Sat256.subNat_sub_add_of_sub_sub, Sat256.subNat_sub_add_of_sub_sub] <;> rfl
  have htrace := pre.trace.trans (stepContinue pre.gas_eq hstep pre.steps_le_cost enough)
  have after : CursorBound fork code env gas start next (a.outCursor cur tail result)
      (steps + 1) (cost + a.charge fork s result.2.1) := by
    have hk := pre.steps_le_cost
    refine ⟨htrace, pre.code_eq, ?_, rfl, hnextGas, by omega, by omega, ?_, ?_, rfl, rfl,
      pre.env_eq, pre.original_eq⟩
    · change s.machineState.pc + _ = cur.pc + _
      rw [pre.pc_eq]
    · change result.2.2.2.2.write 0 s.machineState.memory _ _ =
        result.2.2.2.2.write 0 cur.mem _ _
      rw [pre.memory_eq]
    · change UInt256.ofNat (MachineState.M
        (MachineState.M s.machineState.activeWords.toNat a.inOffset.toNat a.inSize.toNat)
        a.outOffset.toNat a.outSize.toNat) = _
      rw [pre.activeWords_eq] <;> rfl
  refine ⟨pre, pre.stack_eq.trans hstack, rfl, rfl, by simpa only [if_neg valid] using hstep,
    after, rfl, rfl, enough, hret, ?_⟩
  exact Theta_returnData_size_lt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (readWithPadding_size_lt_uint256_of_word _ a.inOffset a.inSize)

/-- An exact `DELEGATECALL` on an actual prefix of the entry execution. The
child can fail; this certificate makes no claim about the parent's suffix. -/
structure Occurred (a : DelegateCall) (fork : Fork) (code : ByteArray) (env : ExecutionEnv)
    (gas : Sat256) (start s next : State) (cur : Cursor) (steps cost : Nat)
    (tail : List UInt256) (result : Outcome) : Prop where
  entryGas : start.machineState.gasAvailable = gas
  reached : Reached fork (D_J code 0) steps (gas.toNat + 1) start (gas.toNat + 1 - steps) s
  decoded : decode s.executionEnv.code s.machineState.pc = some (.DELEGATECALL, .none)
  localStep : a.Step fork code env gas start s next cur steps cost tail result

/-- Execute the funded, below-depth-limit rule at a reached predecessor.
Build the continuation equality from the prefix, not from an endpoint check. -/
theorem fundedAt (a : DelegateCall) {fork code gas start s steps cost tail}
    (path : Reached fork (D_J code 0) steps (gas.toNat + 1) start (gas.toNat + 1 - steps) s)
    (installed : start.executionEnv.code = code)
    (entryGas : start.machineState.gasAvailable = gas)
    (charged : s.machineState.gasAvailable = gas.subNat cost) (steps_le_cost : steps ≤ cost)
    (decoded : decode s.executionEnv.code s.machineState.pc = some (.DELEGATECALL, .none))
    (operands : s.machineState.stack = a.stack tail)
    (depth : s.executionEnv.depth.val < 1024) (fits : tail.length + 1 ≤ 1024)
    (enough : cost + a.upfrontCost fork s ≤ gas.toNat) :
    let result := a.child fork s
    let next := a.update fork s tail result
    a.Occurred fork code start.executionEnv gas start s next (Cursor.ofState s) steps cost tail result := by
  have env := path.environment
  have codeAt : s.executionEnv.code = code := (congrArg ExecutionEnv.code env).symm.trans installed
  have pre : CursorBound fork code start.executionEnv gas start s (Cursor.ofState s) steps cost :=
    ⟨path.continuation, codeAt, rfl, rfl, charged, steps_le_cost, by omega, rfl, rfl, rfl, rfl,
      env.symm, path.original⟩
  refine ⟨entryGas, path, decoded, a.funded pre operands ?_ (env.symm ▸ depth) fits enough⟩
  simpa only [Cursor.ofState, codeAt] using decoded

/-- Advance the entry prefix to the very successor certified by `localStep`. -/
theorem Occurred.nextReached {a : DelegateCall} {gas : Sat256}
    {fork code env start s next cur steps cost tail result}
    (h : a.Occurred fork code env gas start s next cur steps cost tail result) :
    Reached fork (D_J code 0) (steps + 1) (gas.toNat + 1) start (gas.toNat + 1 - (steps + 1)) next := by
  have room : 0 < gas.toNat + 1 - steps := by
    have := h.localStep.before.steps_le_cost
    have := h.localStep.before.cost_le_gas
    omega
  simpa only [Nat.sub_sub] using h.reached.advance room h.localStep.step

end DelegateCall

/-- Advance `RDc` with an exact DELEGATECALL witness, or report whole-run OOG.
The continued cursor is the same state returned by `Xstep`. -/
theorem RD.delegatecallExact {fork code env gas start cur steps cost} {a : DelegateCall}
    {tail : List UInt256} (h : RDc fork code env gas start cur steps cost)
    (hstack : cur.stack = a.stack tail) (hdec : decode code cur.pc = some (.DELEGATECALL, .none))
    (depth : env.depth.val < 1024) (hov : tail.length + 1 ≤ 1024) :
    X fork (gas.toNat + 1) (D_J code 0) start = .error .OutOfGass ∨
    ∃ (s next : State) (result : DelegateCall.Outcome),
      a.Step fork code env gas start s next cur steps cost tail result := by
  rcases h with oog | ⟨s, trace, hcode, hpc, hstk, hgas, hk, hcost, hmem, haw, hrdata, hworld, henv, hσ₀⟩
  · exact Or.inl oog
  · have pre : CursorBound fork code env gas start s cur steps cost :=
      ⟨trace, hcode, hpc, hstk, hgas, hk, hcost, hmem, haw, hrdata, hworld, henv, hσ₀⟩
    by_cases enough : cost + a.upfrontCost fork s ≤ gas.toNat
    · exact Or.inr ⟨s, _, _, a.funded pre hstack hdec depth hov enough⟩
    · have decoded : decode s.executionEnv.code s.machineState.pc = some (.DELEGATECALL, .none) := by
        rwa [hcode, hpc]
      have step := a.xstep (fork := fork) hcode decoded (hstk.trans hstack) (henv ▸ depth) hov
      exact Or.inl (trace.trans (stepOOG hgas step hk hcost (by omega)))

/-- Compatibility wrapper for the reached-or-OOG fold. To keep the exact
predecessor and successor in scope, use `RD.delegatecallExact` instead. -/
theorem RD.delegatecall {fork : Fork} {code : ByteArray} {ee : ExecutionEnv} {g : Sat256}
    {s0 : State} {pc aw : UInt256} {mem rdata : ByteArray} {σ : AccountMap} {k C : Nat}
    {gasArg target inOffset inSize outOffset outSize : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (gasArg :: target :: inOffset :: inSize :: outOffset :: outSize :: t)
      mem aw rdata σ k C)
    (hdec : decode code pc = some (.DELEGATECALL, .none))
    (hdepth : ee.depth.val < 1024) (hov : t.length + 1 ≤ 1024) :
    X fork (g.toNat + 1) (D_J code 0) s0 = .error .OutOfGass ∨
    ∃ (s : State) (σ' : AccountMap) (gasLeft : UInt256) (A' : Substate) (z : Bool)
        (o : ByteArray),
      let tAddr := AccountAddress.ofUInt256 target
      let mc := memoryExpansionCost s .DELEGATECALL
      let μ := {s.machineState with gasAvailable := s.machineState.gasAvailable.subNat mc}
      let gc := Ccall fork tAddr ee.codeOwner ⟨0⟩ gasArg σ μ s.substate
      let G := Ccallgas fork tAddr ee.codeOwner ⟨0⟩ gasArg σ
        {μ with execLength := μ.execLength + 1} s.substate
      X fork (g.toNat + 1) (D_J code 0) s0 = X fork (g.toNat + 1 - k) (D_J code 0) s ∧
      (σ', gasLeft, A', z, o) =
        Θ fork σ s0.σ₀ (callSubstate fork σ tAddr s.substate) ee.source ee.sender ee.codeOwner
          (toExecute fork σ tAddr) (UInt256.ofNat G) (UInt256.ofNat ee.gasPrice) ⟨0⟩ ee.weiValue
          (mem.readWithPadding inOffset.toNat inSize.toNat) (ee.depth + 1) ee.header
          ee.blobVersionedHashes ee.blocks ee.perm ∧
      (∃ next : State, Xstep fork (D_J code 0) s = .ok (next, .none) ∧
        next.substate = A' ∧
        X fork (g.toNat + 1) (D_J code 0) s0 = X fork (g.toNat + 1 - (k + 1)) (D_J code 0) next) ∧
      RD fork code ee g s0 (pc + ⟨1⟩) ((if z then ⟨1⟩ else ⟨0⟩) :: t)
        (o.write 0 mem outOffset.toNat (min outSize (UInt256.ofNat o.size)).toNat)
        (UInt256.ofNat (MachineState.M (MachineState.M aw.toNat inOffset.toNat inSize.toNat)
          outOffset.toNat outSize.toNat)) o σ' (k + 1) (C + (mc + (gc - gasLeft.toNat))) ∧
      o.size < UInt256.size := by
  let a : DelegateCall := ⟨gasArg, target, inOffset, inSize, outOffset, outSize⟩
  let cur : Cursor := ⟨pc, a.stack t, mem, aw, rdata, σ⟩
  have reached : RDc fork code ee g s0 cur k C := h
  rcases RD.delegatecallExact (a := a) (tail := t) reached rfl hdec hdepth hov with oog | ⟨s, next, result, exactStep⟩
  · exact Or.inl oog
  · rcases result with ⟨post, gasLeft, accrued, ok, output⟩
    have hacc : s.accountMap = σ := exactStep.before.accounts_eq
    have hee : s.executionEnv = ee := exactStep.before.env_eq
    have hmem : s.machineState.memory = mem := exactStep.before.memory_eq
    have hσ₀ : s.σ₀ = s0.σ₀ := exactStep.before.original_eq
    refine Or.inr ⟨s, post, gasLeft, accrued, ok, output, exactStep.before.trace,
      ?_, ⟨next, exactStep.step, exactStep.substate_eq, exactStep.after.trace⟩, ?_, exactStep.output_fits⟩
    · simpa only [DelegateCall.child, DelegateCall.childGas, DelegateCall.expanded,
        DelegateCall.targetAddress, a, hacc, hee, hmem, hσ₀] using exactStep.child_eq
    · simpa only [RDc, DelegateCall.outCursor, DelegateCall.charge, DelegateCall.callCost,
        DelegateCall.expanded, DelegateCall.targetAddress, a, cur, hacc, hee]
        using exactStep.after.toRD

end Reasoning.Reach
