import Reasoning.Stepping
import Reasoning.Memory
import Ethereum.Theory.ReturnDataBound

variable {fork : Ethereum.Fork} {logs : Ethereum.LogSeries}

/-!
# Reach — a reusable symbolic straight-line execution abstraction

`RD code ee g s0 pc stk mem aw rdata acc k C logs` ("**R**eached **D**isjunction") is the
**segment invariant** the straight-line proofs carry, packaged as a single `Prop`:

> either the whole run `X (g+1) … s0` already ran out of gas, **or** there is a
> cursor state `s` reached after `k` steps / `C` gas, sitting at `pc` with stack
> `stk`, memory `mem`, active words `aw`, accounts `acc`, log series `logs`, with `k ≤ C ≤ g`.

`logs` defaults to the logs of `s0`, which a segment keeps until its first `LOG*` or call.

This is *exactly* the conclusion shape of the hand-written segment lemmas it replaced, with the
existential step/gas counters `k' C'` pulled out as explicit indices.  Each opcode becomes a
forward **implication** combinator
`RD … pc stkᵢₙ … k C → decode … → RD … (pc+1) stkₒᵤₜ … (k+1) (C+cost)`; chaining is
ordinary function application (`r.jumpdest …  |>.swap1 …`), the out-of-gas case
threads itself inside the `Prop`, and `RD.conclude` repackages the indices back into
the `∃ k' C'` form the segment lemmas state.

Built on `Reasoning.Theory`
(`stepContinue`/`stepOOG`, `toNat_sub_ofNat`) and `Reasoning.Stepping` (the
`st_op` successors + `<op>_xstep` lemmas).  Straight-line only; control flow stays
ordinary Lean and composes by `RD` transitivity at the call site.
-/


/-

TODO: remove redundant arguments from `RD` and pack remaining as `cursor`.
-/
open Stele ABI Ethereum Ethereum.EVM

namespace Reasoning.Reach

/-- A memory read whose length comes from an EVM word fits in `UInt256`.
    This bound does not depend on the gas available to the call. -/
theorem readWithPadding_size_lt_uint256_of_word
    (mem : ByteArray) (offset length : UInt256) :
    (mem.readWithPadding offset.toNat length.toNat).size < UInt256.size :=
  Nat.lt_of_le_of_lt
    (Ethereum.EVM.ByteArray.readWithPadding_size_le mem offset.toNat length.toNat)
    length.val.isLt

open Reasoning.Theory

/-- `MachineState.M` lifted to EVM words, including the word conversion used by gas accounting. -/
abbrev M (aw off len : UInt256) : UInt256 :=
  UInt256.ofNat (MachineState.M aw.toNat off.toNat len.toNat)

def memLoad (a : UInt256) (m : ByteArray) : UInt256 :=
  if a.toNat ≥ m.size then ⟨0⟩
  else UInt256.ofNat (fromByteArrayBigEndian (m.readWithPadding a.toNat 32))

def keccakWord (a b : UInt256) (m : ByteArray) : UInt256 :=
  UInt256.ofNat (fromByteArrayBigEndian (KEC (m.readWithPadding a.toNat b.toNat)))

def memExpansionCost (aw start size : UInt256) : ℕ :=
  Cₘ (M aw start size) - Cₘ aw

/-- `MachineState.M` for `MCOPY`, whose expansion covers the destination and the source range:
    `max dst src`. -/
abbrev Mmcopy (aw dst src len : UInt256) : UInt256 :=
  UInt256.ofNat (MachineState.M aw.toNat (max dst.toNat src.toNat) len.toNat)

def mcopyExpansionCost (aw dst src len : UInt256) : ℕ :=
  Cₘ (Mmcopy aw dst src len) - Cₘ aw

set_option maxRecDepth 10000

/-- The reached-or-out-of-gas segment invariant.  `mem`/`aw`/`acc` are carried as
    absolute values (initialised at `start` to the input state's), so a relative
    preservation clause like `s'.memory = s.memory` falls out at `conclude`.
    The cursor keeps the initial account map `σ₀`, which `Θ` reads during a call. -/
def RD (fork : Ethereum.Fork) (code : ByteArray) (ee : ExecutionEnv) (g : Sat256) (s0 : State)
    (pc : UInt256) (stk : List UInt256) (mem : ByteArray) (aw : UInt256) (rdata : ByteArray)
    (acc : AccountMap) (k C : ℕ) (logs : LogSeries := s0.substate.logSeries) : Prop :=
  X fork (g.toNat + 1) (D_J code 0) s0 = .error .OutOfGass
  ∨ ∃ s : State,
      X fork (g.toNat + 1) (D_J code 0) s0 = X fork (g.toNat + 1 - k) (D_J code 0) s
    ∧ s.executionEnv.code = code
    ∧ s.machineState.pc = pc
    ∧ s.machineState.stack = stk
    ∧ s.machineState.gasAvailable = g.subNat C
    ∧ k ≤ C ∧ C ≤ g.toNat
    ∧ s.machineState.memory = mem ∧ s.machineState.activeWords = aw ∧ s.machineState.returnData = rdata
    ∧ s.accountMap = acc
    ∧ s.executionEnv = ee
    ∧ s.σ₀ = s0.σ₀ ∧ s.substate.logSeries = logs

/-- The EVM **reach-cursor**: the six fields `RD` pins on the underlying `State` at a program point —
    the transient machine state `pc`/`stack`/`mem`/`aw`/`rdata`, plus the account map.  `RDc` below is `RD` indexed by a
    `Cursor` instead of six loose arguments. -/
structure Cursor where
  pc    : UInt256
  stack : List UInt256
  mem   : ByteArray
  aw    : UInt256
  rdata : ByteArray
  world : AccountMap

/-- `RD` indexed by a `Cursor` rather than six positional fields. -/
def RDc (fork : Ethereum.Fork) (code : ByteArray) (ee : ExecutionEnv) (g : Sat256) (s0 : State)
    (cur : Cursor) (k C : ℕ) (logs : LogSeries := s0.substate.logSeries) : Prop :=
  RD fork code ee g s0 cur.pc cur.stack cur.mem cur.aw cur.rdata cur.world k C logs

/-- Inject the current cursor state into the invariant.  `mem`/`aw`/`acc` are
    pinned to the input state's values; the trace's preservation clauses are then
    `= s.machineState.memory` etc. for free. -/
theorem RD.start {code : ByteArray} {g : Sat256} {s0 s : State} {k C : ℕ}
    {pc : UInt256} {stk : List UInt256}
    (hcode : s.executionEnv.code = code)
    (hpc : s.machineState.pc = pc) (hstk : s.machineState.stack = stk)
    (hgas : s.machineState.gasAvailable = g.subNat C) (hk : k ≤ C) (hC : C ≤ g.toNat)
    (hX : X fork (g.toNat + 1) (D_J code 0) s0 = X fork (g.toNat + 1 - k) (D_J code 0) s)
    (hσ₀ : s.σ₀ = s0.σ₀) :
    RD fork code s.executionEnv g s0 pc stk s.machineState.memory s.machineState.activeWords
       s.machineState.returnData s.accountMap k C s.substate.logSeries := by
  unfold RD
  exact Or.inr ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, rfl, rfl, rfl, rfl, rfl, hσ₀, rfl⟩

/-- Like `start`, but the carried `mem`/`aw`/`acc` are *given* values related to the
    cursor by equations (rather than pinned to the cursor's own fields).  This is what
    re-enters the fold after an internal sub-routine call: pass the sub-call's exit
    state together with its preservation facts composed back to the original input
    (`hsub.trans horig`), so the suffix keeps carrying the original `s.memory` etc. -/
theorem RD.startWith {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 s : State} {k C : ℕ}
    {pc : UInt256} {stk : List UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap}
    (hcode : s.executionEnv.code = code)
    (hpc : s.machineState.pc = pc) (hstk : s.machineState.stack = stk)
    (hgas : s.machineState.gasAvailable = g.subNat C) (hk : k ≤ C) (hC : C ≤ g.toNat)
    (hX : X fork (g.toNat + 1) (D_J code 0) s0 = X fork (g.toNat + 1 - k) (D_J code 0) s)
    (hmem : s.machineState.memory = mem)
    (haw : s.machineState.activeWords = aw)
    (hrdata : s.machineState.returnData = rdata)
    (hacc : s.accountMap = acc)
    (hee : s.executionEnv = ee) (hσ₀ : s.σ₀ = s0.σ₀) (hlogs : s.substate.logSeries = logs) :
    RD fork code ee g s0 pc stk mem aw rdata acc k C logs := by
  unfold RD
  exact Or.inr ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀, hlogs⟩

/-- Open the `RD` fold at a transaction's `initState`: the entry cursor at pc 0 with an empty stack,
    empty memory / return-data, zero active words, gas fully available (`C = 0`), and account map
    `σ`.  Every contract (runtime or constructor) begins its `evm_run` chain here;
    supersedes the hand-written `RD.start (s := initState …)` setup. -/
theorem RD.initState {code : ByteArray}
    {σ σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv} {g : Sat256}
    (hcode : I.code = code) :
    RD fork code I g (Reasoning.Theory.initState σ σ₀ g A I) ⟨0⟩ []
      ByteArray.empty (UInt256.ofNat 0) ByteArray.empty σ 0 0 := by
  apply RD.start (s0 := Reasoning.Theory.initState σ σ₀ g A I)
    (s := Reasoning.Theory.initState σ σ₀ g A I) (code := code) (g := g)
  · simp [Reasoning.Theory.initState, hcode]
  · simp [Reasoning.Theory.initState]; rfl
  · simp [Reasoning.Theory.initState]; rfl
  · simp [Reasoning.Theory.initState]
  · omega
  · omega
  · simp
  · rfl

/-- Repackage the invariant into the `∃ k' C' s'` conclusion the segment lemmas
    state (the explicit step/gas indices become the existential witnesses). -/
theorem RD.conclude {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {stk : List UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    (h : RD fork code ee g s0 pc stk mem aw rdata acc k C logs) :
    X fork (g.toNat + 1) (D_J code 0) s0 = .error .OutOfGass
    ∨ ∃ (k' C' : ℕ) (s' : State),
        X fork (g.toNat + 1) (D_J code 0) s0 = X fork (g.toNat + 1 - k') (D_J code 0) s'
      ∧ s'.executionEnv.code = code ∧ s'.machineState.pc = pc
      ∧ s'.machineState.stack = stk
      ∧ s'.machineState.gasAvailable = g.subNat C' ∧ k' ≤ C' ∧ C' ≤ g.toNat
      ∧ s'.machineState.memory = mem
      ∧ s'.machineState.activeWords = aw
      ∧ s'.machineState.returnData = rdata
      ∧ s'.accountMap = acc := by
  unfold RD at h
  rcases h with hoog | ⟨s', hX, hc, hp, hstk, hg, hkC, hCg, hm, ha, hrd, hacc, _hee, _hσ₀⟩
  · exact Or.inl hoog
  · exact Or.inr ⟨k, C, s', hX, hc, hp, hstk, hg, hkC, hCg, hm, ha, hrd, hacc⟩

theorem RD.pack {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {stk : List UInt256} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {acc : AccountMap} {k C : ℕ}
    (h : RD fork code ee g s0 pc stk mem aw rdata acc k C logs) :
    ∃ k' C', RD fork code ee g s0 pc stk mem aw rdata acc k' C' logs :=
  ⟨k, C, h⟩

/-- Reindex a reached cursor by a proved program-counter equality. Generated summaries use this
once at the end of a concrete fallthrough segment, avoiding a visible chain of `UInt256` additions
without asking the individual opcode rules to change their natural successor form. -/
theorem RD.normalizePC {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc pc' : UInt256} {stk : List UInt256} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {acc : AccountMap} {k C : ℕ}
    (h : RD fork code ee g s0 pc stk mem aw rdata acc k C logs) (hpc : pc = pc') :
    RD fork code ee g s0 pc' stk mem aw rdata acc k C logs := by
  subst pc'
  exact h

/-- Change only the presentation of the step/gas counters.  Generated deterministic summaries
use this once, at the end of a block, with arithmetic equalities discharged by `omega`; this
collapses the long left-associated chains of additions produced by repeated steppers. -/
theorem RD.normalizeCounters {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {stk : List UInt256} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {acc : AccountMap}
    {k C k' C' : ℕ}
    (h : RD fork code ee g s0 pc stk mem aw rdata acc k C logs)
    (hk : k = k') (hC : C = C') :
    RD fork code ee g s0 pc stk mem aw rdata acc k' C' logs := by
  subst k'
  subst C'
  exact h

/-! ## Per-opcode combinators (continue steps)

Each rcases the incoming invariant; if it is already out-of-gas, propagate; else
re-derive the `<op>_xstep` fact about the exposed cursor `s`, split on whether the
gas suffices, and either return out-of-gas (`stepOOG`) or advance (`stepContinue`)
with a freshly-built successor.  `mem`/`aw`/`acc` ride along untouched (none of
these opcodes touch memory or accounts).

The `stSwap`-family (`SWAP*`/`DUP2-6`) and the `stBinop`-family (`EQ/LT/SLT/SHR/SUB/ADD`)
share their entire post-`rcases` body, so each is factored through one helper
(`RD.stepSwap`/`RD.stepBinop`) that takes the opcode's `Xstep` fact as a `∀`-closure
fired on the exposed cursor. -/

/-- Common tail for a cost-3, pc+1 `stSwap`-family step (`SWAP*`, `DUP2-6`). -/
theorem RD.stepSwap {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {stkIn stkOut : List UInt256}
    (h : RD fork code ee g s0 pc stkIn mem aw rdata acc k C logs)
    (hstep : ∀ s : State, s.executionEnv.code = code → s.machineState.pc = pc →
        s.machineState.stack = stkIn →
        Xstep fork (D_J code 0) s =
          if s.machineState.gasAvailable.toNat < 3 then .error .OutOfGass
          else .ok (stSwap s stkOut, .none)) :
    RD fork code ee g s0 (pc + ⟨1⟩) stkOut mem aw rdata acc (k + 1) (C + 3) logs := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact Or.inl hoog
  · have st := hstep s hcode hpc hstk
    by_cases gg : g.toNat < C + 3
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · refine Or.inr ⟨stSwap s stkOut,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stSwap]; exact hcode
      · simp only [stSwap]; rw [hpc]
      · rfl
      · simp only [stSwap]; rw [hgas, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stSwap]; exact hmem
      · simp only [stSwap]; exact haw
      · simp only [stSwap]; exact hrdata
      · simp only [stSwap]; exact hacc
      · exact hee
      · exact hσ₀

/-- Common tail for a cost-3, pc+1 `stBinop`-family step (`EQ/LT/SLT/SHR/SUB/ADD`):
    pops two, pushes the result `res`. -/
theorem RD.stepBinop {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b res : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: t) mem aw rdata acc k C logs)
    (hstep : ∀ s : State, s.executionEnv.code = code → s.machineState.pc = pc →
        s.machineState.stack = a :: b :: t →
        Xstep fork (D_J code 0) s =
          if s.machineState.gasAvailable.toNat < 3 then .error .OutOfGass
          else .ok (stBinop s res t, .none)) :
    RD fork code ee g s0 (pc + ⟨1⟩) (res :: t) mem aw rdata acc (k + 1) (C + 3) logs := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact Or.inl hoog
  · have st := hstep s hcode hpc hstk
    by_cases gg : g.toNat < C + 3
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · refine Or.inr ⟨stBinop s res t,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stBinop]; exact hcode
      · simp only [stBinop]; rw [hpc]
      · rfl
      · simp only [stBinop]; rw [hgas, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stBinop]; exact hmem
      · simp only [stBinop]; exact haw
      · simp only [stBinop]; exact hrdata
      · simp only [stBinop]; exact hacc
      · exact hee
      · exact hσ₀

/-- The cost-5 analogue of `RD.stepBinop` (`stBinop5` successor), shared by `MOD`/`MUL`/`DIV`. -/
theorem RD.stepBinop5 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b res : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: t) mem aw rdata acc k C logs)
    (hstep : ∀ s : State, s.executionEnv.code = code → s.machineState.pc = pc →
        s.machineState.stack = a :: b :: t →
        Xstep fork (D_J code 0) s =
          if s.machineState.gasAvailable.toNat < 5 then .error .OutOfGass
          else .ok (stBinop5 s res t, .none)) :
    RD fork code ee g s0 (pc + ⟨1⟩) (res :: t) mem aw rdata acc (k + 1) (C + 5) logs := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact Or.inl hoog
  · have st := hstep s hcode hpc hstk
    by_cases gg : g.toNat < C + 5
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · refine Or.inr ⟨stBinop5 s res t,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stBinop5]; exact hcode
      · simp only [stBinop5]; rw [hpc]
      · rfl
      · simp only [stBinop5]; rw [hgas, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stBinop5]; exact hmem
      · simp only [stBinop5]; exact haw
      · simp only [stBinop5]; exact hrdata
      · simp only [stBinop5]; exact hacc
      · exact hee
      · exact hσ₀

/-- Generic ternary-arithmetic step (cost `Gmid = 8`, pc += 1): `ADDMOD` / `MULMOD`. -/
theorem RD.stepTriop8 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c res : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: c :: t) mem aw rdata acc k C logs)
    (hstep : ∀ s : State, s.executionEnv.code = code → s.machineState.pc = pc →
        s.machineState.stack = a :: b :: c :: t →
        Xstep fork (D_J code 0) s =
          if s.machineState.gasAvailable.toNat < 8 then .error .OutOfGass
          else .ok (stTriop8 s res t, .none)) :
    RD fork code ee g s0 (pc + ⟨1⟩) (res :: t) mem aw rdata acc (k + 1) (C + 8) logs := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact Or.inl hoog
  · have st := hstep s hcode hpc hstk
    by_cases gg : g.toNat < C + 8
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · refine Or.inr ⟨stTriop8 s res t,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stTriop8]; exact hcode
      · simp only [stTriop8]; rw [hpc]
      · rfl
      · simp only [stTriop8]; rw [hgas, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stTriop8]; exact hmem
      · simp only [stTriop8]; exact haw
      · simp only [stTriop8]; exact hrdata
      · simp only [stTriop8]; exact hacc
      · exact hee
      · exact hσ₀

theorem RD.jumpdest {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {stk : List UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    (h : RD fork code ee g s0 pc stk mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.JUMPDEST, .none))
    (hov : stk.length ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) stk mem aw rdata acc (k + 1) (C + 1) logs := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact Or.inl hoog
  · have st := jumpdest_xstep (fork := fork) hcode hpc hdec (by rw [hstk]; exact hov)
    by_cases gg : g.toNat < C + 1
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · refine Or.inr ⟨stJumpdest s,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stJumpdest]; exact hcode
      · simp only [stJumpdest]; rw [hpc]
      · simp only [stJumpdest]; exact hstk
      · simp only [stJumpdest]; rw [hgas, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stJumpdest]; exact hmem
      · simp only [stJumpdest]; exact haw
      · simp only [stJumpdest]; exact hrdata
      · simp only [stJumpdest]; exact hacc
      · exact hee
      · exact hσ₀

theorem RD.push0 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {stk : List UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    (h : RD fork code ee g s0 pc stk mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.PUSH0, .none))
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (⟨0⟩ :: stk) mem aw rdata acc (k + 1) (C + 2) logs := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact Or.inl hoog
  · have st := push0_xstep (fork := fork) hcode hpc hdec hstk hov
    by_cases gg : g.toNat < C + 2
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · refine Or.inr ⟨stPush0 s,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stPush0]; exact hcode
      · simp only [stPush0]; rw [hpc]
      · simp only [stPush0]; rw [hstk]
      · simp only [stPush0]; rw [hgas, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stPush0]; exact hmem
      · simp only [stPush0]; exact haw
      · simp only [stPush0]; exact hrdata
      · simp only [stPush0]; exact hacc
      · exact hee
      · exact hσ₀

theorem RD.push1 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {stk : List UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    (h : RD fork code ee g s0 pc stk mem aw rdata acc k C logs) (argv : UInt256)
    (hdec : decode code pc = some (.Push .PUSH1, some (argv, 1)))
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + UInt256.ofNat 2) (argv :: stk) mem aw rdata acc (k + 1) (C + 3) logs := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact Or.inl hoog
  · have st := push1_xstep (fork := fork) hcode hpc hdec hstk hov
    by_cases gg : g.toNat < C + 3
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · refine Or.inr ⟨stPush1 s argv,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stPush1]; exact hcode
      · simp only [stPush1]; rw [hpc]
      · simp only [stPush1]; rw [hstk]
      · simp only [stPush1]; rw [hgas, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stPush1]; exact hmem
      · simp only [stPush1]; exact haw
      · simp only [stPush1]; exact hrdata
      · simp only [stPush1]; exact hacc
      · exact hee
      · exact hσ₀

theorem RD.push4 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {stk : List UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    (h : RD fork code ee g s0 pc stk mem aw rdata acc k C logs) (argv : UInt256)
    (hdec : decode code pc = some (.Push .PUSH4, some (argv, 4)))
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + UInt256.ofNat 5) (argv :: stk) mem aw rdata acc (k + 1) (C + 3) logs := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact Or.inl hoog
  · have st := push4_xstep (fork := fork) hcode hpc hdec hstk hov
    by_cases gg : g.toNat < C + 3
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · refine Or.inr ⟨stPush4 s argv,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stPush4]; exact hcode
      · simp only [stPush4]; rw [hpc]
      · simp only [stPush4]; rw [hstk]
      · simp only [stPush4]; rw [hgas, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stPush4]; exact hmem
      · simp only [stPush4]; exact haw
      · simp only [stPush4]; exact hrdata
      · simp only [stPush4]; exact hacc
      · exact hee
      · exact hσ₀

theorem RD.push20 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {stk : List UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    (h : RD fork code ee g s0 pc stk mem aw rdata acc k C logs) (argv : UInt256)
    (hdec : decode code pc = some (.Push .PUSH20, some (argv, 20)))
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + UInt256.ofNat 21) (argv :: stk) mem aw rdata acc (k + 1) (C + 3) logs := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact Or.inl hoog
  · have st := push20_xstep (fork := fork) hcode hpc hdec hstk hov
    by_cases gg : g.toNat < C + 3
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · refine Or.inr ⟨stPush20 s argv,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stPush20]; exact hcode
      · simp only [stPush20]; rw [hpc]
      · simp only [stPush20]; rw [hstk]
      · simp only [stPush20]; rw [hgas, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stPush20]; exact hmem
      · simp only [stPush20]; exact haw
      · simp only [stPush20]; exact hrdata
      · simp only [stPush20]; exact hacc
      · exact hee
      · exact hσ₀

theorem RD.swap1 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.SWAP1, .none)) (hov : t.length + 2 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (b :: a :: t) mem aw rdata acc (k + 1) (C + 3) logs :=
  h.stepSwap (fun _ hc hp hs => swap1_xstep hc hp hdec hs hov)

theorem RD.swap2 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: c :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.SWAP2, .none)) (hov : t.length + 3 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (c :: b :: a :: t) mem aw rdata acc (k + 1) (C + 3) logs :=
  h.stepSwap (fun _ hc hp hs => swap2_xstep hc hp hdec hs hov)

theorem RD.swap3 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c d : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: c :: d :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.SWAP3, .none)) (hov : t.length + 4 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (d :: b :: c :: a :: t) mem aw rdata acc (k + 1) (C + 3) logs :=
  h.stepSwap (fun _ hc hp hs => swap3_xstep hc hp hdec hs hov)

theorem RD.dup2 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.DUP2, .none)) (hov : t.length + 3 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (b :: a :: b :: t) mem aw rdata acc (k + 1) (C + 3) logs :=
  h.stepSwap (fun _ hc hp hs => dup2_xstep hc hp hdec hs hov)

theorem RD.dup3 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: c :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.DUP3, .none)) (hov : t.length + 4 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (c :: a :: b :: c :: t) mem aw rdata acc (k + 1) (C + 3) logs :=
  h.stepSwap (fun _ hc hp hs => dup3_xstep hc hp hdec hs hov)

theorem RD.dup4 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c d : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: c :: d :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.DUP4, .none)) (hov : t.length + 5 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (d :: a :: b :: c :: d :: t) mem aw rdata acc (k + 1) (C + 3) logs :=
  h.stepSwap (fun _ hc hp hs => dup4_xstep hc hp hdec hs hov)

theorem RD.dup5 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c d e : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: c :: d :: e :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.DUP5, .none)) (hov : t.length + 6 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (e :: a :: b :: c :: d :: e :: t) mem aw rdata acc (k + 1) (C + 3) logs :=
  h.stepSwap (fun _ hc hp hs => dup5_xstep hc hp hdec hs hov)

theorem RD.dup6 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c d e f : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: c :: d :: e :: f :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.DUP6, .none)) (hov : t.length + 7 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (f :: a :: b :: c :: d :: e :: f :: t) mem aw rdata acc (k + 1) (C + 3) logs :=
  h.stepSwap (fun _ hc hp hs => dup6_xstep hc hp hdec hs hov)

theorem RD.dup7 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c d e f gg : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: c :: d :: e :: f :: gg :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.DUP7, .none)) (hov : t.length + 8 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (gg :: a :: b :: c :: d :: e :: f :: gg :: t) mem aw rdata acc (k + 1) (C + 3) logs :=
  h.stepSwap (fun _ hc hp hs => dup7_xstep hc hp hdec hs hov)

theorem RD.dup8 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c d e f gg hh : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: c :: d :: e :: f :: gg :: hh :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.DUP8, .none)) (hov : t.length + 9 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (hh :: a :: b :: c :: d :: e :: f :: gg :: hh :: t) mem aw rdata acc (k + 1) (C + 3) logs :=
  h.stepSwap (fun _ hc hp hs => dup8_xstep hc hp hdec hs hov)

theorem RD.dup9 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c d e f gg hh ii : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: c :: d :: e :: f :: gg :: hh :: ii :: t)
      mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.DUP9, .none)) (hov : t.length + 10 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (ii :: a :: b :: c :: d :: e :: f :: gg :: hh :: ii :: t)
      mem aw rdata acc (k + 1) (C + 3) logs :=
  h.stepSwap (fun _ hc hp hs => dup9_xstep hc hp hdec hs hov)

theorem RD.dup10 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c d e f gg hh ii jj : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: c :: d :: e :: f :: gg :: hh :: ii :: jj :: t)
      mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.DUP10, .none)) (hov : t.length + 11 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩)
      (jj :: a :: b :: c :: d :: e :: f :: gg :: hh :: ii :: jj :: t) mem aw rdata acc
      (k + 1) (C + 3) logs :=
  h.stepSwap (fun _ hc hp hs => dup10_xstep hc hp hdec hs hov)

theorem RD.dup11 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c d e f gg hh ii jj kk : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: c :: d :: e :: f :: gg :: hh :: ii :: jj :: kk :: t)
      mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.DUP11, .none)) (hov : t.length + 12 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩)
      (kk :: a :: b :: c :: d :: e :: f :: gg :: hh :: ii :: jj :: kk :: t)
      mem aw rdata acc (k + 1) (C + 3) logs :=
  h.stepSwap (fun _ hc hp hs => dup11_xstep hc hp hdec hs hov)

theorem RD.dup12 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c d e f gg hh ii jj kk ll : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc
      (a :: b :: c :: d :: e :: f :: gg :: hh :: ii :: jj :: kk :: ll :: t)
      mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.DUP12, .none)) (hov : t.length + 13 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩)
      (ll :: a :: b :: c :: d :: e :: f :: gg :: hh :: ii :: jj :: kk :: ll :: t)
      mem aw rdata acc (k + 1) (C + 3) logs :=
  h.stepSwap (fun _ hc hp hs => dup12_xstep hc hp hdec hs hov)

theorem RD.dup13 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c d e f gg hh ii jj kk ll mm : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc
      (a :: b :: c :: d :: e :: f :: gg :: hh :: ii :: jj :: kk :: ll :: mm :: t)
      mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.DUP13, .none)) (hov : t.length + 14 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩)
      (mm :: a :: b :: c :: d :: e :: f :: gg :: hh :: ii :: jj :: kk :: ll :: mm :: t)
      mem aw rdata acc (k + 1) (C + 3) logs :=
  h.stepSwap (fun _ hc hp hs => dup13_xstep hc hp hdec hs hov)

theorem RD.dup14 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c d e f gg hh ii jj kk ll mm nn : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc
      (a :: b :: c :: d :: e :: f :: gg :: hh :: ii :: jj :: kk :: ll :: mm :: nn :: t)
      mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.DUP14, .none)) (hov : t.length + 15 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩)
      (nn :: a :: b :: c :: d :: e :: f :: gg :: hh :: ii :: jj :: kk :: ll :: mm :: nn :: t)
      mem aw rdata acc (k + 1) (C + 3) logs :=
  h.stepSwap (fun _ hc hp hs => dup14_xstep hc hp hdec hs hov)

theorem RD.dup15 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c d e f gg hh ii jj kk ll mm nn oo : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc
      (a :: b :: c :: d :: e :: f :: gg :: hh :: ii :: jj :: kk :: ll :: mm :: nn :: oo :: t)
      mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.DUP15, .none)) (hov : t.length + 16 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩)
      (oo :: a :: b :: c :: d :: e :: f :: gg :: hh :: ii :: jj :: kk :: ll :: mm :: nn :: oo :: t)
      mem aw rdata acc (k + 1) (C + 3) logs :=
  h.stepSwap (fun _ hc hp hs => dup15_xstep hc hp hdec hs hov)

theorem RD.dup16 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c d e f gg hh ii jj kk ll mm nn oo pp : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc
      (a :: b :: c :: d :: e :: f :: gg :: hh :: ii :: jj :: kk :: ll :: mm :: nn :: oo :: pp :: t)
      mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.DUP16, .none)) (hov : t.length + 17 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩)
      (pp :: a :: b :: c :: d :: e :: f :: gg :: hh :: ii :: jj :: kk :: ll :: mm :: nn :: oo :: pp
        :: t)
      mem aw rdata acc (k + 1) (C + 3) logs :=
  h.stepSwap (fun _ hc hp hs => dup16_xstep hc hp hdec hs hov)

/-- `GAS` pushes the (cursor-dependent) remaining gas, so its pushed value is existential. -/
theorem RD.gas {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {stk : List UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    (h : RD fork code ee g s0 pc stk mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.GAS, .none)) (hov : stk.length + 1 ≤ 1024) :
    ∃ gv, RD fork code ee g s0 (pc + ⟨1⟩) (gv :: stk) mem aw rdata acc (k + 1) (C + 2) logs := by
  unfold RD at h
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact ⟨⟨0⟩, by unfold RD; exact Or.inl hoog⟩
  · have st := gas_xstep (fork := fork) hcode hpc hdec hstk hov
    refine ⟨(s.machineState.gasAvailable.subNat 2).toUInt256, ?_⟩
    unfold RD
    by_cases gg : g.toNat < C + 2
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · refine Or.inr ⟨stGas s,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stGas]; exact hcode
      · simp only [stGas]; rw [hpc]
      · simp only [stGas]; rw [hstk]
      · simp only [stGas]; rw [hgas, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stGas]; exact hmem
      · simp only [stGas]; exact haw
      · simp only [stGas]; exact hrdata
      · simp only [stGas]; exact hacc
      · exact hee
      · exact hσ₀

theorem RD.genGas {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {stk : List UInt256} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {acc : AccountMap} {k C : ℕ}
    (h : RD fork code ee g s0 pc stk mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.GAS, .none))
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) ((g.subNat (C + 2)).toUInt256 :: stk)
      mem aw rdata acc (k + 1) (C + 2) logs := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc,
      hee, hworld⟩
  · exact Or.inl hoog
  · have st := gas_xstep (fork := fork) hcode hpc hdec hstk hov
    by_cases gg : g.toNat < C + 2
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · refine Or.inr ⟨stGas s,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_, by omega,
        by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stGas]; exact hcode
      · simp only [stGas]; rw [hpc]
      · simp only [stGas]; rw [hgas, Sat256.subNat_sub_add_of_sub_sub, hstk]
      · simp only [stGas]; rw [hgas, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stGas]; exact hmem
      · simp only [stGas]; exact haw
      · simp only [stGas]; exact hrdata
      · simp only [stGas]; exact hacc
      · exact hee
      · exact hworld

/-- `RETURNDATASIZE` as an `RD → RD` combinator: pushes `|returnData| = |rdata|`.  Now that `RD`
    pins `rdata`, the pushed size is the *concrete* `ofNat rdata.size` (the post-call decoder needs
    it for the `≥ 32` length check). -/
theorem RD.returndatasize {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {stk : List UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    (h : RD fork code ee g s0 pc stk mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.RETURNDATASIZE, .none)) (hov : stk.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (UInt256.ofNat rdata.size :: stk) mem aw rdata acc (k + 1) (C + 2) logs := by
  unfold RD at h
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact (by unfold RD; exact Or.inl hoog)
  · have st := returndatasize_xstep (fork := fork) hcode hpc hdec hstk hov
    rw [show UInt256.ofNat rdata.size = UInt256.ofNat s.machineState.returnData.size from by rw [hrdata]]
    unfold RD
    by_cases gg : g.toNat < C + 2
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · refine Or.inr ⟨stReturndatasize s,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stReturndatasize]; exact hcode
      · simp only [stReturndatasize]; rw [hpc]
      · simp only [stReturndatasize]; rw [hstk]
      · simp only [stReturndatasize]; rw [hgas, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stReturndatasize]; exact hmem
      · simp only [stReturndatasize]; exact haw
      · simp only [stReturndatasize]; exact hrdata
      · simp only [stReturndatasize]; exact hacc
      · exact hee
      · exact hσ₀

/-- `CODESIZE` pushes the size of the current code bytearray. -/
theorem RD.codesize {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {stk : List UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    (h : RD fork code ee g s0 pc stk mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.CODESIZE, .none)) (hov : stk.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (UInt256.ofNat code.size :: stk) mem aw rdata acc
      (k + 1) (C + 2) logs := by
  unfold RD at h
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact (by unfold RD; exact Or.inl hoog)
  · have st := codesize_xstep (fork := fork) hcode hpc hdec hstk hov
    rw [show UInt256.ofNat code.size = UInt256.ofNat s.executionEnv.code.size from by rw [hcode]]
    unfold RD
    by_cases gg : g.toNat < C + 2
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · refine Or.inr ⟨stCodesize s,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stCodesize]; exact hcode
      · simp only [stCodesize]; rw [hpc]
      · simp only [stCodesize]; rw [hcode, hstk]
      · simp only [stCodesize]; rw [hgas, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stCodesize]; exact hmem
      · simp only [stCodesize]; exact haw
      · simp only [stCodesize]; exact hrdata
      · simp only [stCodesize]; exact hacc
      · exact hee
      · exact hσ₀

set_option maxHeartbeats 1000000 in
theorem RD.returndatacopy {code : ByteArray} {ee : ExecutionEnv} {g : Sat256}
    {s0 : State} {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c : UInt256} {t : List UInt256} (mcost : ℕ)
    (memout : ByteArray) (awout : UInt256)
    (h : RD fork code ee g s0 pc (a :: b :: c :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.RETURNDATACOPY, .none))
    (hguard : b.toNat + c.toNat ≤ rdata.size)
    (hmc : Cₘ (M aw a c) - Cₘ aw = mcost)
    (hmemout : rdata.write b.toNat mem a.toNat c.toNat = memout)
    (hawout : UInt256.ofNat (MachineState.M aw.toNat a.toNat c.toNat) = awout)
    (hov : t.length ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) t memout awout rdata acc
      (k + 1)
      (C + (mcost + (GasConstants.Gverylow + GasConstants.Gcopy * ((c.toNat + 31) / 32)))) logs := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee,
    hσ₀⟩
  · exact Or.inl hoog
  · have hmcS : memoryExpansionCost s .RETURNDATACOPY = mcost := by
      simpa only [memoryExpansionCost, memoryExpansionCost.μᵢ', haw, hstk,
        List.getElem!_cons_zero, List.getElem!_cons_succ, M] using hmc
    have hmemok : ¬ b.toNat + c.toNat > s.machineState.returnData.size := by
      rw [hrdata]
      omega
    have st := returndatacopy_xstep (fork := fork) hcode hpc hdec hstk hmemok hov
    rw [hmcS] at st
    rw [collapse_two_stage] at st
    by_cases gg :
        g.toNat < C + (mcost +
          (GasConstants.Gverylow + GasConstants.Gcopy * ((c.toNat + 31) / 32)))
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · have hcost_pos :
          0 < mcost + (GasConstants.Gverylow + GasConstants.Gcopy * ((c.toNat + 31) / 32)) := by
        simp [GasConstants.Gverylow]
      refine Or.inr ⟨stReturndatacopy s a b c t,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_, by omega,
        by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stReturndatacopy]; exact hcode
      · simp only [stReturndatacopy]; rw [hpc]
      · rfl
      · simp only [stReturndatacopy, hmcS]
        rw [hgas, Sat256.subNat_sub_add_of_sub_sub, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stReturndatacopy]; rw [hmem, hrdata, hmemout]
      · simp only [stReturndatacopy]; rw [haw, hawout]
      · simp only [stReturndatacopy]; exact hrdata
      · simp only [stReturndatacopy]; exact hacc
      · exact hee
      · exact hσ₀

theorem RD.genReturndatacopy {code : ByteArray} {ee : ExecutionEnv} {g : Sat256}
    {s0 : State} {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: c :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.RETURNDATACOPY, .none))
    (hguard : b.toNat + c.toNat ≤ rdata.size) (hov : t.length ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) t (rdata.write b.toNat mem a.toNat c.toNat)
      (M aw a c) rdata acc (k + 1)
      (C + (memExpansionCost aw a c + (3 + 3 * ((c.toNat + 31) / 32)))) logs := by
  simpa only [GasConstants.Gverylow, GasConstants.Gcopy] using
    (RD.returndatacopy (memExpansionCost aw a c)
      (rdata.write b.toNat mem a.toNat c.toNat) (M aw a c)
      h hdec hguard rfl rfl rfl hov)

theorem returnDataCopyFullGuard (rdata : ByteArray) :
    (⟨0⟩ : UInt256).toNat + (UInt256.ofNat rdata.size).toNat ≤ rdata.size := by
  rw [show (⟨0⟩ : UInt256).toNat = 0 from rfl]
  set c := UInt256.ofNat rdata.size with hc
  have hcle : c.toNat ≤ rdata.size := by
    rw [hc]
    exact Nat.mod_le _ _
  simpa only [Nat.zero_add, hc] using hcle

/-- The four-opcode idiom `RETURNDATASIZE; PUSH0; PUSH0; RETURNDATACOPY` — copy the *entire* return
    data to `mem[0]`.  Done as one combinator so the `RETURNDATACOPY` length argument stays tied to
    `|returnData|` (the size just pushed), discharging its `b + c ≤ |returnData|` guard internally
    (`0 + |rd| % 2²⁵⁶ ≤ |rd|`).  Resulting memory / active-words / counters are existential — the
    revert tail that follows ignores them. -/
theorem RD.returndatacopyFull {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {stk : List UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    (h : RD fork code ee g s0 pc stk mem aw rdata acc k C logs)
    (hd0 : decode code pc = some (.RETURNDATASIZE, .none))
    (hd1 : decode code (pc + ⟨1⟩) = some (.PUSH0, .none))
    (hd2 : decode code (pc + ⟨1⟩ + ⟨1⟩) = some (.PUSH0, .none))
    (hd3 : decode code (pc + ⟨1⟩ + ⟨1⟩ + ⟨1⟩) = some (.RETURNDATACOPY, .none))
    (hov : stk.length + 3 ≤ 1024) :
    ∃ mem' aw' k' C', RD fork code ee g s0 (pc + ⟨1⟩ + ⟨1⟩ + ⟨1⟩ + ⟨1⟩) stk mem' aw' rdata acc k' C' logs := by
  unfold RD at h
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact ⟨mem, aw, k, C, by unfold RD; exact Or.inl hoog⟩
  · -- s1 = RETURNDATASIZE s
    set c := UInt256.ofNat s.machineState.returnData.size with hc
    have st1 := returndatasize_xstep (fork := fork) hcode hpc hd0 hstk (by omega)
    by_cases g1 : g.toNat < C + 2
    · exact ⟨mem, aw, k, C, by unfold RD; exact Or.inl (hX.trans (stepOOG hgas st1 hk hC (by omega)))⟩
    set s1 := stReturndatasize s with hs1
    have hX1 := hX.trans (stepContinue hgas st1 hk (by omega))
    have hc1 : s1.executionEnv.code = code := hcode
    have hp1 : s1.machineState.pc = pc + ⟨1⟩ := by simp only [hs1, stReturndatasize]; rw [hpc]
    have hk1 : s1.machineState.stack = c :: stk := by simp only [hs1, stReturndatasize, ← hc]; rw [hstk]
    have hgas1 : s1.machineState.gasAvailable = g.subNat (C + 2) := by
      simp only [hs1, stReturndatasize]; rw [hgas, Sat256.subNat_sub_add_of_sub_sub]
    -- s2 = PUSH0 s1
    have st2 := push0_xstep (fork := fork) hc1 hp1 hd1 hk1 (by simp only [List.length_cons]; omega)
    by_cases g2 : g.toNat < (C + 2) + 2
    · exact ⟨mem, aw, k + 1, C + 2, by unfold RD; exact Or.inl (hX1.trans (stepOOG hgas1 st2 (by omega) (by omega) (by omega)))⟩
    set s2 := stPush0 s1 with hs2
    have hX2 := hX1.trans (stepContinue hgas1 st2 (by omega) (by omega))
    have hc2 : s2.executionEnv.code = code := hc1
    have hp2 : s2.machineState.pc = pc + ⟨1⟩ + ⟨1⟩ := by simp only [hs2, stPush0]; rw [hp1]
    have hk2 : s2.machineState.stack = ⟨0⟩ :: c :: stk := by simp only [hs2, stPush0]; rw [hk1]
    have hgas2 : s2.machineState.gasAvailable = g.subNat ((C + 2) + 2) := by
      simp only [hs2, stPush0]; rw [hgas1, Sat256.subNat_sub_add_of_sub_sub]
    -- s3 = PUSH0 s2
    have st3 := push0_xstep (fork := fork) hc2 hp2 hd2 hk2 (by simp only [List.length_cons]; omega)
    by_cases g3 : g.toNat < ((C + 2) + 2) + 2
    · exact ⟨mem, aw, k + 2, (C + 2) + 2, by unfold RD; exact Or.inl (hX2.trans (stepOOG hgas2 st3 (by omega) (by omega) (by omega)))⟩
    set s3 := stPush0 s2 with hs3
    have hX3 := hX2.trans (stepContinue hgas2 st3 (by omega) (by omega))
    have hc3 : s3.executionEnv.code = code := hc2
    have hp3 : s3.machineState.pc = pc + ⟨1⟩ + ⟨1⟩ + ⟨1⟩ := by simp only [hs3, stPush0]; rw [hp2]
    have hk3 : s3.machineState.stack = ⟨0⟩ :: ⟨0⟩ :: c :: stk := by simp only [hs3, stPush0]; rw [hk2]
    have hgas3 : s3.machineState.gasAvailable = g.subNat (((C + 2) + 2) + 2) := by
      simp only [hs3, stPush0]; rw [hgas2, Sat256.subNat_sub_add_of_sub_sub]
    have hrd3 : s3.machineState.returnData = s.machineState.returnData := by
      simp only [hs3, hs2, hs1, stPush0, stReturndatasize]
    -- s4 = RETURNDATACOPY s3, copying all of returnData to mem[0]
    have hcle : c.toNat ≤ s.machineState.returnData.size := by
      rw [hc]; exact Nat.mod_le _ _
    have hguard : ¬ (⟨0⟩ : UInt256).toNat + c.toNat > s3.machineState.returnData.size := by
      rw [hrd3, show (⟨0⟩ : UInt256).toNat = 0 from rfl]; omega
    have st4 := returndatacopy_xstep (fork := fork) hc3 hp3 hd3 hk3 hguard (by omega)
    rw [collapse_two_stage] at st4
    -- generalise the two symbolic gas components so the arithmetic is purely linear
    set memc := memoryExpansionCost s3 .RETURNDATACOPY with hmemc
    set cpc := GasConstants.Gverylow + GasConstants.Gcopy * ((c.toNat + 31) / 32) with hcpc
    by_cases g4 : g.toNat < (((C + 2) + 2) + 2) + (memc + cpc)
    · exact ⟨mem, aw, k + 3, ((C + 2) + 2) + 2, by unfold RD; exact Or.inl (hX3.trans (stepOOG hgas3 st4 (by omega) (by omega) (by omega)))⟩
    set s4 := stReturndatacopy s3 ⟨0⟩ ⟨0⟩ c stk with hs4
    refine ⟨s4.machineState.memory, s4.machineState.activeWords, k + 4,
      (((C + 2) + 2) + 2) + (memc + cpc), ?_⟩
    unfold RD
    refine Or.inr ⟨s4, hX3.trans (stepContinue hgas3 st4 (by omega) (by omega)),
      ?_, ?_, ?_, ?_, by omega, by omega, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · simp only [hs4, stReturndatacopy]; exact hc3
    · simp only [hs4, stReturndatacopy]; rw [hp3]
    · simp only [hs4, stReturndatacopy]
    · simp only [hs4, stReturndatacopy, ← hmemc, ← hcpc]
      rw [hgas3, Sat256.subNat_sub_add_of_sub_sub, Sat256.subNat_sub_add_of_sub_sub]
    · simp only [hs4, stReturndatacopy]; rw [hrd3]; exact hrdata
    · simp only [hs4, stReturndatacopy]; exact hacc
    · simp only [hs4, stReturndatacopy]; exact hee
    · refine ?_
      · simp only [hs4, stReturndatacopy, hs3, hs2, hs1, stPush0, stReturndatasize]; exact hσ₀

/-- `DUP1` goes through `stDup1`, not `stSwap`, so it is its own combinator. -/
theorem RD.dup1 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.DUP1, .none)) (hov : t.length + 2 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (a :: a :: t) mem aw rdata acc (k + 1) (C + 3) logs := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact Or.inl hoog
  · have st := dup1_xstep (fork := fork) hcode hpc hdec hstk (by simp only [List.length_cons]; omega)
    by_cases gg : g.toNat < C + 3
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · refine Or.inr ⟨stDup1 s a t,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stDup1]; exact hcode
      · simp only [stDup1]; rw [hpc]
      · rfl
      · simp only [stDup1]; rw [hgas, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stDup1]; exact hmem
      · simp only [stDup1]; exact haw
      · simp only [stDup1]; exact hrdata
      · simp only [stDup1]; exact hacc
      · exact hee
      · exact hσ₀

theorem RD.pop {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.POP, .none))
    (hov : t.length ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) t mem aw rdata acc (k + 1) (C + 2) logs := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact Or.inl hoog
  · have st := pop_xstep (fork := fork) hcode hpc hdec hstk hov
    by_cases gg : g.toNat < C + 2
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · refine Or.inr ⟨stPop s t,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stPop]; exact hcode
      · simp only [stPop]; rw [hpc]
      · rfl
      · simp only [stPop]; rw [hgas, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stPop]; exact hmem
      · simp only [stPop]; exact haw
      · simp only [stPop]; exact hrdata
      · simp only [stPop]; exact hacc
      · exact hee
      · exact hσ₀

/-- Internal `JUMP` to a statically-valid destination `a` (needs the
    `(D_J code 0).contains a` fact).  Sets `pc := a`, pops the target. -/
theorem RD.jump {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.JUMP, .none))
    (hjd : (D_J code 0).contains a = true)
    (hov : t.length ≤ 1024) :
    RD fork code ee g s0 a t mem aw rdata acc (k + 1) (C + 8) logs := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact Or.inl hoog
  · have st := jump_xstep (fork := fork) hcode hpc hdec hstk hjd hov
    by_cases gg : g.toNat < C + 8
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · refine Or.inr ⟨stJump s a t,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stJump]; exact hcode
      · rfl
      · rfl
      · simp only [stJump]; rw [hgas, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stJump]; exact hmem
      · simp only [stJump]; exact haw
      · simp only [stJump]; exact hrdata
      · simp only [stJump]; exact hacc
      · exact hee
      · exact hσ₀

theorem RD.push2 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {stk : List UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    (h : RD fork code ee g s0 pc stk mem aw rdata acc k C logs) (argv : UInt256)
    (hdec : decode code pc = some (.Push .PUSH2, some (argv, 2)))
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + UInt256.ofNat 3) (argv :: stk) mem aw rdata acc (k + 1) (C + 3) logs := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact Or.inl hoog
  · have st := push2_xstep (fork := fork) hcode hpc hdec hstk hov
    by_cases gg : g.toNat < C + 3
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · refine Or.inr ⟨stPush2 s argv,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stPush2]; exact hcode
      · simp only [stPush2]; rw [hpc]
      · simp only [stPush2]; rw [hstk]
      · simp only [stPush2]; rw [hgas, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stPush2]; exact hmem
      · simp only [stPush2]; exact haw
      · simp only [stPush2]; exact hrdata
      · simp only [stPush2]; exact hacc
      · exact hee
      · exact hσ₀

/-- Width-generic `PUSHk` (`k ≥ 1`): pushes `argv`, advancing `pc` by `width + 1` (read from the
    decode fact), cost `3`.  Lets a generic dispatcher fold push a jump target without forking on
    `PUSH1`/`PUSH2` — `RD.push1`/`RD.push2` are the fixed-width specializations. -/
theorem RD.pushConst {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {stk : List UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    (h : RD fork code ee g s0 pc stk mem aw rdata acc k C logs) (argv : UInt256) {width : ℕ}
    {op : Operation.POp} (hop : op ≠ .PUSH0)
    (hdec : decode code pc = some (.Push op, some (argv, width)))
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + UInt256.ofNat width.succ) (argv :: stk) mem aw rdata acc (k + 1) (C + 3) logs := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact Or.inl hoog
  · have st := pushConst_xstep (fork := fork) hcode hpc hop hdec hstk hov
    by_cases gg : g.toNat < C + 3
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · refine Or.inr ⟨stPushConst s argv width,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stPushConst]; exact hcode
      · simp only [stPushConst]; rw [hpc]
      · simp only [stPushConst]; rw [hstk]
      · simp only [stPushConst]; rw [hgas, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stPushConst]; exact hmem
      · simp only [stPushConst]; exact haw
      · simp only [stPushConst]; exact hrdata
      · simp only [stPushConst]; exact hacc
      · exact hee
      · exact hσ₀

theorem RD.eq {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.EQ, .none)) (hov : t.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (UInt256.eq a b :: t) mem aw rdata acc (k + 1) (C + 3) logs :=
  h.stepBinop (fun _ hc hp hs => eq_xstep hc hp hdec hs hov)

theorem RD.lt {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.LT, .none)) (hov : t.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (UInt256.lt a b :: t) mem aw rdata acc (k + 1) (C + 3) logs :=
  h.stepBinop (fun _ hc hp hs => lt_xstep hc hp hdec hs hov)

theorem RD.gt {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.GT, .none)) (hov : t.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (UInt256.gt a b :: t) mem aw rdata acc (k + 1) (C + 3) logs :=
  h.stepBinop (fun _ hc hp hs => gt_xstep hc hp hdec hs hov)

theorem RD.slt {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.SLT, .none)) (hov : t.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (UInt256.slt a b :: t) mem aw rdata acc (k + 1) (C + 3) logs :=
  h.stepBinop (fun _ hc hp hs => slt_xstep hc hp hdec hs hov)

theorem RD.shr {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.SHR, .none)) (hov : t.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (UInt256.shiftRight b a :: t) mem aw rdata acc (k + 1) (C + 3) logs :=
  h.stepBinop (fun _ hc hp hs => shr_xstep hc hp hdec hs hov)

/-- **SAR**: arithmetic (sign-preserving) shift right (cost `Gverylow = 3`, pc += 1). -/
theorem RD.sar {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.SAR, .none)) (hov : t.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (UInt256.sar a b :: t) mem aw rdata acc (k + 1) (C + 3) logs :=
  h.stepBinop (fun _ hc hp hs => sar_xstep hc hp hdec hs hov)

/-- **BYTE**: the `a`-th byte of `b`, `0` past the word (cost `Gverylow = 3`, pc += 1). -/
theorem RD.byte {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.BYTE, .none)) (hov : t.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (UInt256.byteAt a b :: t) mem aw rdata acc (k + 1) (C + 3) logs :=
  h.stepBinop (fun _ hc hp hs => byte_xstep hc hp hdec hs hov)

theorem RD.sgt {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.SGT, .none)) (hov : t.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (UInt256.sgt a b :: t) mem aw rdata acc (k + 1) (C + 3) logs :=
  h.stepBinop (fun _ hc hp hs => sgt_xstep hc hp hdec hs hov)

theorem RD.sub {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.SUB, .none)) (hov : t.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (UInt256.sub a b :: t) mem aw rdata acc (k + 1) (C + 3) logs :=
  h.stepBinop (fun _ hc hp hs => sub_xstep hc hp hdec hs hov)

theorem RD.and {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.AND, .none)) (hov : t.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (UInt256.land a b :: t) mem aw rdata acc (k + 1) (C + 3) logs :=
  h.stepBinop (fun _ hc hp hs => and_xstep hc hp hdec hs hov)

theorem RD.or {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.OR, .none)) (hov : t.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (UInt256.lor a b :: t) mem aw rdata acc (k + 1) (C + 3) logs :=
  h.stepBinop (fun _ hc hp hs => or_xstep hc hp hdec hs hov)

theorem RD.xor {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.XOR, .none)) (hov : t.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (UInt256.xor a b :: t) mem aw rdata acc (k + 1) (C + 3) logs :=
  h.stepBinop (fun _ hc hp hs => xor_xstep hc hp hdec hs hov)

theorem RD.shl {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.SHL, .none)) (hov : t.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (UInt256.shiftLeft b a :: t) mem aw rdata acc (k + 1) (C + 3) logs :=
  h.stepBinop (fun _ hc hp hs => shl_xstep hc hp hdec hs hov)

theorem RD.add {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.ADD, .none)) (hov : t.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) ((a + b) :: t) mem aw rdata acc (k + 1) (C + 3) logs :=
  h.stepBinop (fun _ hc hp hs => add_xstep hc hp hdec hs hov)

theorem RD.mod {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.MOD, .none)) (hov : t.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (UInt256.mod a b :: t) mem aw rdata acc (k + 1) (C + 5) logs :=
  h.stepBinop5 (fun _ hc hp hs => mod_xstep hc hp hdec hs hov)

theorem RD.mul {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.MUL, .none)) (hov : t.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (UInt256.mul a b :: t) mem aw rdata acc (k + 1) (C + 5) logs :=
  h.stepBinop5 (fun _ hc hp hs => mul_xstep hc hp hdec hs hov)

/-- **SIGNEXTEND**: sign-extend `b` from byte position `a` (cost `Glow = 5`, pc += 1). -/
theorem RD.signextend {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.SIGNEXTEND, .none)) (hov : t.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (UInt256.signextend a b :: t) mem aw rdata acc (k + 1) (C + 5) logs :=
  h.stepBinop5 (fun _ hc hp hs => signextend_xstep hc hp hdec hs hov)

/-- **ADDMOD**: `(a + b) mod c` without intermediate overflow (cost `Gmid = 8`, pc += 1). -/
theorem RD.addmod {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: c :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.ADDMOD, .none)) (hov : t.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (UInt256.addMod a b c :: t) mem aw rdata acc (k + 1) (C + 8) logs :=
  h.stepTriop8 (fun _ hc hp hs => addmod_xstep hc hp hdec hs hov)

/-- **MULMOD**: `(a · b) mod c` without intermediate overflow (cost `Gmid = 8`, pc += 1). -/
theorem RD.mulmod {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: c :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.MULMOD, .none)) (hov : t.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (UInt256.mulMod a b c :: t) mem aw rdata acc (k + 1) (C + 8) logs :=
  h.stepTriop8 (fun _ hc hp hs => mulmod_xstep hc hp hdec hs hov)

theorem RD.div {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.DIV, .none)) (hov : t.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (UInt256.div a b :: t) mem aw rdata acc (k + 1) (C + 5) logs :=
  h.stepBinop5 (fun _ hc hp hs => div_xstep hc hp hdec hs hov)

theorem RD.sdiv {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.SDIV, .none)) (hov : t.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (UInt256.sdiv a b :: t) mem aw rdata acc (k + 1)
      (C + 5) logs := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hworld⟩
  · exact Or.inl hoog
  · have st := sdiv_xstep (fork := fork) hcode hpc hdec hstk hov
    by_cases gg : g.toNat < C + 5
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · refine Or.inr ⟨stBinop5 s (UInt256.sdiv a b) t,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_,
        by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stBinop5]
        exact hcode
      · simp only [stBinop5]
        rw [hpc]
      · rfl
      · simp only [stBinop5]
        rw [hgas, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stBinop5]
        exact hmem
      · simp only [stBinop5]
        exact haw
      · simp only [stBinop5]
        exact hrdata
      · simp only [stBinop5]
        exact hacc
      · exact hee
      · exact hworld

theorem RD.exp {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.EXP, .none)) (hov : t.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (UInt256.exp a b :: t) mem aw rdata acc
      (k + 1) (C + expGasCost b) logs := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact Or.inl hoog
  · have st := exp_xstep (fork := fork) hcode hpc hdec hstk hov
    have hcostpos : 0 < expGasCost b := expGasCost_pos b
    by_cases gg : g.toNat < C + expGasCost b
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · refine Or.inr ⟨stExp s a b t,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_,
        by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stExp]; exact hcode
      · simp only [stExp]; rw [hpc]
      · rfl
      · simp only [stExp]; rw [hgas, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stExp]; exact hmem
      · simp only [stExp]; exact haw
      · simp only [stExp]; exact hrdata
      · simp only [stExp]; exact hacc
      · exact hee
      · exact hσ₀

theorem RD.iszero {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.ISZERO, .none)) (hov : t.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (UInt256.isZero a :: t) mem aw rdata acc (k + 1) (C + 3) logs := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact Or.inl hoog
  · have st := iszero_xstep (fork := fork) hcode hpc hdec hstk (by simp only [List.length_cons]; omega)
    by_cases gg : g.toNat < C + 3
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · refine Or.inr ⟨stIsZero s a t,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stIsZero]; exact hcode
      · simp only [stIsZero]; rw [hpc]
      · rfl
      · simp only [stIsZero]; rw [hgas, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stIsZero]; exact hmem
      · simp only [stIsZero]; exact haw
      · simp only [stIsZero]; exact hrdata
      · simp only [stIsZero]; exact hacc
      · exact hee
      · exact hσ₀

/-- **CLZ** (EIP-7939): the top of the stack becomes its number of leading zero bits (cost
    `Glow = 5`, pc += 1). Only from Osaka on: before Osaka `0x1e` is an invalid instruction. -/
theorem RD.clz {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: t) mem aw rdata acc k C logs)
    (hfork : fork ≥ .osaka)
    (hdec : decode code pc = some (.CLZ, .none)) (hov : t.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (UInt256.clz a :: t) mem aw rdata acc (k + 1) (C + 5) logs := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact Or.inl hoog
  · have st := clz_xstep hcode hpc hdec hfork hstk hov
    by_cases gg : g.toNat < C + 5
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · refine Or.inr ⟨stClz s a t,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_,
        by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stClz]; exact hcode
      · simp only [stClz]; rw [hpc]
      · rfl
      · simp only [stClz]; rw [hgas, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stClz]; exact hmem
      · simp only [stClz]; exact haw
      · simp only [stClz]; exact hrdata
      · simp only [stClz]; exact hacc
      · exact hee
      · exact hσ₀

theorem RD.not {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.NOT, .none)) (hov : t.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (UInt256.lnot a :: t) mem aw rdata acc (k + 1) (C + 3) logs := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact Or.inl hoog
  · have st := not_xstep (fork := fork) hcode hpc hdec hstk hov
    by_cases gg : g.toNat < C + 3
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · refine Or.inr ⟨stNot s a t,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stNot]; exact hcode
      · simp only [stNot]; rw [hpc]
      · rfl
      · simp only [stNot]; rw [hgas, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stNot]; exact hmem
      · simp only [stNot]; exact haw
      · simp only [stNot]; exact hrdata
      · simp only [stNot]; exact hacc
      · exact hee
      · exact hσ₀

/-! ### Environment-reading ops (read the carried `ee`) -/

theorem RD.callvalue {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {stk : List UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    (h : RD fork code ee g s0 pc stk mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.CALLVALUE, .none))
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (ee.weiValue :: stk) mem aw rdata acc (k + 1) (C + 2) logs := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact Or.inl hoog
  · have st := callvalue_xstep (fork := fork) hcode hpc hdec hstk hov
    by_cases gg : g.toNat < C + 2
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · refine Or.inr ⟨stCallvalue s,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stCallvalue]; exact hcode
      · simp only [stCallvalue]; rw [hpc]
      · simp only [stCallvalue]; rw [hee, hstk]
      · simp only [stCallvalue]; rw [hgas, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stCallvalue]; exact hmem
      · simp only [stCallvalue]; exact haw
      · simp only [stCallvalue]; exact hrdata
      · simp only [stCallvalue]; exact hacc
      · exact hee
      · exact hσ₀

theorem RD.timestamp {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {stk : List UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    (h : RD fork code ee g s0 pc stk mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.TIMESTAMP, .none))
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (UInt256.ofNat ee.header.timestamp :: stk) mem aw rdata acc
      (k + 1) (C + 2) logs := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact Or.inl hoog
  · have st := timestamp_xstep (fork := fork) hcode hpc hdec hstk hov
    by_cases gg : g.toNat < C + 2
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · refine Or.inr ⟨stTimestamp s,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stTimestamp]; exact hcode
      · simp only [stTimestamp]; rw [hpc]
      · simp only [stTimestamp]; rw [hee, hstk]
      · simp only [stTimestamp]; rw [hgas, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stTimestamp]; exact hmem
      · simp only [stTimestamp]; exact haw
      · simp only [stTimestamp]; exact hrdata
      · simp only [stTimestamp]; exact hacc
      · exact hee
      · exact hσ₀

theorem RD.number {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {stk : List UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    (h : RD fork code ee g s0 pc stk mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.NUMBER, .none))
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (UInt256.ofNat ee.header.number :: stk) mem aw rdata acc
      (k + 1) (C + 2) logs := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact Or.inl hoog
  · have st := number_xstep (fork := fork) hcode hpc hdec hstk hov
    by_cases gg : g.toNat < C + 2
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · refine Or.inr ⟨stNumber s,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stNumber]; exact hcode
      · simp only [stNumber]; rw [hpc]
      · simp only [stNumber]; rw [hee, hstk]
      · simp only [stNumber]; rw [hgas, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stNumber]; exact hmem
      · simp only [stNumber]; exact haw
      · simp only [stNumber]; exact hrdata
      · simp only [stNumber]; exact hacc
      · exact hee
      · exact hσ₀

theorem RD.prevrandao {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {stk : List UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    (h : RD fork code ee g s0 pc stk mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.PREVRANDAO, .none))
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (ee.header.prevRandao :: stk) mem aw rdata acc
      (k + 1) (C + 2) logs := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact Or.inl hoog
  · have st := prevrandao_xstep (fork := fork) hcode hpc hdec hstk hov
    by_cases gg : g.toNat < C + 2
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · refine Or.inr ⟨stPrevrandao s,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stPrevrandao]; exact hcode
      · simp only [stPrevrandao]; rw [hpc]
      · simp only [stPrevrandao]; rw [hee, hstk]
      · simp only [stPrevrandao]; rw [hgas, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stPrevrandao]; exact hmem
      · simp only [stPrevrandao]; exact haw
      · simp only [stPrevrandao]; exact hrdata
      · simp only [stPrevrandao]; exact hacc
      · exact hee
      · exact hσ₀

theorem RD.gaslimit {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {stk : List UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    (h : RD fork code ee g s0 pc stk mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.GASLIMIT, .none))
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (UInt256.ofNat ee.header.gasLimit :: stk) mem aw rdata acc
      (k + 1) (C + 2) logs := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact Or.inl hoog
  · have st := gaslimit_xstep (fork := fork) hcode hpc hdec hstk hov
    by_cases gg : g.toNat < C + 2
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · refine Or.inr ⟨stGaslimit s,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stGaslimit]; exact hcode
      · simp only [stGaslimit]; rw [hpc]
      · simp only [stGaslimit]; rw [hee, hstk]
      · simp only [stGaslimit]; rw [hgas, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stGaslimit]; exact hmem
      · simp only [stGaslimit]; exact haw
      · simp only [stGaslimit]; exact hrdata
      · simp only [stGaslimit]; exact hacc
      · exact hee
      · exact hσ₀

theorem RD.chainid {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {stk : List UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    (h : RD fork code ee g s0 pc stk mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.CHAINID, .none))
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (UInt256.ofNat Ethereum.chainId :: stk) mem aw rdata acc
      (k + 1) (C + 2) logs := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact Or.inl hoog
  · have st := chainid_xstep (fork := fork) hcode hpc hdec hstk hov
    by_cases gg : g.toNat < C + 2
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · refine Or.inr ⟨stChainid s,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_, by omega, by omega,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stChainid]; exact hcode
      · simp only [stChainid]; rw [hpc]
      · simp only [stChainid]; rw [hstk]
      · simp only [stChainid]; rw [hgas, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stChainid]; exact hmem
      · simp only [stChainid]; exact haw
      · simp only [stChainid]; exact hrdata
      · simp only [stChainid]; exact hacc
      · exact hee
      · exact hσ₀

/-- **BASEFEE**: push the block's base fee (cost `Gbase = 2`, pc += 1). -/
theorem RD.basefee {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {stk : List UInt256}
    (h : RD fork code ee g s0 pc stk mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.BASEFEE, .none))
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (UInt256.ofNat ee.header.baseFeePerGas :: stk) mem aw rdata acc
      (k + 1) (C + 2) logs := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact Or.inl hoog
  · have st := basefee_xstep (fork := fork) hcode hpc hdec hstk hov
    by_cases gg : g.toNat < C + 2
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · refine Or.inr ⟨stBasefee s,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_, by omega, by omega,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stBasefee]; exact hcode
      · simp only [stBasefee]; rw [hpc]
      · simp only [stBasefee]; rw [hee, hstk]
      · simp only [stBasefee]; rw [hgas, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stBasefee]; exact hmem
      · simp only [stBasefee]; exact haw
      · simp only [stBasefee]; exact hrdata
      · simp only [stBasefee]; exact hacc
      · exact hee
      · exact hσ₀

/-- **BLOCKHASH**: pop a block number, push its hash if it is one of the 256 blocks before the
    current one, else `0` (cost `Gblockhash = 20`, pc += 1). -/
theorem RD.blockhash {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {n : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (n :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.BLOCKHASH, .none))
    (hov : t.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (blockHashWord ee n :: t) mem aw rdata acc
      (k + 1) (C + GasConstants.Gblockhash) logs := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact Or.inl hoog
  · have st := blockhash_xstep (fork := fork) hcode hpc hdec hstk hov
    by_cases gg : g.toNat < C + GasConstants.Gblockhash
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by
          have hpos : 0 < GasConstants.Gblockhash := by decide
          omega)))
    · refine Or.inr ⟨stBlockhash s n t,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_,
        (by
          have hpos : 0 < GasConstants.Gblockhash := by decide
          omega), by omega,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stBlockhash]; exact hcode
      · simp only [stBlockhash]; rw [hpc]
      · simp only [stBlockhash]; rw [hee]
      · simp only [stBlockhash]; rw [hgas, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stBlockhash]; exact hmem
      · simp only [stBlockhash]; exact haw
      · simp only [stBlockhash]; exact hrdata
      · simp only [stBlockhash]; exact hacc
      · exact hee
      · exact hσ₀

theorem RD.calldatasize {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {stk : List UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    (h : RD fork code ee g s0 pc stk mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.CALLDATASIZE, .none))
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (UInt256.ofNat ee.calldata.size :: stk) mem aw rdata acc (k + 1) (C + 2) logs := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact Or.inl hoog
  · have st := calldatasize_xstep (fork := fork) hcode hpc hdec hstk hov
    by_cases gg : g.toNat < C + 2
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · refine Or.inr ⟨stCalldatasize s,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stCalldatasize]; exact hcode
      · simp only [stCalldatasize]; rw [hpc]
      · simp only [stCalldatasize]; rw [hee, hstk]
      · simp only [stCalldatasize]; rw [hgas, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stCalldatasize]; exact hmem
      · simp only [stCalldatasize]; exact haw
      · simp only [stCalldatasize]; exact hrdata
      · simp only [stCalldatasize]; exact hacc
      · exact hee
      · exact hσ₀

theorem RD.calldataload {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.CALLDATALOAD, .none))
    (hov : t.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩)
        (uInt256OfByteArray (ee.calldata.readBytes a.toNat 32) :: t) mem aw rdata acc (k + 1) (C + 3) logs := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact Or.inl hoog
  · have st := calldataload_xstep (fork := fork) hcode hpc hdec hstk hov
    by_cases gg : g.toNat < C + 3
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · refine Or.inr ⟨stCalldataload s a t,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stCalldataload]; exact hcode
      · simp only [stCalldataload]; rw [hpc]
      · simp only [stCalldataload]; rw [hee]
      · simp only [stCalldataload]; rw [hgas, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stCalldataload]; exact hmem
      · simp only [stCalldataload]; exact haw
      · simp only [stCalldataload]; exact hrdata
      · simp only [stCalldataload]; exact hacc
      · exact hee
      · exact hσ₀

/-! ### Memory ops (dynamic cost)

`MLOAD`/`MSTORE` cost is `memoryExpansionCost s op + 3`, which depends only on the
carried `activeWords` and the offset (stack top).  The combinator takes the concrete
`mcost` plus a proof `hmc` (computed at the call site from the carried `aw` and the
literal offset) and updates `mem`/`aw` accordingly. -/

/-- `MSTORE`: pops `a` (offset), `b` (value); writes `b` at `mem[a]`, grows active words. -/
theorem RD.mstore {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b : UInt256} {t : List UInt256} (mcost : ℕ) (memout : ByteArray) (awout : UInt256)
    (h : RD fork code ee g s0 pc (a :: b :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.MSTORE, .none))
    (hmc : Cₘ (M aw a ⟨32⟩) - Cₘ aw = mcost)
    (hmemout : b.toByteArray.write 0 mem a.toNat 32 = memout)
    (hawout : UInt256.ofNat (MachineState.M aw.toNat a.toNat 32) = awout)
    (hov : t.length ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) t memout awout rdata acc (k + 1) (C + (mcost + 3)) logs := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact Or.inl hoog
  · have hmcS : memoryExpansionCost s .MSTORE = mcost := by
      simpa only [memoryExpansionCost, memoryExpansionCost.μᵢ', haw, hstk,
        List.getElem!_cons_zero, M] using hmc
    have st := mstore_xstep (fork := fork) hcode hpc hdec hstk hov
    rw [hmcS] at st
    by_cases gg : g.toNat < C + (mcost + 3)
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · refine Or.inr ⟨stMStore s a b t,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stMStore]; exact hcode
      · simp only [stMStore]; rw [hpc]
      · rfl
      · simp only [stMStore, hmcS]
        rw [hgas, Sat256.subNat_sub_add_of_sub_sub, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stMStore]; rw [hmem, hmemout]
      · simp only [stMStore]; rw [haw, hawout]
      · simp only [stMStore]; exact hrdata
      · simp only [stMStore]; exact hacc
      · exact hee
      · exact hσ₀

theorem RD.genMstore {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.MSTORE, .none)) (hov : t.length ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) t (b.toByteArray.write 0 mem a.toNat 32)
      (M aw a ⟨32⟩) rdata acc (k + 1)
      (C + (memExpansionCost aw a ⟨32⟩ + 3)) logs := by
  exact RD.mstore (memExpansionCost aw a ⟨32⟩)
    (b.toByteArray.write 0 mem a.toNat 32) (M aw a ⟨32⟩)
    h hdec rfl rfl rfl hov

theorem RD.mstore8 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b : UInt256} {t : List UInt256} (mcost : ℕ) (memout : ByteArray) (awout : UInt256)
    (h : RD fork code ee g s0 pc (a :: b :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.MSTORE8, .none))
    (hmc : Cₘ (M aw a ⟨1⟩) - Cₘ aw = mcost)
    (hmemout : (⟨#[UInt8.ofNat b.toNat]⟩ : ByteArray).write 0 mem a.toNat 1 = memout)
    (hawout : UInt256.ofNat (MachineState.M aw.toNat a.toNat 1) = awout)
    (hov : t.length ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) t memout awout rdata acc (k + 1) (C + (mcost + 3)) logs := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact Or.inl hoog
  · have hmcS : memoryExpansionCost s .MSTORE8 = mcost := by
      simpa only [memoryExpansionCost, memoryExpansionCost.μᵢ', haw, hstk,
        List.getElem!_cons_zero, M] using hmc
    have st := mstore8_xstep (fork := fork) hcode hpc hdec hstk hov
    rw [hmcS] at st
    by_cases gg : g.toNat < C + (mcost + 3)
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · refine Or.inr ⟨stMStore8 s a b t,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stMStore8]; exact hcode
      · simp only [stMStore8]; rw [hpc]
      · rfl
      · simp only [stMStore8, hmcS]
        rw [hgas, Sat256.subNat_sub_add_of_sub_sub, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stMStore8]; rw [hmem, hmemout]
      · simp only [stMStore8]; rw [haw, hawout]
      · simp only [stMStore8]; exact hrdata
      · simp only [stMStore8]; exact hacc
      · exact hee
      · exact hσ₀

theorem RD.genMstore8 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.MSTORE8, .none)) (hov : t.length ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) t ((⟨#[UInt8.ofNat b.toNat]⟩ : ByteArray).write 0 mem a.toNat 1)
      (M aw a ⟨1⟩) rdata acc (k + 1)
      (C + (memExpansionCost aw a ⟨1⟩ + 3)) logs := by
  exact RD.mstore8 (memExpansionCost aw a ⟨1⟩)
    ((⟨#[UInt8.ofNat b.toNat]⟩ : ByteArray).write 0 mem a.toNat 1) (M aw a ⟨1⟩)
    h hdec rfl rfl rfl hov

/-- `CALLDATACOPY`: pops destination, calldata offset, and length; copies calldata bytes into memory. -/
theorem RD.calldatacopy {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c : UInt256} {t : List UInt256} (mcost : ℕ)
    (memout : ByteArray) (awout : UInt256)
    (h : RD fork code ee g s0 pc (a :: b :: c :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.CALLDATACOPY, .none))
    (hmc : Cₘ (M aw a c) - Cₘ aw = mcost)
    (hmemout : ee.calldata.write b.toNat mem a.toNat c.toNat = memout)
    (hawout : UInt256.ofNat (MachineState.M aw.toNat a.toNat c.toNat) = awout)
    (hov : t.length ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) t memout awout rdata acc
      (k + 1) (C + (mcost + (GasConstants.Gverylow + GasConstants.Gcopy * ((c.toNat + 31) / 32)))) logs := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact Or.inl hoog
  · have hmcS : memoryExpansionCost s .CALLDATACOPY = mcost := by
      simpa only [memoryExpansionCost, memoryExpansionCost.μᵢ', haw, hstk,
        List.getElem!_cons_zero, List.getElem!_cons_succ, M] using hmc
    have st := calldatacopy_xstep (fork := fork) hcode hpc hdec hstk hov
    rw [hmcS] at st
    rw [collapse_two_stage] at st
    by_cases gg : g.toNat < C + (mcost + (GasConstants.Gverylow + GasConstants.Gcopy * ((c.toNat + 31) / 32)))
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · have hcost_pos :
          0 < mcost + (GasConstants.Gverylow + GasConstants.Gcopy * ((c.toNat + 31) / 32)) := by
        simp [GasConstants.Gverylow]
      refine Or.inr ⟨stCalldatacopy s a b c t,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stCalldatacopy]; exact hcode
      · simp only [stCalldatacopy]; rw [hpc]
      · rfl
      · simp only [stCalldatacopy, hmcS]
        rw [hgas, Sat256.subNat_sub_add_of_sub_sub, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stCalldatacopy]; rw [hee, hmem, hmemout]
      · simp only [stCalldatacopy]; rw [haw, hawout]
      · simp only [stCalldatacopy]; exact hrdata
      · simp only [stCalldatacopy]; exact hacc
      · exact hee
      · exact hσ₀

theorem RD.genCalldatacopy {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: c :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.CALLDATACOPY, .none))
    (hov : t.length ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) t
      (ee.calldata.write b.toNat mem a.toNat c.toNat)
      (M aw a c)
      rdata acc (k + 1)
      (C + (memExpansionCost aw a c + (3 + 3 * ((c.toNat + 31) / 32)))) logs
      := by
  simpa only [GasConstants.Gverylow, GasConstants.Gcopy] using
    (RD.calldatacopy (memExpansionCost aw a c)
      (ee.calldata.write b.toNat mem a.toNat c.toNat) (M aw a c)
      h hdec rfl rfl rfl hov)

/-- `CODECOPY`: pops destination, code offset, and length; copies code bytes into memory. -/
theorem RD.codecopy {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c : UInt256} {t : List UInt256} (mcost : ℕ)
    (memout : ByteArray) (awout : UInt256)
    (h : RD fork code ee g s0 pc (a :: b :: c :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.CODECOPY, .none))
    (hmc : Cₘ (M aw a c) - Cₘ aw = mcost)
    (hmemout : code.write b.toNat mem a.toNat c.toNat = memout)
    (hawout : UInt256.ofNat (MachineState.M aw.toNat a.toNat c.toNat) = awout)
    (hov : t.length ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) t memout awout rdata acc
      (k + 1) (C + (mcost + (GasConstants.Gverylow + GasConstants.Gcopy * ((c.toNat + 31) / 32)))) logs := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact Or.inl hoog
  · have hmcS : memoryExpansionCost s .CODECOPY = mcost := by
      simpa only [memoryExpansionCost, memoryExpansionCost.μᵢ', haw, hstk,
        List.getElem!_cons_zero, List.getElem!_cons_succ, M] using hmc
    have st := codecopy_xstep (fork := fork) hcode hpc hdec hstk hov
    rw [hmcS] at st
    rw [collapse_two_stage] at st
    by_cases gg : g.toNat < C + (mcost + (GasConstants.Gverylow + GasConstants.Gcopy * ((c.toNat + 31) / 32)))
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · have hcost_pos :
          0 < mcost + (GasConstants.Gverylow + GasConstants.Gcopy * ((c.toNat + 31) / 32)) := by
        simp [GasConstants.Gverylow]
      refine Or.inr ⟨stCodecopy s a b c t,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stCodecopy]; exact hcode
      · simp only [stCodecopy]; rw [hpc]
      · rfl
      · simp only [stCodecopy, hmcS]
        rw [hgas, Sat256.subNat_sub_add_of_sub_sub, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stCodecopy]; rw [hcode, hmem, hmemout]
      · simp only [stCodecopy]; rw [haw, hawout]
      · simp only [stCodecopy]; exact hrdata
      · simp only [stCodecopy]; exact hacc
      · exact hee
      · exact hσ₀

theorem RD.genCodecopy {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: c :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.CODECOPY, .none))
    (hov : t.length ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) t
      (code.write b.toNat mem a.toNat c.toNat)
      (M aw a c)
      rdata acc
      (k + 1)
      (C + (memExpansionCost aw a c + (3 + 3 * ((c.toNat + 31) / 32)))) logs := by
  simpa only [GasConstants.Gverylow, GasConstants.Gcopy] using
    (RD.codecopy (memExpansionCost aw a c)
      (code.write b.toNat mem a.toNat c.toNat) (M aw a c)
      h hdec rfl rfl rfl hov)

/-- `MCOPY`: pops destination, source offset, and length; copies `mem[b .. b+c]` to
    `mem[a .. a+c]` (cost `memExp + Gverylow + Gcopy·⌈c/32⌉`, pc += 1).  The expansion covers
    both ranges, `M aw (max a b) c`. -/
theorem RD.mcopy {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c : UInt256} {t : List UInt256} (mcost : ℕ)
    (memout : ByteArray) (awout : UInt256)
    (h : RD fork code ee g s0 pc (a :: b :: c :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.MCOPY, .none))
    (hmc : Cₘ (UInt256.ofNat (MachineState.M aw.toNat (max a.toNat b.toNat) c.toNat)) - Cₘ aw
      = mcost)
    (hmemout : mem.write b.toNat mem a.toNat c.toNat = memout)
    (hawout : UInt256.ofNat (MachineState.M aw.toNat (max a.toNat b.toNat) c.toNat) = awout)
    (hov : t.length ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) t memout awout rdata acc
      (k + 1) (C + (mcost + (GasConstants.Gverylow + GasConstants.Gcopy * ((c.toNat + 31) / 32)))) logs := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact Or.inl hoog
  · have hmcS : memoryExpansionCost s .MCOPY = mcost := by
      simpa only [memoryExpansionCost, memoryExpansionCost.μᵢ', haw, hstk,
        List.getElem!_cons_zero, List.getElem!_cons_succ] using hmc
    have st := mcopy_xstep (fork := fork) hcode hpc hdec hstk hov
    rw [hmcS] at st
    rw [collapse_two_stage] at st
    by_cases gg : g.toNat < C + (mcost + (GasConstants.Gverylow + GasConstants.Gcopy * ((c.toNat + 31) / 32)))
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · have hcost_pos :
          0 < mcost + (GasConstants.Gverylow + GasConstants.Gcopy * ((c.toNat + 31) / 32)) := by
        simp [GasConstants.Gverylow]
      refine Or.inr ⟨stMcopy s a b c t,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stMcopy]; exact hcode
      · simp only [stMcopy]; rw [hpc]
      · rfl
      · simp only [stMcopy, hmcS]
        rw [hgas, Sat256.subNat_sub_add_of_sub_sub, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stMcopy]; rw [hmem, hmemout]
      · simp only [stMcopy]; rw [haw, hawout]
      · simp only [stMcopy]; exact hrdata
      · simp only [stMcopy]; exact hacc
      · exact hee
      · exact hσ₀

theorem RD.genMcopy {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: c :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.MCOPY, .none))
    (hov : t.length ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) t
      (mem.write b.toNat mem a.toNat c.toNat)
      (Mmcopy aw a b c)
      rdata acc (k + 1)
      (C + (mcopyExpansionCost aw a b c + (3 + 3 * ((c.toNat + 31) / 32)))) logs := by
  simpa only [GasConstants.Gverylow, GasConstants.Gcopy] using
    (RD.mcopy (mcopyExpansionCost aw a b c)
      (mem.write b.toNat mem a.toNat c.toNat) (Mmcopy aw a b c)
      h hdec rfl rfl rfl hov)

/-- `MLOAD`: pops `a` (offset), pushes the 32-byte word at `mem[a]`, grows active words. -/
theorem RD.mload {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a : UInt256} {t : List UInt256} (mcost : ℕ) (loadval awout : UInt256)
    (h : RD fork code ee g s0 pc (a :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.MLOAD, .none))
    (hmc : Cₘ (M aw a ⟨32⟩) - Cₘ aw = mcost)
    (hval : (if a.toNat ≥ mem.size then ⟨0⟩
             else UInt256.ofNat (fromByteArrayBigEndian (mem.readWithPadding a.toNat 32))) = loadval)
    (hawout : UInt256.ofNat (MachineState.M aw.toNat a.toNat 32) = awout)
    (hov : t.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (loadval :: t) mem awout rdata acc (k + 1) (C + (mcost + 3)) logs := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact Or.inl hoog
  · have hmcS : memoryExpansionCost s .MLOAD = mcost := by
      simpa only [memoryExpansionCost, memoryExpansionCost.μᵢ', haw, hstk,
        List.getElem!_cons_zero, M] using hmc
    have st := mload_xstep (fork := fork) hcode hpc hdec hstk hov
    rw [hmcS] at st
    by_cases gg : g.toNat < C + (mcost + 3)
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · refine Or.inr ⟨stMLoad s a t,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stMLoad]; exact hcode
      · simp only [stMLoad]; rw [hpc]
      · simp only [stMLoad]; rw [hmem, hval]
      · simp only [stMLoad, hmcS]
        rw [hgas, Sat256.subNat_sub_add_of_sub_sub, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stMLoad]; rw [hmem]
      · simp only [stMLoad]; rw [haw, hawout]
      · simp only [stMLoad]; exact hrdata
      · simp only [stMLoad]; exact hacc
      · exact hee
      · exact hσ₀

theorem RD.genMload {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.MLOAD, .none)) (hov : t.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (memLoad a mem :: t) mem (M aw a ⟨32⟩)
      rdata acc (k + 1) (C + (memExpansionCost aw a ⟨32⟩ + 3)) logs := by
  exact RD.mload (memExpansionCost aw a ⟨32⟩) (memLoad a mem) (M aw a ⟨32⟩)
    h hdec rfl rfl rfl hov

/-- A memory access that preserves active words has zero expansion cost. -/
theorem memoryExpansionCost_zero_of_aw_stable {aw off len : UInt256}
    (haw : M aw off len = aw) :
    Cₘ (M aw off len) - Cₘ aw = 0 := by
  rw [haw]
  simp

/-- `JUMPI` **taken** (condition `b ≠ 0`) to a statically-valid destination `a`. -/
theorem RD.jumpiT {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.JUMPI, .none))
    (hb : b ≠ ⟨0⟩)
    (hjd : (D_J code 0).contains a = true)
    (hov : t.length ≤ 1024) :
    RD fork code ee g s0 a t mem aw rdata acc (k + 1) (C + 10) logs := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact Or.inl hoog
  · have st := jumpi_t_xstep (fork := fork) hcode hpc hdec hstk hb hjd hov
    by_cases gg : g.toNat < C + 10
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · refine Or.inr ⟨stJumpiT s a t,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stJumpiT]; exact hcode
      · rfl
      · rfl
      · simp only [stJumpiT]; rw [hgas, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stJumpiT]; exact hmem
      · simp only [stJumpiT]; exact haw
      · simp only [stJumpiT]; exact hrdata
      · simp only [stJumpiT]; exact hacc
      · exact hee
      · exact hσ₀

/-- `JUMPI` **not taken** (condition `b = 0`): falls through to `pc+1`.  Takes the
    condition value + a proof it is `⟨0⟩` (so a symbolic condition can be resolved at
    the call site), symmetric with `jumpiT`. -/
theorem RD.jumpiNT {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.JUMPI, .none))
    (hb : b = ⟨0⟩)
    (hov : t.length ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) t mem aw rdata acc (k + 1) (C + 10) logs := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact Or.inl hoog
  · rw [hb] at hstk
    have st := jumpi_nt_xstep (fork := fork) hcode hpc hdec hstk hov
    by_cases gg : g.toNat < C + 10
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · refine Or.inr ⟨stJumpiNT s t,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stJumpiNT]; exact hcode
      · simp only [stJumpiNT]; rw [hpc]
      · rfl
      · simp only [stJumpiNT]; rw [hgas, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stJumpiNT]; exact hmem
      · simp only [stJumpiNT]; exact haw
      · simp only [stJumpiNT]; exact hrdata
      · simp only [stJumpiNT]; exact hacc
      · exact hee
      · exact hσ₀


/-- A message call cannot create gas: the gas `Θ` returns (the callee's leftover) never exceeds the
gas it was forwarded.  Used by the CALL combinators as a local fact while establishing that the
call step advances the symbolic counters. -/
theorem Theta_returnedGas_le {fork : Ethereum.Fork}
    (σ σ₀ : AccountMap) (A : Substate)
    (s o r : AccountAddress) (c : ToExecute) (g p v v' : UInt256) (d : ByteArray)
    (e : Fin 1025) (H : BlockHeader) (blob : List ByteArray)
    (blocks : ProcessedBlocks) (w : Bool) :
    (Ethereum.EVM.Θ fork σ σ₀ A s o r c g p v v' d e H blob blocks w).2.1.toNat ≤ g.toNat := by
  exact Ethereum.EVM.Theta_gas_le

/-- `Θ` return data is word-size-bounded when the calldata supplied to `Θ` is word-size-bounded.
    EVMLean proves both interpreted-bytecode and checked-precompile cases in
    `Ethereum.Theory.ReturnDataBound`. -/
theorem Theta_returnData_size_lt {fork : Ethereum.Fork}
    (σ σ₀ : AccountMap) (A : Substate)
    (s o r : AccountAddress) (c : ToExecute) (g p v v' : UInt256) (d : ByteArray)
    (e : Fin 1025) (H : BlockHeader) (blob : List ByteArray)
    (blocks : ProcessedBlocks) (w : Bool) (hd : d.size < UInt256.size) :
    (Ethereum.EVM.Θ fork σ σ₀ A s o r c g p v v' d e H blob blocks w).2.2.2.2.size <
      UInt256.size :=
  Ethereum.EVM.theta_projection_output_size_lt_uint256 σ σ₀ A s o r c d
    g p v v' e H blob blocks w hd

/-- The gas-derived return-data bound in evmlean is strictly below `2^138`. -/
theorem maxReturnDataSizeByGas_lt_2pow138 :
    Ethereum.EVM.maxReturnDataSizeByGas < 2 ^ 138 := by
  norm_num [Ethereum.EVM.maxReturnDataSizeByGas, Ethereum.EVM.maxReturnDataWordsByGas]

/-- Tight `Θ` return-data bound from evmlean's generic gas-derived EVM proof. -/
theorem Theta_returnData_size_lt_2pow138 {fork : Ethereum.Fork}
    (σ σ₀ : AccountMap) (A : Substate)
    (s o r : AccountAddress) (c : ToExecute) (g p v v' : UInt256) (d : ByteArray)
    (e : Fin 1025) (H : BlockHeader) (blob : List ByteArray)
    (blocks : ProcessedBlocks) (w : Bool)
    (hd : d.size ≤ Ethereum.EVM.maxReturnDataSizeByGas) :
    (Ethereum.EVM.Θ fork σ σ₀ A s o r c g p v v' d e H blob blocks w).2.2.2.2.size <
      2 ^ 138 := by
  exact Nat.lt_of_le_of_lt
    (Ethereum.EVM.theta_projection_output_size_le_maxReturnDataSizeByGas
      σ σ₀ A s o r c d g p v v' e H blob blocks w hd)
    maxReturnDataSizeByGas_lt_2pow138

theorem Theta_returnData_size_lt_2pow138_of_eq {fork : Ethereum.Fork}
    (σ σ₀ : AccountMap) (A : Substate)
    (s o r : AccountAddress) (c : ToExecute) (g p v v' : UInt256) (d : ByteArray)
    (e : Fin 1025) (H : BlockHeader) (blob : List ByteArray)
    (blocks : ProcessedBlocks) (w : Bool)
    {σ' : AccountMap}
    {g' : UInt256} {A' : Substate} {z : Bool} {out : ByteArray}
    (hΘ : (σ', g', A', z, out) =
      Ethereum.EVM.Θ fork σ σ₀ A s o r c g p v v' d e H blob blocks w)
    (hd : d.size ≤ Ethereum.EVM.maxReturnDataSizeByGas) :
    out.size < 2 ^ 138 := by
  have htheta :=
    Theta_returnData_size_lt_2pow138 (fork := fork) σ σ₀ A s o r c g p v v' d e H blob blocks w hd
  rw [← hΘ] at htheta
  simpa using htheta

/-- **SSTORE** as an `RD → RD` combinator (existential step/gas counters): from a
    cursor at the `SSTORE` pc with `[slot, val, …t]` and carried account map `σ`, write `val` to
    `slot` of the caller account (`ee.codeOwner`), advancing the carried `accountMap` to
    `sstoreAccountMap ee.codeOwner σ slot val` (memory untouched).  The cost
    `Csstore s` is symbolic (it depends on the unknown prior slot value), so the counters are
    existential.  Requires `ee.perm = true` — `SSTORE` aborts in static mode. -/
theorem RD.sstore {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {σ : AccountMap} {k C : ℕ}
    {slot val : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (slot :: val :: t) mem aw rdata σ k C logs)
    (hperm : ee.perm = true)
    (hdec : decode code pc = some (.SSTORE, .none))
    (hov : t.length ≤ 1024) :
    ∃ k' C', RD fork code ee g s0 (pc + ⟨1⟩) t mem aw rdata
      (sstoreAccountMap ee.codeOwner σ slot val) k' C' logs := by
  unfold RD at h
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact ⟨k, C, Or.inl hoog⟩
  · have hperms : s.executionEnv.perm = true := by rw [hee]; exact hperm
    have st := sstore_xstep (fork := fork) hcode hpc hdec hperms hstk hov
    have hmax : Csstore s ≤ max (Csstore s) (GasConstants.Gcallstipend + 1) := le_max_left _ _
    have hpos := Theory.Csstore_pos s
    by_cases gg : g.toNat < C + max (Csstore s) (GasConstants.Gcallstipend + 1)
    · exact ⟨k, C, Or.inl (hX.trans (stepOOG hgas st hk hC gg))⟩
    · have hcss : Csstore s ≤ s.machineState.gasAvailable.toNat := by simp [hgas, Sat256.subNat, Sat256.toNat]; rw [← Sat256.toNat]; omega
      refine ⟨k + 1, C + Csstore s, Or.inr ⟨stSStore s slot val t,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)),
        ?_, ?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · rw [stSStore_executionEnv]; exact hcode
      · rw [stSStore_pc, hpc]
      · exact stSStore_stack s slot val t
      · rw [stSStore_gas s slot val t, ← Sat256.subNat_sub_add_of_sub_sub, hgas]
      · rw [stSStore_memory]; exact hmem
      · rw [stSStore_activeWords]; exact haw
      · exact hrdata
      · have hσ : s.accountMap = σ := hacc
        have hco : s.executionEnv.codeOwner = ee.codeOwner := by rw [hee]
        rw [stSStore_accountMap, hσ, hco]
      · rw [stSStore_executionEnv]; exact hee
      · exact ⟨hσ₀.1, (stSStore_logSeries s slot val t).trans hσ₀.2⟩

/-- **CALLER**: push `msg.sender` (`ee.source`) onto the stack (cost `Gbase = 2`, pc += 1). -/
theorem RD.caller {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {stk : List UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    (h : RD fork code ee g s0 pc stk mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.CALLER, .none)) (hov : stk.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (UInt256.ofNat ee.source.val :: stk) mem aw rdata acc
      (k + 1) (C + 2) logs := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact Or.inl hoog
  · have st := caller_xstep (fork := fork) hcode hpc hdec hstk hov
    by_cases gg : g.toNat < C + 2
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · refine Or.inr ⟨stCaller s,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_, by omega, by omega,
          ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stCaller]; exact hcode
      · simp only [stCaller]; rw [hpc]
      · simp only [stCaller]; rw [hstk, hee]
      · simp only [stCaller]; rw [hgas, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stCaller]; exact hmem
      · simp only [stCaller]; exact haw
      · simp only [stCaller]; exact hrdata
      · simp only [stCaller]; exact hacc
      · exact hee
      · exact hσ₀

/-- **ADDRESS**: push the current contract address (`ee.codeOwner`) onto the stack
    (cost `Gbase = 2`, pc += 1). -/
theorem RD.address {code : ByteArray} {ee : ExecutionEnv} {g : Sat256}
    {s0 : State} {pc : UInt256} {stk : List UInt256} {mem : ByteArray}
    {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    (h : RD fork code ee g s0 pc stk mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.ADDRESS, .none)) (hov : stk.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (UInt256.ofNat ee.codeOwner.val :: stk) mem aw rdata acc
      (k + 1) (C + 2) logs := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact Or.inl hoog
  · have st := address_xstep (fork := fork) hcode hpc hdec hstk hov
    by_cases gg : g.toNat < C + 2
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · refine Or.inr ⟨stAddress s,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_,
          by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stAddress]; exact hcode
      · simp only [stAddress]; rw [hpc]
      · simp only [stAddress]; rw [hstk, hee]
      · simp only [stAddress]; rw [hgas, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stAddress]; exact hmem
      · simp only [stAddress]; exact haw
      · simp only [stAddress]; exact hrdata
      · simp only [stAddress]; exact hacc
      · exact hee
      · exact hσ₀

/-- **EXTCODESIZE**: push the target account code size onto the stack, existentializing the
    warm/cold `Caccess` gas cost like `RD.sload` does for `Csload`. -/
theorem RD.extcodesize {code : ByteArray} {ee : ExecutionEnv} {g : Sat256}
    {s0 : State} {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {σ : AccountMap} {k C : ℕ}
    {target : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (target :: t) mem aw rdata σ k C logs)
    (hdec : decode code pc = some (.EXTCODESIZE, .none)) (hov : t.length + 1 ≤ 1024) :
    ∃ k' C', RD fork code ee g s0 (pc + ⟨1⟩)
      (extCodeSizeWord σ target :: t) mem aw rdata σ k' C' logs := by
  unfold RD at h
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee,
    hσ₀⟩
  · exact ⟨k, C, Or.inl hoog⟩
  · have st := extcodesize_xstep (fork := fork) hcode hpc hdec hstk hov
    have hσ : s.accountMap = σ := hacc
    by_cases gg : g.toNat < C + Caccess (AccountAddress.ofUInt256 target) s.substate
    · exact ⟨k, C, Or.inl (hX.trans (stepOOG hgas st hk hC gg))⟩
    · refine ⟨k + 1, C + Caccess (AccountAddress.ofUInt256 target) s.substate,
        Or.inr ⟨stExtcodesize s target t,
          hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_,
          by
            have hpos : 1 ≤ Caccess (AccountAddress.ofUInt256 target) s.substate := by
              unfold Caccess; split <;> decide
            omega,
          by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · simp only [stExtcodesize]; exact hcode
      · simp only [stExtcodesize]; rw [hpc]
      · simp only [stExtcodesize, extCodeSizeWord, hσ]
      · simp only [stExtcodesize]
        rw [hgas, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stExtcodesize]; exact hmem
      · simp only [stExtcodesize]; exact haw
      · simp only [stExtcodesize]; exact hrdata
      · simp only [stExtcodesize]; rw [hσ]
      · simp only [stExtcodesize]; exact hee
      · exact hσ₀

/-- **BALANCE**: pop an address word, push that account’s balance (`0` if absent).  Warm/cold
    access cost (`Caccess`), so the step counters are existential, as for `RD.extcodesize`. -/
theorem RD.balance {code : ByteArray} {ee : ExecutionEnv} {g : Sat256}
    {s0 : State} {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {σ : AccountMap} {k C : ℕ}
    {target : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (target :: t) mem aw rdata σ k C logs)
    (hdec : decode code pc = some (.BALANCE, .none)) (hov : t.length + 1 ≤ 1024) :
    ∃ k' C', RD fork code ee g s0 (pc + ⟨1⟩)
      (balanceWord σ target :: t) mem aw rdata σ k' C' logs := by
  unfold RD at h
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee,
    hσ₀⟩
  · exact ⟨k, C, Or.inl hoog⟩
  · have st := balance_xstep (fork := fork) hcode hpc hdec hstk hov
    have hσ : s.accountMap = σ := hacc
    by_cases gg : g.toNat < C + Caccess (AccountAddress.ofUInt256 target) s.substate
    · exact ⟨k, C, Or.inl (hX.trans (stepOOG hgas st hk hC gg))⟩
    · refine ⟨k + 1, C + Caccess (AccountAddress.ofUInt256 target) s.substate,
        Or.inr ⟨stBalance s target t,
          hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_,
          by
            have hpos : 1 ≤ Caccess (AccountAddress.ofUInt256 target) s.substate := by
              unfold Caccess; split <;> decide
            omega,
          by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · simp only [stBalance]; exact hcode
      · simp only [stBalance]; rw [hpc]
      · simp only [stBalance, balanceWord, hσ]
      · simp only [stBalance]
        rw [hgas, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stBalance]; exact hmem
      · simp only [stBalance]; exact haw
      · simp only [stBalance]; exact hrdata
      · simp only [stBalance]; rw [hσ]
      · simp only [stBalance]; exact hee
      · exact hσ₀

/-- **EXTCODEHASH**: pop an address word, push its code hash (`0` for a dead account).  Warm/cold
    access cost (`Caccess`), so the step counters are existential, as for `RD.extcodesize`. -/
theorem RD.extcodehash {code : ByteArray} {ee : ExecutionEnv} {g : Sat256}
    {s0 : State} {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {σ : AccountMap} {k C : ℕ}
    {target : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (target :: t) mem aw rdata σ k C logs)
    (hdec : decode code pc = some (.EXTCODEHASH, .none)) (hov : t.length + 1 ≤ 1024) :
    ∃ k' C', RD fork code ee g s0 (pc + ⟨1⟩)
      (extCodeHashWord σ target :: t) mem aw rdata σ k' C' logs := by
  unfold RD at h
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee,
    hσ₀⟩
  · exact ⟨k, C, Or.inl hoog⟩
  · have st := extcodehash_xstep (fork := fork) hcode hpc hdec hstk hov
    have hσ : s.accountMap = σ := hacc
    by_cases gg : g.toNat < C + Caccess (AccountAddress.ofUInt256 target) s.substate
    · exact ⟨k, C, Or.inl (hX.trans (stepOOG hgas st hk hC gg))⟩
    · refine ⟨k + 1, C + Caccess (AccountAddress.ofUInt256 target) s.substate,
        Or.inr ⟨stExtcodehash s target t,
          hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_,
          by
            have hpos : 1 ≤ Caccess (AccountAddress.ofUInt256 target) s.substate := by
              unfold Caccess; split <;> decide
            omega,
          by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · simp only [stExtcodehash]; exact hcode
      · simp only [stExtcodehash]; rw [hpc]
      · simp only [stExtcodehash, extCodeHashWord, hσ]
      · simp only [stExtcodehash]
        rw [hgas, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stExtcodehash]; exact hmem
      · simp only [stExtcodehash]; exact haw
      · simp only [stExtcodehash]; exact hrdata
      · simp only [stExtcodehash]; rw [hσ]
      · simp only [stExtcodehash]; exact hee
      · exact hσ₀

/-- **SWAP4**: exchange the stack top with the 5th element (cost `Gverylow = 3`, pc += 1). -/
theorem RD.swap4 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c d e : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: c :: d :: e :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.SWAP4, .none)) (hov : t.length + 5 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (e :: b :: c :: d :: a :: t) mem aw rdata acc (k + 1) (C + 3) logs :=
  h.stepSwap (fun _ hc hp hs => swap4_xstep hc hp hdec hs hov)

/-- **SWAP5**: exchange the stack top with the 6th element (cost `Gverylow = 3`, pc += 1). -/
theorem RD.swap5 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c d e f : UInt256} {t : List UInt256}
    (rd : RD fork code ee g s0 pc (a :: b :: c :: d :: e :: f :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.SWAP5, .none)) (hov : t.length + 6 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (f :: b :: c :: d :: e :: a :: t) mem aw rdata acc
      (k + 1) (C + 3) logs :=
  rd.stepSwap (fun _ hc hp hs => swap5_xstep hc hp hdec hs hov)

/-- **SWAP6**: exchange the stack top with the 7th element (cost `Gverylow = 3`, pc += 1). -/
theorem RD.swap6 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c d e f gg : UInt256} {t : List UInt256}
    (rd : RD fork code ee g s0 pc (a :: b :: c :: d :: e :: f :: gg :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.SWAP6, .none)) (hov : t.length + 7 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (gg :: b :: c :: d :: e :: f :: a :: t) mem aw rdata acc
      (k + 1) (C + 3) logs :=
  rd.stepSwap (fun _ hc hp hs => swap6_xstep hc hp hdec hs hov)

/-- **SWAP7**: exchange the stack top with the 8th element (cost `Gverylow = 3`, pc += 1). -/
theorem RD.swap7 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c d e f gg h : UInt256} {t : List UInt256}
    (rd : RD fork code ee g s0 pc (a :: b :: c :: d :: e :: f :: gg :: h :: t)
      mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.SWAP7, .none)) (hov : t.length + 8 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (h :: b :: c :: d :: e :: f :: gg :: a :: t)
      mem aw rdata acc (k + 1) (C + 3) logs :=
  rd.stepSwap (fun _ hc hp hs => swap7_xstep hc hp hdec hs hov)

theorem RD.swap8 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c d e f gg hh ii : UInt256} {t : List UInt256}
    (rd : RD fork code ee g s0 pc (a :: b :: c :: d :: e :: f :: gg :: hh :: ii :: t)
      mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.SWAP8, .none)) (hov : t.length + 9 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (ii :: b :: c :: d :: e :: f :: gg :: hh :: a :: t)
      mem aw rdata acc (k + 1) (C + 3) logs :=
  rd.stepSwap (fun _ hc hp hs => swap8_xstep hc hp hdec hs hov)

theorem RD.swap9
    {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c d e f gg hh ii jj : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: c :: d :: e :: f :: gg :: hh :: ii :: jj :: t)
      mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.SWAP9, .none)) (hov : t.length + 10 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (jj :: b :: c :: d :: e :: f :: gg :: hh :: ii :: a :: t)
      mem aw rdata acc (k + 1) (C + 3) logs :=
  h.stepSwap (fun _ hc hp hs => swap9_xstep hc hp hdec hs hov)

theorem RD.swap10 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c d e f gg hh ii jj kk : UInt256} {t : List UInt256}
    (rd : RD fork code ee g s0 pc (a :: b :: c :: d :: e :: f :: gg :: hh :: ii :: jj :: kk :: t)
      mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.SWAP10, .none)) (hov : t.length + 11 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩)
      (kk :: b :: c :: d :: e :: f :: gg :: hh :: ii :: jj :: a :: t)
      mem aw rdata acc (k + 1) (C + 3) logs :=
  rd.stepSwap (fun _ hc hp hs => swap10_xstep hc hp hdec hs hov)

theorem RD.swap11 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c d e f gg hh ii jj kk ll : UInt256} {t : List UInt256}
    (rd : RD fork code ee g s0 pc
      (a :: b :: c :: d :: e :: f :: gg :: hh :: ii :: jj :: kk :: ll :: t)
      mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.SWAP11, .none)) (hov : t.length + 12 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩)
      (ll :: b :: c :: d :: e :: f :: gg :: hh :: ii :: jj :: kk :: a :: t)
      mem aw rdata acc (k + 1) (C + 3) logs :=
  rd.stepSwap (fun _ hc hp hs => swap11_xstep hc hp hdec hs hov)

theorem RD.swap12 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c d e f gg hh ii jj kk ll mm : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: c :: d :: e :: f :: gg :: hh :: ii :: jj :: kk :: ll :: mm :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.SWAP12, .none))
    (hov : t.length + 13 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (mm :: b :: c :: d :: e :: f :: gg :: hh :: ii :: jj :: kk :: ll :: a :: t) mem aw rdata acc (k + 1) (C + 3) logs :=
  h.stepSwap (fun _ hc hp hs => swap12_xstep hc hp hdec hs hov)

theorem RD.swap13 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256}
    {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c d e f gg hh ii jj kk ll mm nn : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc
      (a :: b :: c :: d :: e :: f :: gg :: hh :: ii :: jj :: kk :: ll :: mm :: nn :: t)
      mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.SWAP13, .none)) (hov : t.length + 14 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩)
      (nn :: b :: c :: d :: e :: f :: gg :: hh :: ii :: jj :: kk :: ll :: mm :: a :: t)
      mem aw rdata acc (k + 1) (C + 3) logs :=
  h.stepSwap (fun _ hc hp hs => Reasoning.Theory.swap13_xstep hc hp hdec hs hov)

theorem RD.swap14 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c d e f gg hh ii jj kk ll mm nn oo : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: c :: d :: e :: f :: gg :: hh :: ii :: jj :: kk :: ll :: mm :: nn :: oo :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.SWAP14, .none))
    (hov : t.length + 15 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (oo :: b :: c :: d :: e :: f :: gg :: hh :: ii :: jj :: kk :: ll :: mm :: nn :: a :: t) mem aw rdata acc (k + 1) (C + 3) logs :=
  h.stepSwap (fun _ hc hp hs => swap14_xstep hc hp hdec hs hov)

theorem RD.swap15 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c d e f gg hh ii jj kk ll mm nn oo pp : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: c :: d :: e :: f :: gg :: hh :: ii :: jj :: kk :: ll :: mm :: nn :: oo :: pp :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.SWAP15, .none))
    (hov : t.length + 16 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (pp :: b :: c :: d :: e :: f :: gg :: hh :: ii :: jj :: kk :: ll :: mm :: nn :: oo :: a :: t) mem aw rdata acc (k + 1) (C + 3) logs :=
  h.stepSwap (fun _ hc hp hs => swap15_xstep hc hp hdec hs hov)

theorem RD.swap16 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c d e f gg hh ii jj kk ll mm nn oo pp qq : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: c :: d :: e :: f :: gg :: hh :: ii :: jj :: kk :: ll :: mm :: nn :: oo :: pp :: qq :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.SWAP16, .none))
    (hov : t.length + 17 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (qq :: b :: c :: d :: e :: f :: gg :: hh :: ii :: jj :: kk :: ll :: mm :: nn :: oo :: pp :: a :: t) mem aw rdata acc (k + 1) (C + 3) logs :=
  h.stepSwap (fun _ hc hp hs => swap16_xstep hc hp hdec hs hov)

/-- **KECCAK256**: pop offset `a` and size `b`, push `KEC(mem[a..a+b])` (two-stage cost
    `memExp + hashCost`, pc += 1).  `mcost` is the memory-expansion cost (computed from the carried
    `aw` and offsets via `hmc`); the hash cost is `Gkeccak256 + Gkeccak256word·⌈b/32⌉`. -/
theorem RD.keccak256 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b : UInt256} {t : List UInt256} (mcost : ℕ) (kecval awout : UInt256)
    (h : RD fork code ee g s0 pc (a :: b :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.KECCAK256, .none))
    (hmc : Cₘ (M aw a b) - Cₘ aw = mcost)
    (hval : UInt256.ofNat (fromByteArrayBigEndian
              (KEC (mem.readWithPadding a.toNat b.toNat))) = kecval)
    (hawout : UInt256.ofNat (MachineState.M aw.toNat a.toNat b.toNat) = awout)
    (hov : t.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (kecval :: t) mem awout rdata acc (k + 1)
      (C + (mcost + (GasConstants.Gkeccak256
        + GasConstants.Gkeccak256word * ((b.toNat + 31) / 32)))) logs := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact Or.inl hoog
  · have hmcS : memoryExpansionCost s .KECCAK256 = mcost := by
      simpa only [memoryExpansionCost, memoryExpansionCost.μᵢ', haw, hstk,
        List.getElem!_cons_zero, List.getElem!_cons_succ, M] using hmc
    have st := keccak_xstep (fork := fork) hcode hpc hdec hstk hov
    rw [hmcS] at st
    by_cases gg : g.toNat < C + (mcost
        + (GasConstants.Gkeccak256 + GasConstants.Gkeccak256word * ((b.toNat + 31) / 32)))
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · refine Or.inr ⟨stKeccak s a b t,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_, (by have : 1 ≤ GasConstants.Gkeccak256 := (by decide); omega), by omega,
          ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stKeccak]; exact hcode
      · simp only [stKeccak]; rw [hpc]
      · simp only [stKeccak]; rw [hmem, hval]
      · simp only [stKeccak, hmcS]
        rw [hgas, Sat256.subNat_sub_add_of_sub_sub, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stKeccak]; exact hmem
      · simp only [stKeccak]; rw [haw, hawout]
      · simp only [stKeccak]; exact hrdata
      · simp only [stKeccak]; exact hacc
      · exact hee
      · exact hσ₀

theorem RD.genKeccak256 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.KECCAK256, .none))
    (hov : t.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) (keccakWord a b mem :: t) mem
      (M aw a b) rdata acc (k + 1)
      (C + (memExpansionCost aw a b + (30 + 6 * ((b.toNat + 31) / 32)))) logs := by
  simpa only [GasConstants.Gkeccak256, GasConstants.Gkeccak256word] using
    (RD.keccak256 (memExpansionCost aw a b) (keccakWord a b mem) (M aw a b)
      h hdec rfl rfl rfl hov)

/-- **SLOAD**: pop slot `a`, push `storage[ee.codeOwner][a]` from the carried `accountMap` `σ`
    (cost `Csload` is symbolic — warm/cold — so the counters are existential, pc += 1).  The
    `substate` access-set update is invisible to `RD`; `createdAccounts`/`accountMap` are untouched. -/
theorem RD.sload {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {σ : AccountMap} {k C : ℕ}
    {a : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: t) mem aw rdata σ k C logs)
    (hdec : decode code pc = some (.SLOAD, .none)) (hov : t.length + 1 ≤ 1024) :
    ∃ k' C', RD fork code ee g s0 (pc + ⟨1⟩)
      ((σ.get? ee.codeOwner |>.option ⟨0⟩ (fun ac => ac.storage.getD a ⟨0⟩)) :: t)
      mem aw rdata σ k' C' logs := by
  unfold RD at h
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact ⟨k, C, Or.inl hoog⟩
  · have st := sload_xstep (fork := fork) hcode hpc hdec hstk hov
    have hσ : s.accountMap = σ := hacc
    have hco : s.executionEnv.codeOwner = ee.codeOwner := by rw [hee]
    by_cases gg : g.toNat < C + Csload (a :: t) s.substate s.executionEnv
    · exact ⟨k, C, Or.inl (hX.trans (stepOOG hgas st hk hC gg))⟩
    · refine ⟨k + 1, C + Csload (a :: t) s.substate s.executionEnv, Or.inr ⟨stSload s a t,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_, (by have : 1 ≤ Csload (a :: t) s.substate s.executionEnv := (by unfold Csload; split <;> decide); omega), by omega,
          ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · simp only [stSload]; exact hcode
      · simp only [stSload]; rw [hpc]
      · simp only [stSload]; rw [hσ, hco]
      · simp only [stSload]; rw [hgas, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stSload]; exact hmem
      · simp only [stSload]; exact haw
      · simp only [stSload]; exact hrdata
      · simp only [stSload]; rw [hσ]
      · simp only [stSload]; exact hee
      · simp only [stSload]; exact hσ₀

/-- `TLOAD` reads the transient storage of the current code owner. -/
theorem RD.tload {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc slot : UInt256} {t : List UInt256} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    (h : RD fork code ee g s0 pc (slot :: t) mem aw rdata σ k C logs)
    (hdec : decode code pc = some (.TLOAD, .none))
    (hov : t.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩)
      ((σ.get? ee.codeOwner |>.option ⟨0⟩
        (fun ac => ac.tstorage.getD slot ⟨0⟩)) :: t)
      mem aw rdata σ (k + 1) (C + Ctload) logs := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact Or.inl hoog
  · have st := tload_xstep (fork := fork) hcode hpc hdec hstk hov
    by_cases gg : g.toNat < C + Ctload
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by
          have hpos : 0 < Ctload := by decide
          omega)))
    · refine Or.inr ⟨stTLoad s slot t,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_,
        (by
          have hpos : 0 < Ctload := by decide
          omega), by omega,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stTLoad]; exact hcode
      · simp only [stTLoad]; rw [hpc]
      · simp only [stTLoad]; rw [hacc, hee]
      · simp only [stTLoad]; rw [hgas, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stTLoad]; exact hmem
      · simp only [stTLoad]; exact haw
      · simp only [stTLoad]; exact hrdata
      · simp only [stTLoad]; exact hacc
      · simp only [stTLoad]; exact hee
      · simp only [stTLoad]; exact hσ₀

/-- `TSTORE` writes transient storage and requires a writable execution context. -/
theorem RD.tstore {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc slot val : UInt256} {t : List UInt256} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {σ : AccountMap} {k C : ℕ}
    (h : RD fork code ee g s0 pc (slot :: val :: t) mem aw rdata σ k C logs)
    (hperm : ee.perm = true)
    (hdec : decode code pc = some (.TSTORE, .none))
    (hov : t.length ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) t mem aw rdata
      (tstoreAccountMap ee.codeOwner σ slot val) (k + 1) (C + Ctstore) logs := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact Or.inl hoog
  · have hperms : s.executionEnv.perm = true := by rw [hee]; exact hperm
    have st := tstore_xstep (fork := fork) hcode hpc hdec hperms hstk hov
    by_cases gg : g.toNat < C + Ctstore
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by
          have hpos : 0 < Ctstore := by decide
          omega)))
    · refine Or.inr ⟨stTStore s slot val t,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_,
        (by
          have hpos : 0 < Ctstore := by decide
          omega), by omega,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stTStore]; exact hcode
      · simp only [stTStore]; rw [hpc]
      · simp only [stTStore]
      · simp only [stTStore]; rw [hgas, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stTStore]; exact hmem
      · simp only [stTStore]; exact haw
      · simp only [stTStore]; exact hrdata
      · simp only [stTStore]; rw [hacc, hee]
      · simp only [stTStore]; exact hee
      · simp only [stTStore]; exact hσ₀

/-- The log a `LOG0`–`LOG4` appends: by the executing account, with topics `topics`, over
    `mem[a..a+b]`. -/
def logEntry (ee : ExecutionEnv) (topics : Array UInt256) (mem : ByteArray) (a b : UInt256) :
    LogEntry :=
  ⟨ee.codeOwner, topics, mem.readWithPadding a.toNat b.toNat⟩

/-- The log a `LOG0`–`LOG4` appends over the words `ws`. -/
theorem logEntry_words {ee : ExecutionEnv} {topics : Array UInt256} {mem : ByteArray}
    {a b : UInt256} (ws : List UInt256) (hmem : memWords mem a.toNat ws)
    (hb : b.toNat = 32 * ws.length := by rfl) :
    logEntry ee topics mem a b = ⟨ee.codeOwner, topics, wordsBytes ws⟩ := by
  rw [logEntry, hb, readWithPadding_words hmem]

/-- **LOG0**: pop `[offset, size]`, append a topic-less log over `mem[offset..offset+size]`
    (cost `memExp + Glog + Glogdata·size`, pc += 1).  Requires `ee.perm` (aborts in static mode,
    see `RD.log0Static`). -/
theorem RD.log0 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b : UInt256} {t : List UInt256} (mcost : ℕ) (awout : UInt256)
    (h : RD fork code ee g s0 pc (a :: b :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.LOG0, .none)) (hperm : ee.perm = true)
    (hmc : Cₘ (M aw a b) - Cₘ aw = mcost)
    (hawout : UInt256.ofNat (MachineState.M aw.toNat a.toNat b.toNat) = awout)
    (hov : t.length ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) t mem awout rdata acc (k + 1)
      (C + (mcost + (GasConstants.Glog + GasConstants.Glogdata * b.toNat))) (logs.push (logEntry ee #[] mem a b)) := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact Or.inl hoog
  · have hmcS : memoryExpansionCost s .LOG0 = mcost := by
      simpa only [memoryExpansionCost, memoryExpansionCost.μᵢ', haw, hstk,
        List.getElem!_cons_zero, List.getElem!_cons_succ, M] using hmc
    have hperms : s.executionEnv.perm = true := by rw [hee]; exact hperm
    have st := log0_xstep (fork := fork) hcode hpc hdec hperms hstk hov
    rw [hmcS] at st
    by_cases gg : g.toNat < C + (mcost + (GasConstants.Glog + GasConstants.Glogdata * b.toNat))
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · refine Or.inr ⟨stLog0 s a b t,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_, (by have : 1 ≤ GasConstants.Glog := (by decide); omega), by omega,
          ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stLog0]; exact hcode
      · simp only [stLog0]; rw [hpc]
      · simp only [stLog0]
      · simp only [stLog0, hmcS]
        rw [hgas, Sat256.subNat_sub_add_of_sub_sub, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stLog0]; exact hmem
      · simp only [stLog0]; rw [haw, hawout]
      · simp only [stLog0]; exact hrdata
      · simp only [stLog0]; exact hacc
      · simp only [stLog0]; exact hee
      · refine ⟨hσ₀.1, ?_⟩
        simp only [stLog0, logEntry, hσ₀.2, hee, hmem]

theorem RD.genLog0 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.LOG0, .none))
    (hperm : ee.perm = true)
    (hov : t.length ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) t mem (M aw a b) rdata acc (k + 1)
      (C + (memExpansionCost aw a b + (375 + 8 * b.toNat))) (logs.push (logEntry ee #[] mem a b)) := by
  simpa only [GasConstants.Glog, GasConstants.Glogdata] using
    (RD.log0 (memExpansionCost aw a b) (M aw a b) h hdec hperm rfl rfl hov)

/-- **LOG1**: pop `[offset, size, t1]`, append a log over `mem[offset..offset+size]` with one topic
    (cost `memExp + Glog + Glogdata·size + Glogtopic`, pc += 1).  Requires `ee.perm` (aborts in
    static mode). -/
theorem RD.log1 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c : UInt256} {t : List UInt256} (mcost : ℕ) (awout : UInt256)
    (h : RD fork code ee g s0 pc (a :: b :: c :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.LOG1, .none)) (hperm : ee.perm = true)
    (hmc : Cₘ (M aw a b) - Cₘ aw = mcost)
    (hawout : UInt256.ofNat (MachineState.M aw.toNat a.toNat b.toNat) = awout)
    (hov : t.length ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) t mem awout rdata acc (k + 1)
      (C + (mcost + (GasConstants.Glog + GasConstants.Glogdata * b.toNat
        + GasConstants.Glogtopic))) (logs.push (logEntry ee #[c] mem a b)) := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact Or.inl hoog
  · have hmcS : memoryExpansionCost s .LOG1 = mcost := by
      simpa only [memoryExpansionCost, memoryExpansionCost.μᵢ', haw, hstk,
        List.getElem!_cons_zero, List.getElem!_cons_succ, M] using hmc
    have hperms : s.executionEnv.perm = true := by rw [hee]; exact hperm
    have st := log1_xstep (fork := fork) hcode hpc hdec hperms hstk hov
    rw [hmcS] at st
    by_cases gg : g.toNat < C + (mcost
        + (GasConstants.Glog + GasConstants.Glogdata * b.toNat + GasConstants.Glogtopic))
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · refine Or.inr ⟨stLog1 s a b c t,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_, (by have : 1 ≤ GasConstants.Glog := (by decide); omega), by omega,
          ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stLog1]; exact hcode
      · simp only [stLog1]; rw [hpc]
      · simp only [stLog1]
      · simp only [stLog1, hmcS]
        rw [hgas, Sat256.subNat_sub_add_of_sub_sub, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stLog1]; exact hmem
      · simp only [stLog1]; rw [haw, hawout]
      · simp only [stLog1]; exact hrdata
      · simp only [stLog1]; exact hacc
      · simp only [stLog1]; exact hee
      · refine ⟨hσ₀.1, ?_⟩
        simp only [stLog1, logEntry, hσ₀.2, hee, hmem]

theorem RD.genLog1 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: c :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.LOG1, .none))
    (hperm : ee.perm = true)
    (hov : t.length ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) t mem (M aw a b) rdata acc (k + 1)
      (C + (memExpansionCost aw a b + (375 + 8 * b.toNat + 375))) (logs.push (logEntry ee #[c] mem a b)) := by
  simpa only [GasConstants.Glog, GasConstants.Glogdata, GasConstants.Glogtopic] using
    (RD.log1 (memExpansionCost aw a b) (M aw a b) h hdec hperm rfl rfl hov)

/-- **LOG2**: pop `[offset, size, t1, t2]`, append a log over `mem[offset..offset+size]` with the
    two topics (cost `memExp + Glog + Glogdata·size + 2·Glogtopic`, pc += 1).  Requires `ee.perm`
    (aborts in static mode). -/
theorem RD.log2 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c d : UInt256} {t : List UInt256} (mcost : ℕ) (awout : UInt256)
    (h : RD fork code ee g s0 pc (a :: b :: c :: d :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.LOG2, .none)) (hperm : ee.perm = true)
    (hmc : ∀ s : State, s.machineState.activeWords = aw →
        s.machineState.stack = a :: b :: c :: d :: t →
        memoryExpansionCost s .LOG2 = mcost)
    (hawout : UInt256.ofNat (MachineState.M aw.toNat a.toNat b.toNat) = awout)
    (hov : t.length ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) t mem awout rdata acc (k + 1)
      (C + (mcost + (GasConstants.Glog + GasConstants.Glogdata * b.toNat
        + 2 * GasConstants.Glogtopic))) (logs.push (logEntry ee #[c, d] mem a b)) := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hworld⟩
  · exact Or.inl hoog
  · have hmcS : memoryExpansionCost s .LOG2 = mcost := hmc s haw hstk
    have hperms : s.executionEnv.perm = true := by rw [hee]; exact hperm
    have st := log2_xstep (fork := fork) hcode hpc hdec hperms hstk hov
    rw [hmcS] at st
    by_cases gg : g.toNat < C + (mcost
        + (GasConstants.Glog + GasConstants.Glogdata * b.toNat + 2 * GasConstants.Glogtopic))
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · refine Or.inr ⟨stLog2 s a b c d t,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_,
          (by have : 1 ≤ GasConstants.Glog := (by decide); omega), by omega,
          ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stLog2]; exact hcode
      · simp only [stLog2]; rw [hpc]
      · simp only [stLog2]
      · simp only [stLog2, hmcS]
        rw [hgas, Sat256.subNat_sub_add_of_sub_sub, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stLog2]; exact hmem
      · simp only [stLog2]; rw [haw, hawout]
      · simp only [stLog2]; exact hrdata
      · simp only [stLog2]; exact hacc
      · simp only [stLog2]; exact hee
      · refine ⟨hworld.1, ?_⟩
        simp only [stLog2, logEntry, hworld.2, hee, hmem]

theorem RD.genLog2 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c d : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: c :: d :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.LOG2, .none))
    (hperm : ee.perm = true)
    (hov : t.length ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) t mem (M aw a b) rdata acc (k + 1)
      (C + (memExpansionCost aw a b + (375 + 8 * b.toNat + 2 * 375))) (logs.push (logEntry ee #[c, d] mem a b)) := by
  simpa only [GasConstants.Glog, GasConstants.Glogdata, GasConstants.Glogtopic] using
    (RD.log2 (memExpansionCost aw a b) (M aw a b) h hdec hperm
      (by
        intro s haw hstk
        simp only [memoryExpansionCost, memoryExpansionCost.μᵢ', haw, hstk]
        rfl) rfl hov)

/-- **LOG3**: pop `[offset, size, t1, t2, t3]`, append a log over `mem[offset..offset+size]` with the
    three topics (cost `memExp + Glog + Glogdata·size + 3·Glogtopic`, pc += 1).  Requires `ee.perm`
    (aborts in static mode). -/
theorem RD.log3 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c d e : UInt256} {t : List UInt256} (mcost : ℕ) (awout : UInt256)
    (h : RD fork code ee g s0 pc (a :: b :: c :: d :: e :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.LOG3, .none)) (hperm : ee.perm = true)
    (hmc : Cₘ (M aw a b) - Cₘ aw = mcost)
    (hawout : UInt256.ofNat (MachineState.M aw.toNat a.toNat b.toNat) = awout)
    (hov : t.length ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) t mem awout rdata acc (k + 1)
      (C + (mcost + (GasConstants.Glog + GasConstants.Glogdata * b.toNat
        + 3 * GasConstants.Glogtopic))) (logs.push (logEntry ee #[c, d, e] mem a b)) := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact Or.inl hoog
  · have hmcS : memoryExpansionCost s .LOG3 = mcost := by
      simpa only [memoryExpansionCost, memoryExpansionCost.μᵢ', haw, hstk,
        List.getElem!_cons_zero, List.getElem!_cons_succ, M] using hmc
    have hperms : s.executionEnv.perm = true := by rw [hee]; exact hperm
    have st := log3_xstep (fork := fork) hcode hpc hdec hperms hstk hov
    rw [hmcS] at st
    by_cases gg : g.toNat < C + (mcost
        + (GasConstants.Glog + GasConstants.Glogdata * b.toNat + 3 * GasConstants.Glogtopic))
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · refine Or.inr ⟨stLog3 s a b c d e t,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_, (by have : 1 ≤ GasConstants.Glog := (by decide); omega), by omega,
          ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stLog3]; exact hcode
      · simp only [stLog3]; rw [hpc]
      · simp only [stLog3]
      · simp only [stLog3, hmcS]
        rw [hgas, Sat256.subNat_sub_add_of_sub_sub, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stLog3]; exact hmem
      · simp only [stLog3]; rw [haw, hawout]
      · simp only [stLog3]; exact hrdata
      · simp only [stLog3]; exact hacc
      · simp only [stLog3]; exact hee
      · refine ⟨hσ₀.1, ?_⟩
        simp only [stLog3, logEntry, hσ₀.2, hee, hmem]

theorem RD.genLog3 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c d e : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: c :: d :: e :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.LOG3, .none))
    (hperm : ee.perm = true)
    (hov : t.length ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) t mem (M aw a b) rdata acc (k + 1)
      (C + (memExpansionCost aw a b + (375 + 8 * b.toNat + 3 * 375))) (logs.push (logEntry ee #[c, d, e] mem a b)) := by
  simpa only [GasConstants.Glog, GasConstants.Glogdata, GasConstants.Glogtopic] using
    (RD.log3 (memExpansionCost aw a b) (M aw a b) h hdec hperm rfl rfl hov)

/-- **LOG4**: pop `[offset, size, t1, t2, t3, t4]`, append a log over
    `mem[offset..offset+size]` with the four topics
    (cost `memExp + Glog + Glogdata·size + 4·Glogtopic`, pc += 1).  Requires `ee.perm`
    (aborts in static mode). -/
theorem RD.log4 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c d e f : UInt256} {t : List UInt256} (mcost : ℕ) (awout : UInt256)
    (h : RD fork code ee g s0 pc (a :: b :: c :: d :: e :: f :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.LOG4, .none)) (hperm : ee.perm = true)
    (hmc : Cₘ (M aw a b) - Cₘ aw = mcost)
    (hawout : UInt256.ofNat (MachineState.M aw.toNat a.toNat b.toNat) = awout)
    (hov : t.length ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) t mem awout rdata acc (k + 1)
      (C + (mcost + (GasConstants.Glog + GasConstants.Glogdata * b.toNat
        + 4 * GasConstants.Glogtopic))) (logs.push (logEntry ee #[c, d, e, f] mem a b)) := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata,
      hacc, hee, hσ₀⟩
  · exact Or.inl hoog
  · have hmcS : memoryExpansionCost s .LOG4 = mcost := by
      simpa only [memoryExpansionCost, memoryExpansionCost.μᵢ', haw, hstk,
        List.getElem!_cons_zero, List.getElem!_cons_succ, M] using hmc
    have hperms : s.executionEnv.perm = true := by rw [hee]; exact hperm
    have st := log4_xstep (fork := fork) hcode hpc hdec hperms hstk hov
    rw [hmcS] at st
    by_cases gg : g.toNat < C + (mcost
        + (GasConstants.Glog + GasConstants.Glogdata * b.toNat + 4 * GasConstants.Glogtopic))
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · refine Or.inr ⟨stLog4 s a b c d e f t,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_,
          (by have : 1 ≤ GasConstants.Glog := (by decide); omega), by omega,
          ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stLog4]; exact hcode
      · simp only [stLog4]; rw [hpc]
      · simp only [stLog4]
      · simp only [stLog4, hmcS]
        rw [hgas, Sat256.subNat_sub_add_of_sub_sub, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stLog4]; exact hmem
      · simp only [stLog4]; rw [haw, hawout]
      · simp only [stLog4]; exact hrdata
      · simp only [stLog4]; exact hacc
      · simp only [stLog4]; exact hee
      · refine ⟨hσ₀.1, ?_⟩
        simp only [stLog4, logEntry, hσ₀.2, hee, hmem]

theorem RD.genLog4 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c d e f : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: c :: d :: e :: f :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.LOG4, .none))
    (hperm : ee.perm = true)
    (hov : t.length ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) t mem (M aw a b) rdata acc (k + 1)
      (C + (memExpansionCost aw a b + (375 + 8 * b.toNat + 4 * 375))) (logs.push (logEntry ee #[c, d, e, f] mem a b)) := by
  simpa only [GasConstants.Glog, GasConstants.Glogdata, GasConstants.Glogtopic] using
    (RD.log4 (memExpansionCost aw a b) (M aw a b) h hdec hperm rfl rfl hov)

/-! ## Selector-dispatch arm — one `DUP1; PUSH4 selᵢ; EQ; PUSHk tgtᵢ; JUMPI`

A solc dispatcher is a chain of these arms.  Each consumes the 5 opcodes width-generically (the
target push via `pushConst`); the EQ outcome (`UInt256.eq selᵢ selWord`) decides taken vs. fall-
through, supplied as a hypothesis so the arm stays a pure opcode lemma — `evmSelectorDecode` couples
that outcome to `selᵢBytes == calldata[0:4]` at the call site.  Decode facts are stated at the
*threaded* pcs the chain produces (so the proof unifies with no normalization); a concrete caller
discharges each with `by decide`. -/

/-- The pcs within one selector arm starting at `armPc` with a width-`w` target push: the `PUSH4`,
    `EQ`, target-`PUSH`, and `JUMPI` positions, and `selArmNext` the fall-through (next arm) pc.
    Reducible, so the decode hypotheses read cleanly while the chain still unifies definitionally. -/
@[reducible] def selArmPush4Pc (armPc : UInt256) : UInt256 := armPc + ⟨1⟩
@[reducible] def selArmEqPc (armPc : UInt256) : UInt256 := armPc + ⟨1⟩ + UInt256.ofNat 5
@[reducible] def selArmPushTgtPc (armPc : UInt256) : UInt256 := armPc + ⟨1⟩ + UInt256.ofNat 5 + ⟨1⟩
@[reducible] def selArmJumpiPc (armPc : UInt256) (w : ℕ) : UInt256 :=
  armPc + ⟨1⟩ + UInt256.ofNat 5 + ⟨1⟩ + UInt256.ofNat w.succ
@[reducible] def selArmNextPc (armPc : UInt256) (w : ℕ) : UInt256 :=
  armPc + ⟨1⟩ + UInt256.ofNat 5 + ⟨1⟩ + UInt256.ofNat w.succ + ⟨1⟩

/-- Arm **taken** (`EQ ≠ 0`): jump to the matched body entry `tgt`, decoded selector word preserved. -/
theorem RD.selectorArmTaken {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {armPc selWord selNat tgt : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {width : ℕ} {op : Operation.POp} {rest : List UInt256}
    (h : RD fork code ee g s0 armPc (selWord :: rest) mem aw rdata acc k C logs)
    (hdup : decode code armPc = some (.DUP1, .none))
    (hpush4 : decode code (selArmPush4Pc armPc) = some (.Push .PUSH4, some (selNat, 4)))
    (heq : decode code (selArmEqPc armPc) = some (.EQ, .none))
    (hop : op ≠ .PUSH0)
    (hpushT : decode code (selArmPushTgtPc armPc) = some (.Push op, some (tgt, width)))
    (hjumpi : decode code (selArmJumpiPc armPc width) = some (.JUMPI, .none))
    (hb : UInt256.eq selNat selWord ≠ ⟨0⟩) (hjd : (D_J code 0).contains tgt = true)
    (hov : rest.length + 3 ≤ 1024) :
    RD fork code ee g s0 tgt (selWord :: rest) mem aw rdata acc (k + 5) (C + 22) logs :=
  h.dup1 hdup (by omega)
   |>.push4 selNat hpush4 (by simp only [List.length_cons]; omega)
   |>.eq heq (by simp only [List.length_cons]; omega)
   |>.pushConst tgt hop hpushT (by simp only [List.length_cons]; omega)
   |>.jumpiT hjumpi hb hjd (by simp only [List.length_cons]; omega)

/-- Arm **not taken** (`EQ = 0`): fall through to the next arm (`selArmNextPc`), selector word kept. -/
theorem RD.selectorArmNotTaken {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {armPc selWord selNat tgt : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {width : ℕ} {op : Operation.POp} {rest : List UInt256}
    (h : RD fork code ee g s0 armPc (selWord :: rest) mem aw rdata acc k C logs)
    (hdup : decode code armPc = some (.DUP1, .none))
    (hpush4 : decode code (selArmPush4Pc armPc) = some (.Push .PUSH4, some (selNat, 4)))
    (heq : decode code (selArmEqPc armPc) = some (.EQ, .none))
    (hop : op ≠ .PUSH0)
    (hpushT : decode code (selArmPushTgtPc armPc) = some (.Push op, some (tgt, width)))
    (hjumpi : decode code (selArmJumpiPc armPc width) = some (.JUMPI, .none))
    (hb : UInt256.eq selNat selWord = ⟨0⟩)
    (hov : rest.length + 3 ≤ 1024) :
    RD fork code ee g s0 (selArmNextPc armPc width) (selWord :: rest) mem aw rdata acc (k + 5) (C + 22) logs :=
  h.dup1 hdup (by omega)
   |>.push4 selNat hpush4 (by simp only [List.length_cons]; omega)
   |>.eq heq (by simp only [List.length_cons]; omega)
   |>.pushConst tgt hop hpushT (by simp only [List.length_cons]; omega)
   |>.jumpiNT hjumpi hb (by simp only [List.length_cons]; omega)

/-! ### Auto arms — selector/target read from the bytecode (width-generic)

The `selectorArm*` lemmas take `selNat`/`tgt`/`op`/`width` explicitly because `by decide` can't
infer them inside a decode metavariable.  These wrappers **extract** them from the bytecode
(`pushAt` reads a `PUSH`'s op/value/width), so a caller supplies only the running cursor and `by
decide` for each decode fact — no per-arm `(selNat := …) (tgt := …) (op := …) (width := …)`.  The
target push width stays generic (`PUSH1` or `PUSH2`, whichever the contract uses), read from the
bytecode. -/

/-- The `(op, value, width)` of a `PUSH` decoded at `pc` (junk fallback for a non-push). -/
def pushAt (code : ByteArray) (pc : UInt256) : Operation.POp × UInt256 × ℕ :=
  match decode code pc with
  | some (.Push op, some (v, w)) => (op, v, w)
  | _ => (.PUSH1, ⟨0⟩, 1)

/-- The arm's `PUSH4` selector value, read from the bytecode. -/
@[reducible] def armSelNat (code : ByteArray) (armPc : UInt256) : UInt256 :=
  (pushAt code (selArmPush4Pc armPc)).2.1
/-- The arm's target-push opcode (`PUSH1`/`PUSH2`/…), read from the bytecode. -/
@[reducible] def armTgtOp (code : ByteArray) (armPc : UInt256) : Operation.POp :=
  (pushAt code (selArmPushTgtPc armPc)).1
/-- The arm's jump target (the function body entry), read from the bytecode. -/
@[reducible] def armTgt (code : ByteArray) (armPc : UInt256) : UInt256 :=
  (pushAt code (selArmPushTgtPc armPc)).2.1
/-- The arm's target-push width (`1`/`2`), read from the bytecode. -/
@[reducible] def armTgtWidth (code : ByteArray) (armPc : UInt256) : ℕ :=
  (pushAt code (selArmPushTgtPc armPc)).2.2

/-- An arm at `armPc` is **well-formed**: decodes as `DUP1; PUSH4 selᵢ; EQ; PUSHk tgtᵢ; JUMPI`
    (selector/target/op/width read from the bytecode).  Bundling the six decode facts lets a caller
    discharge them with a single `by decide` and a dispatcher fold carry `∀ arm, armWellFormed`. -/
@[reducible] def armWellFormed (code : ByteArray) (armPc : UInt256) : Prop :=
  decode code armPc = some (.DUP1, .none)
  ∧ decode code (selArmPush4Pc armPc) = some (.Push .PUSH4, some (armSelNat code armPc, 4))
  ∧ decode code (selArmEqPc armPc) = some (.EQ, .none)
  ∧ armTgtOp code armPc ≠ .PUSH0
  ∧ decode code (selArmPushTgtPc armPc)
      = some (.Push (armTgtOp code armPc), some (armTgt code armPc, armTgtWidth code armPc))
  ∧ decode code (selArmJumpiPc armPc (armTgtWidth code armPc)) = some (.JUMPI, .none)

/-- Arm **taken**, opcode facts bundled as `armWellFormed` (one `by decide`). -/
theorem RD.selectorArmTakenAuto {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {armPc selWord : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ} {rest : List UInt256}
    (h : RD fork code ee g s0 armPc (selWord :: rest) mem aw rdata acc k C logs)
    (hwf : armWellFormed code armPc)
    (hb : UInt256.eq (armSelNat code armPc) selWord ≠ ⟨0⟩)
    (hjd : (D_J code 0).contains (armTgt code armPc) = true)
    (hov : rest.length + 3 ≤ 1024) :
    RD fork code ee g s0 (armTgt code armPc) (selWord :: rest) mem aw rdata acc (k + 5) (C + 22) logs := by
  obtain ⟨hdup, hpush4, heq, hopT, hpushT, hjumpi⟩ := hwf
  exact h.selectorArmTaken hdup hpush4 heq hopT hpushT hjumpi hb hjd hov

/-- Arm **not taken**, opcode facts bundled as `armWellFormed` (fall through to the next arm). -/
theorem RD.selectorArmNotTakenAuto {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {armPc selWord : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ} {rest : List UInt256}
    (h : RD fork code ee g s0 armPc (selWord :: rest) mem aw rdata acc k C logs)
    (hwf : armWellFormed code armPc)
    (hb : UInt256.eq (armSelNat code armPc) selWord = ⟨0⟩)
    (hov : rest.length + 3 ≤ 1024) :
    RD fork code ee g s0 (selArmNextPc armPc (armTgtWidth code armPc)) (selWord :: rest)
      mem aw rdata acc (k + 5) (C + 22) logs := by
  obtain ⟨hdup, hpush4, heq, hopT, hpushT, hjumpi⟩ := hwf
  exact h.selectorArmNotTaken hdup hpush4 heq hopT hpushT hjumpi hb hov

/-! ### Width-generic selector arms

Solc can encode a selector with fewer than four pushed bytes when the high selector byte is zero.
The arm shape is still `DUP1; PUSHw selᵢ; EQ; PUSHk tgtᵢ; JUMPI`; only the selector push width
changes. -/

@[reducible] def selArmPushSelPcW (armPc : UInt256) : UInt256 := armPc + ⟨1⟩
@[reducible] def selArmEqPcW (armPc : UInt256) (selWidth : ℕ) : UInt256 :=
  selArmPushSelPcW armPc + UInt256.ofNat selWidth.succ
@[reducible] def selArmPushTgtPcW (armPc : UInt256) (selWidth : ℕ) : UInt256 :=
  selArmEqPcW armPc selWidth + ⟨1⟩
@[reducible] def selArmJumpiPcW (armPc : UInt256) (selWidth tgtWidth : ℕ) : UInt256 :=
  selArmPushTgtPcW armPc selWidth + UInt256.ofNat tgtWidth.succ
@[reducible] def selArmNextPcW (armPc : UInt256) (selWidth tgtWidth : ℕ) : UInt256 :=
  selArmJumpiPcW armPc selWidth tgtWidth + ⟨1⟩

@[reducible] def armSelNatW (code : ByteArray) (armPc : UInt256) : UInt256 :=
  (pushAt code (selArmPushSelPcW armPc)).2.1
@[reducible] def armSelOpW (code : ByteArray) (armPc : UInt256) : Operation.POp :=
  (pushAt code (selArmPushSelPcW armPc)).1
@[reducible] def armTgtOpW (code : ByteArray) (armPc : UInt256) (selWidth : ℕ) :
    Operation.POp :=
  (pushAt code (selArmPushTgtPcW armPc selWidth)).1
@[reducible] def armTgtW (code : ByteArray) (armPc : UInt256) (selWidth : ℕ) : UInt256 :=
  (pushAt code (selArmPushTgtPcW armPc selWidth)).2.1
@[reducible] def armTgtWidthW (code : ByteArray) (armPc : UInt256) (selWidth : ℕ) : ℕ :=
  (pushAt code (selArmPushTgtPcW armPc selWidth)).2.2

@[reducible] def armWellFormedW (code : ByteArray) (armPc : UInt256) (selWidth : ℕ) : Prop :=
  decode code armPc = some (.DUP1, .none)
  ∧ armSelOpW code armPc ≠ .PUSH0
  ∧ decode code (selArmPushSelPcW armPc)
      = some (.Push (armSelOpW code armPc), some (armSelNatW code armPc, selWidth))
  ∧ decode code (selArmEqPcW armPc selWidth) = some (.EQ, .none)
  ∧ armTgtOpW code armPc selWidth ≠ .PUSH0
  ∧ decode code (selArmPushTgtPcW armPc selWidth)
      = some (.Push (armTgtOpW code armPc selWidth),
          some (armTgtW code armPc selWidth, armTgtWidthW code armPc selWidth))
  ∧ decode code (selArmJumpiPcW armPc selWidth (armTgtWidthW code armPc selWidth))
      = some (.JUMPI, .none)

theorem RD.selectorArmWidthTakenAuto {code : ByteArray} {ee : ExecutionEnv} {g : Sat256}
    {s0 : State} {armPc selWord : UInt256} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {acc : AccountMap}
    {k C : ℕ} {rest : List UInt256} (selWidth : ℕ)
    (h : RD fork code ee g s0 armPc (selWord :: rest) mem aw rdata acc k C logs)
    (hwf : armWellFormedW code armPc selWidth)
    (hb : UInt256.eq (armSelNatW code armPc) selWord ≠ ⟨0⟩)
    (hjd : (D_J code 0).contains (armTgtW code armPc selWidth) = true)
    (hov : rest.length + 3 ≤ 1024) :
    RD fork code ee g s0 (armTgtW code armPc selWidth) (selWord :: rest)
      mem aw rdata acc (k + 5) (C + 22) logs := by
  obtain ⟨hdup, hopSel, hpushSel, heq, hopT, hpushT, hjumpi⟩ := hwf
  exact h.dup1 hdup (by omega)
    |>.pushConst (armSelNatW code armPc) hopSel hpushSel
        (by simp only [List.length_cons]; omega)
    |>.eq heq (by simp only [List.length_cons]; omega)
    |>.pushConst (armTgtW code armPc selWidth) hopT hpushT
        (by simp only [List.length_cons]; omega)
    |>.jumpiT hjumpi hb hjd (by simp only [List.length_cons]; omega)

theorem RD.selectorArmWidthNotTakenAuto {code : ByteArray} {ee : ExecutionEnv} {g : Sat256}
    {s0 : State} {armPc selWord : UInt256} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {acc : AccountMap}
    {k C : ℕ} {rest : List UInt256} (selWidth : ℕ)
    (h : RD fork code ee g s0 armPc (selWord :: rest) mem aw rdata acc k C logs)
    (hwf : armWellFormedW code armPc selWidth)
    (hb : UInt256.eq (armSelNatW code armPc) selWord = ⟨0⟩)
    (hov : rest.length + 3 ≤ 1024) :
    RD fork code ee g s0
      (selArmNextPcW armPc selWidth (armTgtWidthW code armPc selWidth))
      (selWord :: rest) mem aw rdata acc (k + 5) (C + 22) logs := by
  obtain ⟨hdup, hopSel, hpushSel, heq, hopT, hpushT, hjumpi⟩ := hwf
  exact h.dup1 hdup (by omega)
    |>.pushConst (armSelNatW code armPc) hopSel hpushSel
        (by simp only [List.length_cons]; omega)
    |>.eq heq (by simp only [List.length_cons]; omega)
    |>.pushConst (armTgtW code armPc selWidth) hopT hpushT
        (by simp only [List.length_cons]; omega)
    |>.jumpiNT hjumpi hb (by simp only [List.length_cons]; omega)

/-! ### Selector split — one `DUP1; PUSH4 pivot; GT; PUSHk tgt; JUMPI`

Solc switches from a linear selector chain to a binary-search split for larger contracts.  The
shape is identical to a selector arm except the comparison is `GT` rather than `EQ`; the boolean is
therefore `UInt256.gt pivot selWord`. -/

/-- A binary-search selector split at `splitPc` is well-formed:
    `DUP1; PUSH4 pivot; GT; PUSHk tgt; JUMPI`. -/
@[reducible] def selectorSplitWellFormed (code : ByteArray) (splitPc : UInt256) : Prop :=
  decode code splitPc = some (.DUP1, .none)
  ∧ decode code (selArmPush4Pc splitPc)
      = some (.Push .PUSH4, some (armSelNat code splitPc, 4))
  ∧ decode code (selArmEqPc splitPc) = some (.GT, .none)
  ∧ armTgtOp code splitPc ≠ .PUSH0
  ∧ decode code (selArmPushTgtPc splitPc)
      = some (.Push (armTgtOp code splitPc), some (armTgt code splitPc, armTgtWidth code splitPc))
  ∧ decode code (selArmJumpiPc splitPc (armTgtWidth code splitPc)) = some (.JUMPI, .none)

/-- Selector split **taken** (`pivot > selWord`): jump to the low-half target. -/
theorem RD.selectorSplitTaken {code : ByteArray} {ee : ExecutionEnv} {g : Sat256}
    {s0 : State} {splitPc selWord pivot tgt : UInt256} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {acc : AccountMap}
    {k C : ℕ} {width : ℕ} {op : Operation.POp} {rest : List UInt256}
    (h : RD fork code ee g s0 splitPc (selWord :: rest) mem aw rdata acc k C logs)
    (hdup : decode code splitPc = some (.DUP1, .none))
    (hpush4 : decode code (selArmPush4Pc splitPc) = some (.Push .PUSH4, some (pivot, 4)))
    (hgt : decode code (selArmEqPc splitPc) = some (.GT, .none))
    (hop : op ≠ .PUSH0)
    (hpushT : decode code (selArmPushTgtPc splitPc) = some (.Push op, some (tgt, width)))
    (hjumpi : decode code (selArmJumpiPc splitPc width) = some (.JUMPI, .none))
    (hb : UInt256.gt pivot selWord ≠ ⟨0⟩) (hjd : (D_J code 0).contains tgt = true)
    (hov : rest.length + 3 ≤ 1024) :
    RD fork code ee g s0 tgt (selWord :: rest) mem aw rdata acc (k + 5) (C + 22) logs :=
  h.dup1 hdup (by omega)
   |>.push4 pivot hpush4 (by simp only [List.length_cons]; omega)
   |>.gt hgt (by simp only [List.length_cons]; omega)
   |>.pushConst tgt hop hpushT (by simp only [List.length_cons]; omega)
   |>.jumpiT hjumpi hb hjd (by simp only [List.length_cons]; omega)

/-- Selector split **not taken** (`pivot > selWord = 0`): fall through to the high half. -/
theorem RD.selectorSplitNotTaken {code : ByteArray} {ee : ExecutionEnv} {g : Sat256}
    {s0 : State} {splitPc selWord pivot tgt : UInt256} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {acc : AccountMap}
    {k C : ℕ} {width : ℕ} {op : Operation.POp} {rest : List UInt256}
    (h : RD fork code ee g s0 splitPc (selWord :: rest) mem aw rdata acc k C logs)
    (hdup : decode code splitPc = some (.DUP1, .none))
    (hpush4 : decode code (selArmPush4Pc splitPc) = some (.Push .PUSH4, some (pivot, 4)))
    (hgt : decode code (selArmEqPc splitPc) = some (.GT, .none))
    (hop : op ≠ .PUSH0)
    (hpushT : decode code (selArmPushTgtPc splitPc) = some (.Push op, some (tgt, width)))
    (hjumpi : decode code (selArmJumpiPc splitPc width) = some (.JUMPI, .none))
    (hb : UInt256.gt pivot selWord = ⟨0⟩) (hov : rest.length + 3 ≤ 1024) :
    RD fork code ee g s0 (selArmNextPc splitPc width) (selWord :: rest)
      mem aw rdata acc (k + 5) (C + 22) logs :=
  h.dup1 hdup (by omega)
   |>.push4 pivot hpush4 (by simp only [List.length_cons]; omega)
   |>.gt hgt (by simp only [List.length_cons]; omega)
   |>.pushConst tgt hop hpushT (by simp only [List.length_cons]; omega)
   |>.jumpiNT hjumpi hb (by simp only [List.length_cons]; omega)

/-- Selector split **taken**, with opcode facts bundled as `selectorSplitWellFormed`. -/
theorem RD.selectorSplitTakenAuto {code : ByteArray} {ee : ExecutionEnv} {g : Sat256}
    {s0 : State} {splitPc selWord : UInt256} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {acc : AccountMap}
    {k C : ℕ} {rest : List UInt256}
    (h : RD fork code ee g s0 splitPc (selWord :: rest) mem aw rdata acc k C logs)
    (hwf : selectorSplitWellFormed code splitPc)
    (hb : UInt256.gt (armSelNat code splitPc) selWord ≠ ⟨0⟩)
    (hjd : (D_J code 0).contains (armTgt code splitPc) = true)
    (hov : rest.length + 3 ≤ 1024) :
    RD fork code ee g s0 (armTgt code splitPc) (selWord :: rest)
      mem aw rdata acc (k + 5) (C + 22) logs := by
  obtain ⟨hdup, hpush4, hgt, hopT, hpushT, hjumpi⟩ := hwf
  exact h.selectorSplitTaken hdup hpush4 hgt hopT hpushT hjumpi hb hjd hov

/-- Selector split **not taken**, with opcode facts bundled as `selectorSplitWellFormed`. -/
theorem RD.selectorSplitNotTakenAuto {code : ByteArray} {ee : ExecutionEnv} {g : Sat256}
    {s0 : State} {splitPc selWord : UInt256} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {acc : AccountMap}
    {k C : ℕ} {rest : List UInt256}
    (h : RD fork code ee g s0 splitPc (selWord :: rest) mem aw rdata acc k C logs)
    (hwf : selectorSplitWellFormed code splitPc)
    (hb : UInt256.gt (armSelNat code splitPc) selWord = ⟨0⟩)
    (hov : rest.length + 3 ≤ 1024) :
    RD fork code ee g s0 (selArmNextPc splitPc (armTgtWidth code splitPc)) (selWord :: rest)
      mem aw rdata acc (k + 5) (C + 22) logs := by
  obtain ⟨hdup, hpush4, hgt, hopT, hpushT, hjumpi⟩ := hwf
  exact h.selectorSplitNotTaken hdup hpush4 hgt hopT hpushT hjumpi hb hov

/-- Selector split **taken**, with the bytecode-derived target/op/width resolved explicitly.

Use this variant when the caller already has concrete generated-code facts.  It keeps the result
from containing reducible `armTgt` projections, so later `simpa` steps do not unfold large bytecode
constants while trying to identify the jump target. -/
theorem RD.selectorSplitTakenResolved {code : ByteArray} {ee : ExecutionEnv} {g : Sat256}
    {s0 : State} {splitPc selWord tgt : UInt256} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {acc : AccountMap}
    {k C width : ℕ} {op : Operation.POp} {rest : List UInt256}
    (h : RD fork code ee g s0 splitPc (selWord :: rest) mem aw rdata acc k C logs)
    (hwf : selectorSplitWellFormed code splitPc)
    (hopEq : armTgtOp code splitPc = op)
    (htgtEq : armTgt code splitPc = tgt)
    (hwidthEq : armTgtWidth code splitPc = width)
    (hb : UInt256.gt (armSelNat code splitPc) selWord ≠ ⟨0⟩)
    (hjd : (D_J code 0).contains tgt = true)
    (hov : rest.length + 3 ≤ 1024) :
    RD fork code ee g s0 tgt (selWord :: rest) mem aw rdata acc (k + 5) (C + 22) logs := by
  obtain ⟨hdup, hpush4, hgt, hopT, hpushT, hjumpi⟩ := hwf
  exact h.selectorSplitTaken (pivot := armSelNat code splitPc) (tgt := tgt) (width := width)
    (op := op) hdup hpush4 hgt (by simpa [hopEq] using hopT)
    (by simpa [hopEq, htgtEq, hwidthEq] using hpushT)
    (by simpa [hwidthEq] using hjumpi) hb hjd hov

/-- Selector split **not taken**, with the bytecode-derived target/op/width and next pc resolved.

This is the fall-through counterpart to `RD.selectorSplitTakenResolved`; the named `nextPc`
prevents callers from reducing `armTgtWidth` through generated bytecode during defeq. -/
theorem RD.selectorSplitNotTakenResolved {code : ByteArray} {ee : ExecutionEnv} {g : Sat256}
    {s0 : State} {splitPc selWord tgt nextPc : UInt256} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {acc : AccountMap}
    {k C width : ℕ} {op : Operation.POp} {rest : List UInt256}
    (h : RD fork code ee g s0 splitPc (selWord :: rest) mem aw rdata acc k C logs)
    (hwf : selectorSplitWellFormed code splitPc)
    (hopEq : armTgtOp code splitPc = op)
    (htgtEq : armTgt code splitPc = tgt)
    (hwidthEq : armTgtWidth code splitPc = width)
    (hnextEq : selArmNextPc splitPc width = nextPc)
    (hb : UInt256.gt (armSelNat code splitPc) selWord = ⟨0⟩)
    (hov : rest.length + 3 ≤ 1024) :
    RD fork code ee g s0 nextPc (selWord :: rest) mem aw rdata acc (k + 5) (C + 22) logs := by
  rw [← hnextEq]
  obtain ⟨hdup, hpush4, hgt, hopT, hpushT, hjumpi⟩ := hwf
  exact h.selectorSplitNotTaken (pivot := armSelNat code splitPc) (tgt := tgt) (width := width)
    (op := op) hdup hpush4 hgt (by simpa [hopEq] using hopT)
    (by simpa [hopEq, htgtEq, hwidthEq] using hpushT)
    (by simpa [hwidthEq] using hjumpi) hb hov

/-- The pc of the `n`-th arm from `start`, each arm's width read from the bytecode (so it threads
    `PUSH1` and `PUSH2` target arms alike). -/
def nthArmPc (code : ByteArray) (start : UInt256) : ℕ → UInt256
  | 0 => start
  | n + 1 => nthArmPc code (selArmNextPc start (armTgtWidth code start)) n

/-- **Dispatcher fold.**  From the first arm with the selector word on top, skip arms `0 … i-1`
    (`heq0`: none match) and take arm `i` (`htake`: it matches), reaching its body entry `bodyPC`.
    The per-arm opcode facts are the single `∀`-hypothesis `hwf` — at a concrete call discharged by
    one `intro/interval_cases/decide`, replacing six `by decide`s per arm. -/
theorem RD.dispatchTo {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {selWord : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {rest : List UInt256}
    (bodyPC : UInt256) :
    ∀ (i : ℕ) {start : UInt256} {k C : ℕ}
      (_ : RD fork code ee g s0 start (selWord :: rest) mem aw rdata acc k C logs)
      (_ : ∀ j, j ≤ i → armWellFormed code (nthArmPc code start j))
      (_ : ∀ j, j < i → UInt256.eq (armSelNat code (nthArmPc code start j)) selWord = ⟨0⟩)
      (_ : UInt256.eq (armSelNat code (nthArmPc code start i)) selWord ≠ ⟨0⟩)
      (_ : (D_J code 0).contains (armTgt code (nthArmPc code start i)) = true)
      (_ : armTgt code (nthArmPc code start i) = bodyPC)
      (_ : rest.length + 3 ≤ 1024),
      ∃ k' C', RD fork code ee g s0 bodyPC (selWord :: rest) mem aw rdata acc k' C' logs := by
  intro i
  induction i with
  | zero =>
    intro start k C h hwf _ htake hjd hbody hov
    have key : RD fork code ee g s0 bodyPC (selWord :: rest) mem aw rdata acc (k + 5) (C + 22) logs := by
      have hbody' : armTgt code start = bodyPC := hbody
      rw [← hbody']
      exact h.selectorArmTakenAuto (hwf 0 (le_refl 0)) htake hjd hov
    exact ⟨_, _, key⟩
  | succ n ih =>
    intro start k C h hwf heq0 htake hjd hbody hov
    exact ih (h.selectorArmNotTakenAuto (hwf 0 (Nat.zero_le _)) (heq0 0 (Nat.succ_pos n)) hov)
      (fun j hj => hwf (j + 1) (by omega)) (fun j hj => heq0 (j + 1) (by omega))
      htake hjd hbody hov


/-- The substate a `CALL` hands to `Θ` keeps the caller's logs. -/
@[simp] theorem callSubstate_logSeries (σ : AccountMap) (t : AccountAddress) (A : Substate) :
    (Ethereum.EVM.callSubstate fork σ t A).logSeries = A.logSeries := by
  unfold Ethereum.EVM.callSubstate
  split
  · split <;> rfl
  · rfl

set_option maxHeartbeats 1000000 in
/-- **CALL** (value 0) as an `RD → RD` combinator.  From a cursor at the `CALL` pc with the
    7 stack args `[gas, target, 0, inOff, inSize, outOff, outSize, …t]`, perform the *opaque*
    external message call `Θ` and advance to the successor: the result `(σ', A', z, o)` is
    abstracted (no assumption on the callee's code), the return bytes `o` are written to memory,
    the status flag `z` is pushed, and the account map and the logs advance to `σ'` and
    `A'.logSeries`.  The callee's input substate `A_in` holds the caller's logs.  The same `Θ` is what the
    Stele-side `externalCall` invokes, so the two coincide by construction.  Gas is existential:
    the successor gas is expressed through the charged delta `gc - returnedGas`. -/
theorem RD.call {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {σ : AccountMap} {k C : ℕ}
    {gasArg target inOffset inSize outOffset outSize : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc
          (gasArg :: target :: ⟨0⟩ :: inOffset :: inSize :: outOffset :: outSize :: t)
          mem aw rdata σ k C logs)
    (hdec : decode code pc = some (.CALL, .none))
    (hdepth : ee.depth.val < 1024)
    (hov : t.length + 1 ≤ 1024) :
    ∃ (σ' : AccountMap)
      (z : Bool) (o : ByteArray) (A_in A' : Substate) (callGas : UInt256) (k' C' : ℕ),
      (∃ g'' : UInt256,
        (σ', g'', A', z, o) = Ethereum.EVM.Θ fork σ s0.σ₀ A_in
          (AccountAddress.ofUInt256 (UInt256.ofNat ee.codeOwner)) ee.sender
          (AccountAddress.ofUInt256 target) (toExecute fork σ (AccountAddress.ofUInt256 target))
          callGas (UInt256.ofNat ee.gasPrice) ⟨0⟩ ⟨0⟩
          (mem.readWithPadding inOffset.toNat inSize.toNat) (ee.depth + 1) ee.header ee.blobVersionedHashes ee.blocks ee.perm)
      ∧ A_in.logSeries = logs
      ∧ RD fork code ee g s0 (pc + ⟨1⟩) ((if z then ⟨1⟩ else ⟨0⟩) :: t)
          (o.write 0 mem outOffset.toNat (min outSize (UInt256.ofNat o.size)).toNat)
          (UInt256.ofNat (MachineState.M (MachineState.M aw.toNat inOffset.toNat inSize.toNat)
            outOffset.toNat outSize.toNat))
          o σ' k' C' A'.logSeries
      ∧ o.size < UInt256.size := by
  unfold RD at h
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · -- OOG: default witnesses; the Θ-link is tuple-eta (rfl), the RD part is OOG.
    exact ⟨_, _, _, { (default : Substate) with logSeries := logs }, _, ⟨0⟩, k, C, ⟨_, rfl⟩, rfl,
      (by unfold RD; exact Or.inl hoog),
      (by
        exact Theta_returnData_size_lt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          (Reasoning.Reach.readWithPadding_size_lt_uint256_of_word _ inOffset inSize))⟩
  · -- reach the CALL cursor `s`; reduce `step_call` (value 0, depth < 1024)
    have hd : decode s.executionEnv.code s.machineState.pc = some (.CALL, .none) := by
      rw [hcode, hpc]; exact hdec
    have hdepth' : s.executionEnv.depth.val < 1024 := by rw [hee]; exact hdepth
    have st := step_call (fork := fork) s hd
    rw [hstk] at st
    have hovF : (t.length + 1 + 1 + 1 + 1 + 1 + 1 + 1 - 7 + 1 > 1024) = False := eq_false (by omega)
    have hstaticF : (¬ s.executionEnv.perm = true ∧ ({val := 0} : UInt256) ≠ {val := 0}) = False :=
      eq_false (by rintro ⟨_, h2⟩; exact h2 rfl)
    have hdepthLt : s.executionEnv.depth < 1024 := by rw [Fin.lt_def]; exact hdepth'
    have hbal : ∀ y : UInt256, (({val := 0} : UInt256) ≤ y) = True := fun y => eq_true (Fin.zero_le _)
    have hgtF : ∀ y : UInt256, (({val := 0} : UInt256) > y) = False := fun y => eq_false (Fin.not_lt_zero _)
    have hdeqF : (s.executionEnv.depth == 1024) = false := by
      rw [beq_eq_false_iff_ne]; intro hh; rw [hh] at hdepth'; exact absurd hdepth' (by decide)
    simp only [List.length_cons, hovF, hstaticF, if_false, hdepthLt, hbal, hgtF, hdeqF,
      and_true, if_true, Bool.or_false] at st
    rw [collapse_two_stage, hcode] at st
    -- st : Xstep (D_J code 0) s = if (gas < memCost+gasCost) then OOG else .ok (SUCC, none)
    -- Step the cursor with `X_peel`, then `split` on the (unnamed) gas guard so SUCC stays concrete.
    have hfuel : g.toNat + 1 - k = (g.toNat - k) + 1 := by omega
    have hXP := hX.trans (hfuel.symm ▸ X_peel (f := g.toNat - k) st)
    -- hXP : X (g+1) s0 = if (gas < memCost+gasCost) then OOG else X (g-k) SUCC
    split at hXP
    · -- OOG: the whole run is out of gas (RD absorbs it); Θ-link via default witnesses.
      exact ⟨_, _, _, { (default : Substate) with logSeries := logs }, _, ⟨0⟩, k, C, ⟨_, rfl⟩, rfl,
        (by unfold RD; exact Or.inl hXP),
        (by
          exact Theta_returnData_size_lt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
            (Reasoning.Reach.readWithPadding_size_lt_uint256_of_word _ inOffset inSize))⟩
    · -- success: SUCC is concrete in hXP.  Emit `Or.inr ⟨SUCC, …⟩` with field projections,
      -- the gas-refund arithmetic (`C' = g - SUCC.gas`), and the Θ-link by tuple-eta.
      rename_i hP
      set mc := memoryExpansionCost s Operation.CALL with hmc
      set gc := Ccall fork (AccountAddress.ofUInt256 target) (AccountAddress.ofUInt256 target) { val := 0 } gasArg
        s.accountMap
        { pc := s.machineState.pc, stack := s.machineState.stack, execLength := s.machineState.execLength,
          gasAvailable := s.machineState.gasAvailable.subNat mc,
          activeWords := s.machineState.activeWords, memory := s.machineState.memory,
          returnData := s.machineState.returnData, H_return := s.machineState.H_return } s.substate with hgc
      set G := Ccallgas fork (AccountAddress.ofUInt256 target) (AccountAddress.ofUInt256 target) { val := 0 } gasArg
        s.accountMap
        { pc := s.machineState.pc, stack := s.machineState.stack, execLength := s.machineState.execLength + 1,
          gasAvailable := s.machineState.gasAvailable.subNat mc,
          activeWords := s.machineState.activeWords, memory := s.machineState.memory,
          returnData := s.machineState.returnData, H_return := s.machineState.H_return } s.substate with hG
      set cg := UInt256.ofNat G with hcg
      set ce := Cextra fork (AccountAddress.ofUInt256 target) (AccountAddress.ofUInt256 target) { val := 0 }
        s.accountMap s.substate with hce
      set θs := Θ fork s.accountMap s.σ₀ (Ethereum.EVM.callSubstate fork s.accountMap (AccountAddress.ofUInt256 target) s.substate)
        (AccountAddress.ofUInt256 (UInt256.ofNat ↑s.executionEnv.codeOwner)) s.executionEnv.sender
        (AccountAddress.ofUInt256 target) (toExecute fork s.accountMap (AccountAddress.ofUInt256 target))
        cg (UInt256.ofNat s.executionEnv.gasPrice) { val := 0 } { val := 0 }
        (s.machineState.memory.readWithPadding inOffset.toNat inSize.toNat) (s.executionEnv.depth + 1)
        s.executionEnv.header s.executionEnv.blobVersionedHashes s.executionEnv.blocks
        s.executionEnv.perm with hθs
      set gv := (s.machineState.gasAvailable.subNat mc).subNat (gc - θs.2.1.toNat) with hgv
      have hσ : s.accountMap = σ := hacc
      have hw1 : s.σ₀ = s0.σ₀ := hσ₀.1
      -- gas arithmetic
      have haN : s.machineState.gasAvailable.toNat < UInt256.size := s.machineState.gasAvailable.isLt
      have hPle : mc + gc ≤ s.machineState.gasAvailable.toNat := Nat.le_of_not_lt hP
      have hmcle : mc ≤ s.machineState.gasAvailable.toNat := by omega
      have hretle : θs.2.1.toNat ≤ cg.toNat := by
        rw [hθs]
        exact Theta_returnedGas_le s.accountMap s.σ₀ (Ethereum.EVM.callSubstate fork s.accountMap (AccountAddress.ofUInt256 target) s.substate)
          (AccountAddress.ofUInt256 (UInt256.ofNat ↑s.executionEnv.codeOwner)) s.executionEnv.sender
          (AccountAddress.ofUInt256 target) (toExecute fork s.accountMap (AccountAddress.ofUInt256 target))
          cg (UInt256.ofNat s.executionEnv.gasPrice) { val := 0 } { val := 0 }
          (s.machineState.memory.readWithPadding inOffset.toNat inSize.toNat) (s.executionEnv.depth + 1)
          s.executionEnv.header s.executionEnv.blobVersionedHashes s.executionEnv.blocks s.executionEnv.perm
      have hcgle : cg.toNat ≤ G := by
        have h : cg.toNat = G % UInt256.size := by rw [hcg]; rfl
        rw [h]; exact Nat.mod_le _ _
      have hgcG : gc = G + ce := by rw [hgc, hG, hce]; rfl
      have hce1 : 1 ≤ ce := by
        rw [hce]
        have hcacc : 1 ≤ Caccess (AccountAddress.ofUInt256 target) s.substate := by
          unfold Caccess; split <;> decide
        unfold Cextra; omega
      have hg''le : θs.2.1.toNat + 1 ≤ gc := by omega
      have hgcle' : gc ≤ (s.machineState.gasAvailable.subNat mc).toNat := by
        rw [toNat_sub_ofNat hmcle]; omega
      have hgvN : gv = (s.machineState.gasAvailable.subNat mc).subNat (gc - θs.2.1.toNat) := by
        rw [hgv]
      have hgasN : s.machineState.gasAvailable.toNat = g.toNat - C := by
        rw [hgas, Sat256.subNat_toNat]
      have hrefundCostPos : 1 ≤ gc - θs.2.1.toNat := by omega
      set callCharge := mc + (gc - θs.2.1.toNat) with hcallCharge
      have hcallChargePos : 1 ≤ callCharge := by
        rw [hcallCharge]
        omega
      have hcallChargeLeGas : callCharge ≤ s.machineState.gasAvailable.toNat := by
        rw [hcallCharge]
        have hdeltaLe : gc - θs.2.1.toNat ≤ gc := Nat.sub_le _ _
        omega
      have hCcallCharge : C + callCharge ≤ g.toNat := by
        rw [hgasN] at hcallChargeLeGas
        omega
      have hgvGas : gv = g.subNat (C + callCharge) := by
        rw [hgv, hgas, hcallCharge]
        rw [Sat256.subNat_sub_add_of_sub_sub, Sat256.subNat_sub_add_of_sub_sub]
      have hgkey : gv.toNat + k + 1 ≤ g.toNat := by
        rw [hgvGas, Sat256.subNat_toNat]
        omega
      rw [show g.toNat - k = g.toNat + 1 - (k + 1) from by omega] at hXP
      -- assemble the conclusion
      refine ⟨θs.1, θs.2.2.2.1, θs.2.2.2.2,
        (Ethereum.EVM.callSubstate fork s.accountMap (AccountAddress.ofUInt256 target) s.substate),
        θs.2.2.1, cg, k + 1, C + callCharge, ⟨θs.2.1, ?_⟩, ?_, ?_, ?_⟩
      · -- Θ-link: rewrite cursor fields to the world/ee/acc form, then tuple-eta
        rw [← hee, ← hσ, ← hmem, ← hw1, ← hθs]
      · exact (callSubstate_logSeries _ _ _).trans hσ₀.2
      · -- RD on the successor `SUCC` (inferred from `hXP`'s `X` equation)
        unfold RD
        refine Or.inr ⟨_, hXP, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact hcode
        · rw [hpc]
        · cases θs.2.2.2.1 <;> rfl
        · show gv = g.subNat (C + callCharge)
          exact hgvGas
        · show k + 1 ≤ C + callCharge
          rw [hcallCharge]
          omega
        · exact hCcallCharge
        · rw [hmem]
        · rw [haw]
        · rfl
        · rfl
        · exact hee
        · exact ⟨hσ₀.1, rfl⟩
      · rw [hθs]
        exact Ethereum.EVM.theta_projection_output_size_lt_uint256
          s.accountMap s.σ₀ (Ethereum.EVM.callSubstate fork s.accountMap (AccountAddress.ofUInt256 target) s.substate)
          (AccountAddress.ofUInt256 (UInt256.ofNat ↑s.executionEnv.codeOwner))
          s.executionEnv.sender (AccountAddress.ofUInt256 target)
          (toExecute fork s.accountMap (AccountAddress.ofUInt256 target))
          (s.machineState.memory.readWithPadding inOffset.toNat inSize.toNat)
          cg (UInt256.ofNat s.executionEnv.gasPrice) { val := 0 } { val := 0 }
          (s.executionEnv.depth + 1) s.executionEnv.header s.executionEnv.blobVersionedHashes s.executionEnv.blocks s.executionEnv.perm
          (Reasoning.Reach.readWithPadding_size_lt_uint256_of_word _ inOffset inSize)

/-- `RD.call` specialized to Solidity's empty-call-data / no-return-copy pattern.

When both `inSize` and `outSize` are zero, the input to `Θ` is `ByteArray.empty` and copying the
callee return bytes leaves memory unchanged.  The active-word expression is kept explicit so callers
can rewrite it with their own local active-word facts. -/
theorem RD.callEmptyInOut {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {σ : AccountMap} {k C : ℕ}
    {gasArg target inOffset outOffset : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc
          (gasArg :: target :: ⟨0⟩ :: inOffset :: ⟨0⟩ :: outOffset :: ⟨0⟩ :: t)
          mem aw rdata σ k C logs)
    (hdec : decode code pc = some (.CALL, .none))
    (hdepth : ee.depth.val < 1024)
    (hov : t.length + 1 ≤ 1024) :
    ∃ (σ' : AccountMap)
      (z : Bool) (o : ByteArray) (A_in A' : Substate) (callGas : UInt256) (k' C' : ℕ),
      (∃ g'' : UInt256,
        (σ', g'', A', z, o) = Ethereum.EVM.Θ fork σ s0.σ₀ A_in
          (AccountAddress.ofUInt256 (UInt256.ofNat ee.codeOwner)) ee.sender
          (AccountAddress.ofUInt256 target) (toExecute fork σ (AccountAddress.ofUInt256 target))
          callGas (UInt256.ofNat ee.gasPrice) ⟨0⟩ ⟨0⟩
          ByteArray.empty (ee.depth + 1) ee.header ee.blobVersionedHashes ee.blocks ee.perm)
      ∧ A_in.logSeries = logs
      ∧ RD fork code ee g s0 (pc + ⟨1⟩) ((if z then ⟨1⟩ else ⟨0⟩) :: t)
          mem
          (UInt256.ofNat (MachineState.M (MachineState.M aw.toNat inOffset.toNat
            (⟨0⟩ : UInt256).toNat) outOffset.toNat (⟨0⟩ : UInt256).toNat))
          o σ' k' C' A'.logSeries
      ∧ o.size < UInt256.size := by
  obtain ⟨σ', z, o, A_in, A', callGas, k', C', hΘ, hin, rd, hoSize⟩ :=
    RD.call h hdec hdepth hov
  have hmin : (min (⟨0⟩ : UInt256) (UInt256.ofNat o.size)).toNat = 0 := by
    have hle : (⟨0⟩ : UInt256) ≤ UInt256.ofNat o.size := by
      show (0 : Nat) ≤ (UInt256.ofNat o.size).val.val
      exact Nat.zero_le _
    simp [min, hle]
  have hcd : mem.readWithPadding inOffset.toNat (⟨0⟩ : UInt256).toNat = ByteArray.empty := by
    exact byteArray_readWithPadding_zero _ _
  have hΘ' : ∃ g'' : UInt256,
      (σ', g'', A', z, o) = Ethereum.EVM.Θ fork σ s0.σ₀ A_in
        (AccountAddress.ofUInt256 (UInt256.ofNat ee.codeOwner)) ee.sender
        (AccountAddress.ofUInt256 target) (toExecute fork σ (AccountAddress.ofUInt256 target))
        callGas (UInt256.ofNat ee.gasPrice) ⟨0⟩ ⟨0⟩
        ByteArray.empty (ee.depth + 1) ee.header ee.blobVersionedHashes ee.blocks ee.perm := by
    rcases hΘ with ⟨g'', hΘeq⟩
    refine ⟨g'', ?_⟩
    rw [hcd] at hΘeq
    exact hΘeq
  rw [hmin, byteArray_write_len_zero] at rd
  exact ⟨σ', z, o, A_in, A', callGas, k', C', hΘ', hin, rd, hoSize⟩

set_option maxHeartbeats 1000000 in
/-- **CALL** (arbitrary value, call-made branch) as an `RD → RD` combinator.

This is the value-parametric analogue of `RD.call`.  The EVM invokes `Θ` only when the call is not
static, the caller has enough balance for the transferred value, and the depth is below 1024; those
facts are hypotheses here.  The zero-value `RD.call` keeps the smaller statement used by existing
proofs. -/
theorem RD.callValueMadeOr {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {σ : AccountMap} {k C : ℕ}
    {gasArg target valueWord inOffset inSize outOffset outSize : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc
          (gasArg :: target :: valueWord :: inOffset :: inSize :: outOffset :: outSize :: t)
          mem aw rdata σ k C logs)
    (hdec : decode code pc = some (.CALL, .none))
    (hperm : ee.perm = true ∨ valueWord = ⟨0⟩)
    (hbalance : valueWord ≤ (σ.get? ee.codeOwner |>.elim ⟨0⟩ (·.balance)))
    (hdepth : ee.depth.val < 1024)
    (hov : t.length + 1 ≤ 1024) :
    ∃ (σ' : AccountMap)
      (z : Bool) (o : ByteArray) (A_in A' : Substate) (callGas : UInt256) (k' C' : ℕ),
      (∃ g'' : UInt256,
        (σ', g'', A', z, o) = Ethereum.EVM.Θ fork σ s0.σ₀ A_in
          (AccountAddress.ofUInt256 (UInt256.ofNat ee.codeOwner)) ee.sender
          (AccountAddress.ofUInt256 target) (toExecute fork σ (AccountAddress.ofUInt256 target))
          callGas (UInt256.ofNat ee.gasPrice) valueWord valueWord
          (mem.readWithPadding inOffset.toNat inSize.toNat) (ee.depth + 1) ee.header ee.blobVersionedHashes ee.blocks ee.perm)
      ∧ A_in.logSeries = logs
      ∧ RD fork code ee g s0 (pc + ⟨1⟩) ((if z then ⟨1⟩ else ⟨0⟩) :: t)
          (o.write 0 mem outOffset.toNat (min outSize (UInt256.ofNat o.size)).toNat)
          (UInt256.ofNat (MachineState.M (MachineState.M aw.toNat inOffset.toNat inSize.toNat)
            outOffset.toNat outSize.toNat))
          o σ' k' C' A'.logSeries
      ∧ o.size < UInt256.size := by
  unfold RD at h
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact ⟨_, _, _, { (default : Substate) with logSeries := logs }, _, ⟨0⟩, k, C, ⟨_, rfl⟩, rfl,
      (by unfold RD; exact Or.inl hoog),
      (by
        exact Theta_returnData_size_lt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          (Reasoning.Reach.readWithPadding_size_lt_uint256_of_word _ inOffset inSize))⟩
  · have hd : decode s.executionEnv.code s.machineState.pc = some (.CALL, .none) := by
      rw [hcode, hpc]; exact hdec
    have hdepth' : s.executionEnv.depth.val < 1024 := by rw [hee]; exact hdepth
    have st := step_call (fork := fork) s hd
    rw [hstk] at st
    have hovF : (t.length + 1 + 1 + 1 + 1 + 1 + 1 + 1 - 7 + 1 > 1024) = False := eq_false (by omega)
    have hstaticF : (¬ s.executionEnv.perm = true ∧ valueWord ≠ { val := 0 }) = False :=
      eq_false (by
        rintro ⟨hp, hv⟩
        rcases hperm with h | h
        · exact hp (by rw [hee]; exact h)
        · exact hv h)
    have hdepthLt : s.executionEnv.depth < 1024 := by rw [Fin.lt_def]; exact hdepth'
    have hσ : s.accountMap = σ := hacc
    have hbalT :
        (valueWord ≤ (s.accountMap.get? s.executionEnv.codeOwner |>.elim ⟨0⟩ (·.balance))) =
          True := by
      rw [hee, hσ]
      exact eq_true hbalance
    have hbalOpt :
        (valueWord ≤ Option.option ⟨0⟩ (fun x => x.balance)
            (Std.ExtTreeMap.get? s.accountMap s.executionEnv.codeOwner)) = True := by
      rw [show Option.option ⟨0⟩ (fun x => x.balance)
          (Std.ExtTreeMap.get? s.accountMap s.executionEnv.codeOwner) =
          (s.accountMap.get? s.executionEnv.codeOwner |>.elim ⟨0⟩ (·.balance)) by
        cases Std.ExtTreeMap.get? s.accountMap s.executionEnv.codeOwner <;> rfl]
      exact hbalT
    have hgtF :
        (valueWord > (s.accountMap.get? s.executionEnv.codeOwner |>.elim ⟨0⟩ (·.balance))) =
          False := by
      rw [hee, hσ]
      exact eq_false (by
        intro hlt
        have hLeNat :
            valueWord.val.val ≤
              ((σ.get? ee.codeOwner).elim ⟨0⟩ fun x => x.balance).val.val := hbalance
        have hGtNat :
            ((σ.get? ee.codeOwner).elim ⟨0⟩ fun x => x.balance).val.val <
              valueWord.val.val := hlt
        exact Nat.not_lt_of_ge hLeNat hGtNat)
    have hdeqF : (s.executionEnv.depth == 1024) = false := by
      rw [beq_eq_false_iff_ne]; intro hh; rw [hh] at hdepth'; exact absurd hdepth' (by decide)
    simp only [List.length_cons, hovF, hstaticF, if_false, hdepthLt, hbalOpt, hgtF, hdeqF,
      and_true, if_true, Bool.or_false] at st
    rw [collapse_two_stage, hcode] at st
    have hfuel : g.toNat + 1 - k = (g.toNat - k) + 1 := by omega
    have hXP := hX.trans (hfuel.symm ▸ X_peel (f := g.toNat - k) st)
    split at hXP
    · exact ⟨_, _, _, { (default : Substate) with logSeries := logs }, _, ⟨0⟩, k, C, ⟨_, rfl⟩, rfl,
        (by unfold RD; exact Or.inl hXP),
        (by
          exact Theta_returnData_size_lt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
            (Reasoning.Reach.readWithPadding_size_lt_uint256_of_word _ inOffset inSize))⟩
    · rename_i hP
      set mc := memoryExpansionCost s Operation.CALL with hmc
      set gc := Ccall fork (AccountAddress.ofUInt256 target) (AccountAddress.ofUInt256 target) valueWord
        gasArg s.accountMap
        { pc := s.machineState.pc, stack := s.machineState.stack, execLength := s.machineState.execLength,
          gasAvailable := s.machineState.gasAvailable.subNat mc,
          activeWords := s.machineState.activeWords, memory := s.machineState.memory,
          returnData := s.machineState.returnData, H_return := s.machineState.H_return } s.substate with hgc
      set G := Ccallgas fork (AccountAddress.ofUInt256 target) (AccountAddress.ofUInt256 target) valueWord
        gasArg s.accountMap
        { pc := s.machineState.pc, stack := s.machineState.stack, execLength := s.machineState.execLength + 1,
          gasAvailable := s.machineState.gasAvailable.subNat mc,
          activeWords := s.machineState.activeWords, memory := s.machineState.memory,
          returnData := s.machineState.returnData, H_return := s.machineState.H_return } s.substate with hG
      set cg := UInt256.ofNat G with hcg
      set θs := Θ fork s.accountMap s.σ₀ (Ethereum.EVM.callSubstate fork s.accountMap (AccountAddress.ofUInt256 target) s.substate)
        (AccountAddress.ofUInt256 (UInt256.ofNat ↑s.executionEnv.codeOwner)) s.executionEnv.sender
        (AccountAddress.ofUInt256 target) (toExecute fork s.accountMap (AccountAddress.ofUInt256 target))
        cg (UInt256.ofNat s.executionEnv.gasPrice) valueWord valueWord
        (s.machineState.memory.readWithPadding inOffset.toNat inSize.toNat) (s.executionEnv.depth + 1)
        s.executionEnv.header s.executionEnv.blobVersionedHashes s.executionEnv.blocks
        s.executionEnv.perm with hθs
      set gv := (s.machineState.gasAvailable.subNat mc).subNat (gc - θs.2.1.toNat) with hgv
      have hw1 : s.σ₀ = s0.σ₀ := hσ₀.1
      have hPle : mc + gc ≤ s.machineState.gasAvailable.toNat := Nat.le_of_not_lt hP
      have hmcle : mc ≤ s.machineState.gasAvailable.toNat := by omega
      have hretle : θs.2.1.toNat ≤ cg.toNat := by
        rw [hθs]
        exact Theta_returnedGas_le s.accountMap s.σ₀ (Ethereum.EVM.callSubstate fork s.accountMap (AccountAddress.ofUInt256 target) s.substate)
          (AccountAddress.ofUInt256 (UInt256.ofNat ↑s.executionEnv.codeOwner)) s.executionEnv.sender
          (AccountAddress.ofUInt256 target) (toExecute fork s.accountMap (AccountAddress.ofUInt256 target))
          cg (UInt256.ofNat s.executionEnv.gasPrice) valueWord valueWord
          (s.machineState.memory.readWithPadding inOffset.toNat inSize.toNat) (s.executionEnv.depth + 1)
          s.executionEnv.header s.executionEnv.blobVersionedHashes s.executionEnv.blocks s.executionEnv.perm
      have hcgle : cg.toNat ≤ G := by
        have h : cg.toNat = G % UInt256.size := by rw [hcg]; rfl
        rw [h]; exact Nat.mod_le _ _
      have hGltgc : G < gc := by
        rw [hG, hgc]
        exact Ccallgas_lt_Ccall fork (AccountAddress.ofUInt256 target)
          (AccountAddress.ofUInt256 target) valueWord gasArg s.accountMap
          { pc := s.machineState.pc, stack := s.machineState.stack,
            execLength := s.machineState.execLength + 1,
            gasAvailable := s.machineState.gasAvailable.subNat mc,
            activeWords := s.machineState.activeWords, memory := s.machineState.memory,
            returnData := s.machineState.returnData, H_return := s.machineState.H_return }
          s.substate
      have hgasN : s.machineState.gasAvailable.toNat = g.toNat - C := by
        rw [hgas, Sat256.subNat_toNat]
      set callCharge := mc + (gc - θs.2.1.toNat) with hcallCharge
      have hcallChargePos : 1 ≤ callCharge := by
        rw [hcallCharge]
        omega
      have hcallChargeLeGas : callCharge ≤ s.machineState.gasAvailable.toNat := by
        rw [hcallCharge]
        have hdeltaLe : gc - θs.2.1.toNat ≤ gc := Nat.sub_le _ _
        omega
      have hCcallCharge : C + callCharge ≤ g.toNat := by
        rw [hgasN] at hcallChargeLeGas
        omega
      have hgvGas : gv = g.subNat (C + callCharge) := by
        rw [hgv, hgas, hcallCharge]
        rw [Sat256.subNat_sub_add_of_sub_sub, Sat256.subNat_sub_add_of_sub_sub]
      rw [show g.toNat - k = g.toNat + 1 - (k + 1) from by omega] at hXP
      refine ⟨θs.1, θs.2.2.2.1, θs.2.2.2.2,
        (Ethereum.EVM.callSubstate fork s.accountMap (AccountAddress.ofUInt256 target) s.substate),
        θs.2.2.1, cg, k + 1, C + callCharge, ⟨θs.2.1, ?_⟩, ?_, ?_, ?_⟩
      · rw [← hee, ← hσ, ← hmem, ← hw1, ← hθs]
      · exact (callSubstate_logSeries _ _ _).trans hσ₀.2
      · unfold RD
        refine Or.inr ⟨_, hXP, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact hcode
        · rw [hpc]
        · cases θs.2.2.2.1 <;> rfl
        · show gv = g.subNat (C + callCharge)
          exact hgvGas
        · show k + 1 ≤ C + callCharge
          omega
        · exact hCcallCharge
        · rw [hmem]
        · rw [haw]
        · rfl
        · rfl
        · exact hee
        · exact ⟨hσ₀.1, rfl⟩
      · rw [hθs]
        exact Ethereum.EVM.theta_projection_output_size_lt_uint256
          s.accountMap s.σ₀ (Ethereum.EVM.callSubstate fork s.accountMap (AccountAddress.ofUInt256 target) s.substate)
          (AccountAddress.ofUInt256 (UInt256.ofNat ↑s.executionEnv.codeOwner))
          s.executionEnv.sender (AccountAddress.ofUInt256 target)
          (toExecute fork s.accountMap (AccountAddress.ofUInt256 target))
          (s.machineState.memory.readWithPadding inOffset.toNat inSize.toNat)
          cg (UInt256.ofNat s.executionEnv.gasPrice) valueWord valueWord
          (s.executionEnv.depth + 1) s.executionEnv.header s.executionEnv.blobVersionedHashes s.executionEnv.blocks s.executionEnv.perm
          (Reasoning.Reach.readWithPadding_size_lt_uint256_of_word _ inOffset inSize)

/-- `RD.callValueMade` specialized to Solidity's empty-call-data / no-return-copy pattern. -/

theorem RD.callValueMade {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {σ : AccountMap} {k C : ℕ}
    {gasArg target valueWord inOffset inSize outOffset outSize : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc
          (gasArg :: target :: valueWord :: inOffset :: inSize :: outOffset :: outSize :: t)
          mem aw rdata σ k C logs)
    (hdec : decode code pc = some (.CALL, .none))
    (hperm : ee.perm = true)
    (hbalance : valueWord ≤ (σ.get? ee.codeOwner |>.elim ⟨0⟩ (·.balance)))
    (hdepth : ee.depth.val < 1024)
    (hov : t.length + 1 ≤ 1024) :
    ∃ (σ' : AccountMap)
      (z : Bool) (o : ByteArray) (A_in A' : Substate) (callGas : UInt256) (k' C' : ℕ),
      (∃ g'' : UInt256,
        (σ', g'', A', z, o) = Ethereum.EVM.Θ fork σ s0.σ₀ A_in
          (AccountAddress.ofUInt256 (UInt256.ofNat ee.codeOwner)) ee.sender
          (AccountAddress.ofUInt256 target) (toExecute fork σ (AccountAddress.ofUInt256 target))
          callGas (UInt256.ofNat ee.gasPrice) valueWord valueWord
          (mem.readWithPadding inOffset.toNat inSize.toNat) (ee.depth + 1) ee.header ee.blobVersionedHashes ee.blocks ee.perm)
      ∧ A_in.logSeries = logs
      ∧ RD fork code ee g s0 (pc + ⟨1⟩) ((if z then ⟨1⟩ else ⟨0⟩) :: t)
          (o.write 0 mem outOffset.toNat (min outSize (UInt256.ofNat o.size)).toNat)
          (UInt256.ofNat (MachineState.M (MachineState.M aw.toNat inOffset.toNat inSize.toNat)
            outOffset.toNat outSize.toNat))
          o σ' k' C' A'.logSeries
      ∧ o.size < UInt256.size :=
  RD.callValueMadeOr h hdec (Or.inl hperm) hbalance hdepth hov

theorem RD.callValueMadeEmptyInOutOr {code : ByteArray} {ee : ExecutionEnv} {g : Sat256}
    {s0 : State} {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {σ : AccountMap} {k C : ℕ}
    {gasArg target valueWord inOffset outOffset : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc
          (gasArg :: target :: valueWord :: inOffset :: ⟨0⟩ :: outOffset :: ⟨0⟩ :: t)
          mem aw rdata σ k C logs)
    (hdec : decode code pc = some (.CALL, .none))
    (hperm : ee.perm = true ∨ valueWord = ⟨0⟩)
    (hbalance : valueWord ≤ (σ.get? ee.codeOwner |>.elim ⟨0⟩ (·.balance)))
    (hdepth : ee.depth.val < 1024)
    (hov : t.length + 1 ≤ 1024) :
    ∃ (σ' : AccountMap)
      (z : Bool) (o : ByteArray) (A_in A' : Substate) (callGas : UInt256) (k' C' : ℕ),
      (∃ g'' : UInt256,
        (σ', g'', A', z, o) = Ethereum.EVM.Θ fork σ s0.σ₀ A_in
          (AccountAddress.ofUInt256 (UInt256.ofNat ee.codeOwner)) ee.sender
          (AccountAddress.ofUInt256 target) (toExecute fork σ (AccountAddress.ofUInt256 target))
          callGas (UInt256.ofNat ee.gasPrice) valueWord valueWord
          ByteArray.empty (ee.depth + 1) ee.header ee.blobVersionedHashes ee.blocks ee.perm)
      ∧ A_in.logSeries = logs
      ∧ RD fork code ee g s0 (pc + ⟨1⟩) ((if z then ⟨1⟩ else ⟨0⟩) :: t)
          mem
          (UInt256.ofNat (MachineState.M (MachineState.M aw.toNat inOffset.toNat
            (⟨0⟩ : UInt256).toNat) outOffset.toNat (⟨0⟩ : UInt256).toNat))
          o σ' k' C' A'.logSeries
      ∧ o.size < UInt256.size := by
  obtain ⟨σ', z, o, A_in, A', callGas, k', C', hΘ, hin, rd, hoSize⟩ :=
    RD.callValueMadeOr h hdec hperm hbalance hdepth hov
  have hmin : (min (⟨0⟩ : UInt256) (UInt256.ofNat o.size)).toNat = 0 := by
    have hle : (⟨0⟩ : UInt256) ≤ UInt256.ofNat o.size := by
      show (0 : Nat) ≤ (UInt256.ofNat o.size).val.val
      exact Nat.zero_le _
    simp [min, hle]
  have hcd : mem.readWithPadding inOffset.toNat (⟨0⟩ : UInt256).toNat = ByteArray.empty := by
    exact byteArray_readWithPadding_zero _ _
  have hΘ' : ∃ g'' : UInt256,
      (σ', g'', A', z, o) = Ethereum.EVM.Θ fork σ s0.σ₀ A_in
        (AccountAddress.ofUInt256 (UInt256.ofNat ee.codeOwner)) ee.sender
        (AccountAddress.ofUInt256 target) (toExecute fork σ (AccountAddress.ofUInt256 target))
        callGas (UInt256.ofNat ee.gasPrice) valueWord valueWord
        ByteArray.empty (ee.depth + 1) ee.header ee.blobVersionedHashes ee.blocks ee.perm := by
    rcases hΘ with ⟨g'', hΘeq⟩
    refine ⟨g'', ?_⟩
    rw [hcd] at hΘeq
    exact hΘeq
  rw [hmin, byteArray_write_len_zero] at rd
  exact ⟨σ', z, o, A_in, A', callGas, k', C', hΘ', hin, rd, hoSize⟩

/-- Shared tail of the `CALL` *no-call-made* branches (insufficient balance / depth limit).
    Once the peeled step lands in the concrete else-state `s'` (fields given as equations),
    charge `mc + (gc - (UInt256.ofNat G).toNat)` gas and repackage the `RD` witness. -/

theorem RD.callValueMadeEmptyInOut {code : ByteArray} {ee : ExecutionEnv} {g : Sat256}
    {s0 : State} {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {σ : AccountMap} {k C : ℕ}
    {gasArg target valueWord inOffset outOffset : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc
          (gasArg :: target :: valueWord :: inOffset :: ⟨0⟩ :: outOffset :: ⟨0⟩ :: t)
          mem aw rdata σ k C logs)
    (hdec : decode code pc = some (.CALL, .none))
    (hperm : ee.perm = true)
    (hbalance : valueWord ≤ (σ.get? ee.codeOwner |>.elim ⟨0⟩ (·.balance)))
    (hdepth : ee.depth.val < 1024)
    (hov : t.length + 1 ≤ 1024) :
    ∃ (σ' : AccountMap)
      (z : Bool) (o : ByteArray) (A_in A' : Substate) (callGas : UInt256) (k' C' : ℕ),
      (∃ g'' : UInt256,
        (σ', g'', A', z, o) = Ethereum.EVM.Θ fork σ s0.σ₀ A_in
          (AccountAddress.ofUInt256 (UInt256.ofNat ee.codeOwner)) ee.sender
          (AccountAddress.ofUInt256 target) (toExecute fork σ (AccountAddress.ofUInt256 target))
          callGas (UInt256.ofNat ee.gasPrice) valueWord valueWord
          ByteArray.empty (ee.depth + 1) ee.header ee.blobVersionedHashes ee.blocks ee.perm)
      ∧ A_in.logSeries = logs
      ∧ RD fork code ee g s0 (pc + ⟨1⟩) ((if z then ⟨1⟩ else ⟨0⟩) :: t)
          mem
          (UInt256.ofNat (MachineState.M (MachineState.M aw.toNat inOffset.toNat
            (⟨0⟩ : UInt256).toNat) outOffset.toNat (⟨0⟩ : UInt256).toNat))
          o σ' k' C' A'.logSeries
      ∧ o.size < UInt256.size :=
  RD.callValueMadeEmptyInOutOr h hdec (Or.inl hperm) hbalance hdepth hov

private theorem RD.callNoCallMade {code : ByteArray} {ee : ExecutionEnv} {g : Sat256}
    {s0 : State} {pc : UInt256} {mem : ByteArray} {aw : UInt256}
    {σ : AccountMap} {k C : ℕ}
    {inOffset inSize outOffset outSize : UInt256} {t : List UInt256}
    {s s' : State} {mc gc G : ℕ}
    (hXP : X fork (g.toNat + 1) (D_J code 0) s0 = X fork (g.toNat - k) (D_J code 0) s')
    (hgas : s.machineState.gasAvailable = g.subNat C)
    (hk : k ≤ C) (hC : C ≤ g.toNat)
    (hPle : mc + gc ≤ s.machineState.gasAvailable.toNat)
    (hGltgc : G < gc)
    (hcode' : s'.executionEnv.code = code)
    (hpc' : s'.machineState.pc = pc + ⟨1⟩)
    (hstk' : s'.machineState.stack = ⟨0⟩ :: t)
    (hgv' : s'.machineState.gasAvailable
        = (s.machineState.gasAvailable.subNat mc).subNat (gc - (UInt256.ofNat G).toNat))
    (hmem' : s'.machineState.memory = ByteArray.empty.write 0 mem outOffset.toNat
        (min outSize (UInt256.ofNat ByteArray.empty.size)).toNat)
    (haw' : s'.machineState.activeWords
        = UInt256.ofNat (MachineState.M (MachineState.M aw.toNat inOffset.toNat inSize.toNat)
            outOffset.toNat outSize.toNat))
    (hrdata' : s'.machineState.returnData = ByteArray.empty)
    (hacc' : s'.accountMap = σ)
    (hee' : s'.executionEnv = ee)
    (hσ₀' : s'.σ₀ = s0.σ₀) (hlogs' : s'.substate.logSeries = logs) :
    ∃ k' C', RD fork code ee g s0 (pc + ⟨1⟩) (⟨0⟩ :: t)
        (ByteArray.empty.write 0 mem outOffset.toNat
          (min outSize (UInt256.ofNat ByteArray.empty.size)).toNat)
        (UInt256.ofNat (MachineState.M (MachineState.M aw.toNat inOffset.toNat inSize.toNat)
          outOffset.toNat outSize.toNat))
        ByteArray.empty σ k' C' logs := by
  have hcgle : (UInt256.ofNat G).toNat ≤ G := by
    show G % UInt256.size ≤ G
    exact Nat.mod_le _ _
  have hgasN : s.machineState.gasAvailable.toNat = g.toNat - C := by
    rw [hgas, Sat256.subNat_toNat]
  set callCharge := mc + (gc - (UInt256.ofNat G).toNat) with hcallCharge
  have hcallChargeLeGas : callCharge ≤ s.machineState.gasAvailable.toNat := by
    rw [hcallCharge]
    have hdeltaLe : gc - (UInt256.ofNat G).toNat ≤ gc := Nat.sub_le _ _
    omega
  have hCcallCharge : C + callCharge ≤ g.toNat := by
    rw [hgasN] at hcallChargeLeGas
    omega
  have hgvGas : s'.machineState.gasAvailable = g.subNat (C + callCharge) := by
    rw [hgv', hgas, hcallCharge]
    rw [Sat256.subNat_sub_add_of_sub_sub, Sat256.subNat_sub_add_of_sub_sub]
  rw [show g.toNat - k = g.toNat + 1 - (k + 1) from by omega] at hXP
  refine ⟨k + 1, C + callCharge, ?_⟩
  unfold RD
  refine Or.inr ⟨s', hXP, hcode', hpc', hstk', hgvGas, ?_, hCcallCharge, hmem', haw',
    hrdata', hacc', hee', hσ₀', hlogs'⟩
  show k + 1 ≤ C + callCharge
  rw [hcallCharge]
  omega

set_option maxHeartbeats 1000000 in
/-- **`CALL` insufficient-balance branch**, with an arbitrary transferred `value`.
    The EVM does not invoke `Θ`: it returns status `0`, leaves the account map carried by `RD`
    unchanged, and only updates memory/return-data as the concrete no-call-made branch dictates.
    `hperm` rules out the earlier static-mode violation when `value ≠ 0`. -/
theorem RD.callValueInsufficientBalanceOr {code : ByteArray} {ee : ExecutionEnv} {g : Sat256}
    {s0 : State} {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {σ : AccountMap} {k C : ℕ}
    {gasArg target value inOffset inSize outOffset outSize : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc
          (gasArg :: target :: value :: inOffset :: inSize :: outOffset :: outSize :: t)
          mem aw rdata σ k C logs)
    (hperm : ee.perm = true ∨ value = ⟨0⟩)
    (hdec : decode code pc = some (.CALL, .none))
    (hbalance : ¬ value ≤ (σ.get? ee.codeOwner |>.elim ⟨0⟩ (·.balance)))
    (hdepth : ee.depth.val < 1024)
    (hov : t.length + 1 ≤ 1024) :
    ∃ k' C', RD fork code ee g s0 (pc + ⟨1⟩) (⟨0⟩ :: t)
        (ByteArray.empty.write 0 mem outOffset.toNat
          (min outSize (UInt256.ofNat ByteArray.empty.size)).toNat)
        (UInt256.ofNat (MachineState.M (MachineState.M aw.toNat inOffset.toNat inSize.toNat)
          outOffset.toNat outSize.toNat))
        ByteArray.empty σ k' C' logs := by
  unfold RD at h
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee,
    hσ₀⟩
  · exact ⟨k, C, by unfold RD; exact Or.inl hoog⟩
  · have hd : decode s.executionEnv.code s.machineState.pc = some (.CALL, .none) := by
      rw [hcode, hpc]; exact hdec
    have hdepth' : s.executionEnv.depth.val < 1024 := by rw [hee]; exact hdepth
    have st := step_call (fork := fork) s hd
    rw [hstk] at st
    have hovF : (t.length + 1 + 1 + 1 + 1 + 1 + 1 + 1 - 7 + 1 > 1024) = False :=
      eq_false (by omega)
    have hstaticF : (¬ s.executionEnv.perm = true ∧ value ≠ ({ val := 0 } : UInt256)) = False :=
      eq_false (by
        rintro ⟨hp, hv⟩
        rcases hperm with h | h
        · exact hp (by rw [hee]; exact h)
        · exact hv h)
    have hdepthLt : s.executionEnv.depth < 1024 := by
      rw [Fin.lt_def]; exact hdepth'
    have hσ : s.accountMap = σ := hacc
    have hbalOpt :
        (value ≤ Option.option ⟨0⟩ (fun x => x.balance)
            (Std.ExtTreeMap.get? s.accountMap s.executionEnv.codeOwner)) = False := by
      rw [hee, hσ]
      rw [show Option.option ⟨0⟩ (fun x => x.balance)
          (Std.ExtTreeMap.get? σ ee.codeOwner) =
          (σ.get? ee.codeOwner |>.elim ⟨0⟩ (·.balance)) by
        cases σ.get? ee.codeOwner <;> rfl]
      exact eq_false hbalance
    have hgtT :
        (value > (s.accountMap.get? s.executionEnv.codeOwner |>.elim ⟨0⟩ (·.balance))) =
          True := by
      rw [hee, hσ]
      exact eq_true (by
        show ((σ.get? ee.codeOwner).elim ⟨0⟩ fun x => x.balance).val.val < value.val.val
        exact Nat.lt_of_not_ge hbalance)
    have hdeqF : (s.executionEnv.depth == 1024) = false := by
      rw [beq_eq_false_iff_ne]
      intro hh
      rw [hh] at hdepth'
      exact absurd hdepth' (by decide)
    simp only [List.length_cons, hovF, hstaticF, if_false, hdepthLt, hbalOpt, hgtT,
      hdeqF] at st
    rw [collapse_two_stage, hcode] at st
    have hfuel : g.toNat + 1 - k = (g.toNat - k) + 1 := by omega
    have hXP := hX.trans (hfuel.symm ▸ X_peel (f := g.toNat - k) st)
    set mc := memoryExpansionCost s Operation.CALL with hmc
    set gc := Ccall fork (AccountAddress.ofUInt256 target) (AccountAddress.ofUInt256 target) value
      gasArg s.accountMap
      { pc := s.machineState.pc, stack := s.machineState.stack,
        execLength := s.machineState.execLength,
        gasAvailable := s.machineState.gasAvailable.subNat mc,
        activeWords := s.machineState.activeWords, memory := s.machineState.memory,
        returnData := s.machineState.returnData, H_return := s.machineState.H_return } s.substate
      with hgc
    set G := Ccallgas fork (AccountAddress.ofUInt256 target) (AccountAddress.ofUInt256 target) value
      gasArg s.accountMap
      { pc := s.machineState.pc, stack := s.machineState.stack,
        execLength := s.machineState.execLength + 1,
        gasAvailable := s.machineState.gasAvailable.subNat mc,
        activeWords := s.machineState.activeWords, memory := s.machineState.memory,
        returnData := s.machineState.returnData, H_return := s.machineState.H_return } s.substate
      with hG
    set gv := (s.machineState.gasAvailable.subNat mc).subNat (gc - (UInt256.ofNat G).toNat)
      with hgv
    split at hXP
    · exact ⟨k, C, by unfold RD; exact Or.inl hXP⟩
    · rename_i hP
      have hGltgc : G < gc := by
        rw [hG, hgc]
        exact Ccallgas_lt_Ccall fork (AccountAddress.ofUInt256 target)
          (AccountAddress.ofUInt256 target) value gasArg s.accountMap
          { pc := s.machineState.pc, stack := s.machineState.stack,
            execLength := s.machineState.execLength + 1,
            gasAvailable := s.machineState.gasAvailable.subNat mc,
            activeWords := s.machineState.activeWords, memory := s.machineState.memory,
            returnData := s.machineState.returnData, H_return := s.machineState.H_return }
          s.substate
      exact RD.callNoCallMade hXP hgas hk hC (Nat.le_of_not_lt hP) hGltgc hcode
        (by rw [hpc]) rfl hgv (by simp [hmem]) (by rw [haw]) rfl (by simp [hσ]) hee hσ₀.1
        ((callSubstate_logSeries _ _ _).trans hσ₀.2)

theorem RD.callValueInsufficientBalance {code : ByteArray} {ee : ExecutionEnv} {g : Sat256}
    {s0 : State} {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {σ : AccountMap} {k C : ℕ}
    {gasArg target value inOffset inSize outOffset outSize : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc
          (gasArg :: target :: value :: inOffset :: inSize :: outOffset :: outSize :: t)
          mem aw rdata σ k C logs)
    (hperm : ee.perm = true)
    (hdec : decode code pc = some (.CALL, .none))
    (hbalance : ¬ value ≤ (σ.get? ee.codeOwner |>.elim ⟨0⟩ (·.balance)))
    (hdepth : ee.depth.val < 1024)
    (hov : t.length + 1 ≤ 1024) :
    ∃ k' C', RD fork code ee g s0 (pc + ⟨1⟩) (⟨0⟩ :: t)
        (ByteArray.empty.write 0 mem outOffset.toNat
          (min outSize (UInt256.ofNat ByteArray.empty.size)).toNat)
        (UInt256.ofNat (MachineState.M (MachineState.M aw.toNat inOffset.toNat inSize.toNat)
          outOffset.toNat outSize.toNat))
        ByteArray.empty σ k' C' logs :=
  RD.callValueInsufficientBalanceOr h (Or.inl hperm) hdec hbalance hdepth hov

set_option maxHeartbeats 1000000 in
/-- **`CALL` at the call-depth limit**, with an arbitrary transferred `value`.
    The EVM does not invoke `Θ`: it returns status `0`, leaves the account map carried by `RD`
    unchanged, and only updates memory/return-data as the concrete no-call-made branch dictates.
    `hperm` rules out the earlier static-mode violation when `value ≠ 0`. -/
theorem RD.callValueDepthLimitOr {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {σ : AccountMap} {k C : ℕ}
    {gasArg target value inOffset inSize outOffset outSize : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc
          (gasArg :: target :: value :: inOffset :: inSize :: outOffset :: outSize :: t)
          mem aw rdata σ k C logs)
    (hperm : ee.perm = true ∨ value = ⟨0⟩)
    (hdec : decode code pc = some (.CALL, .none))
    (hdepth : ee.depth = 1024)
    (hov : t.length + 1 ≤ 1024) :
    ∃ k' C', RD fork code ee g s0 (pc + ⟨1⟩) (⟨0⟩ :: t)
        (ByteArray.empty.write 0 mem outOffset.toNat
          (min outSize (UInt256.ofNat ByteArray.empty.size)).toNat)
        (UInt256.ofNat (MachineState.M (MachineState.M aw.toNat inOffset.toNat inSize.toNat)
          outOffset.toNat outSize.toNat))
        ByteArray.empty σ k' C' logs := by
  unfold RD at h
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact ⟨k, C, by unfold RD; exact Or.inl hoog⟩
  · have hd : decode s.executionEnv.code s.machineState.pc = some (.CALL, .none) := by
      rw [hcode, hpc]; exact hdec
    have hdepth1024 : s.executionEnv.depth = 1024 := by rw [hee]; exact hdepth
    have st := step_call (fork := fork) s hd
    rw [hstk] at st
    have hovF : (t.length + 1 + 1 + 1 + 1 + 1 + 1 + 1 - 7 + 1 > 1024) = False := eq_false (by omega)
    have hstaticF : (¬ s.executionEnv.perm = true ∧ value ≠ ({ val := 0 } : UInt256)) = False :=
      eq_false (by
        rintro ⟨hp, hv⟩
        rcases hperm with h | h
        · exact hp (by rw [hee]; exact h)
        · exact hv h)
    have hdepthF : (s.executionEnv.depth < 1024) = False :=
      eq_false (by rw [hdepth1024]; exact lt_irrefl _)
    have hdeqT : (s.executionEnv.depth == 1024) = true := by
      rw [beq_iff_eq]; exact hdepth1024
    simp only [List.length_cons, hovF, hstaticF, if_false, hdepthF, hdeqT, and_false,
      Bool.or_true, if_true] at st
    rw [collapse_two_stage, hcode] at st
    have hfuel : g.toNat + 1 - k = (g.toNat - k) + 1 := by omega
    have hXP := hX.trans (hfuel.symm ▸ X_peel (f := g.toNat - k) st)
    set mc := memoryExpansionCost s Operation.CALL with hmc
    set gc := Ccall fork (AccountAddress.ofUInt256 target) (AccountAddress.ofUInt256 target) value gasArg
      s.accountMap
      { pc := s.machineState.pc, stack := s.machineState.stack, execLength := s.machineState.execLength,
        gasAvailable := s.machineState.gasAvailable.subNat mc,
        activeWords := s.machineState.activeWords, memory := s.machineState.memory,
        returnData := s.machineState.returnData, H_return := s.machineState.H_return } s.substate with hgc
    set G := Ccallgas fork (AccountAddress.ofUInt256 target) (AccountAddress.ofUInt256 target) value gasArg
      s.accountMap
      { pc := s.machineState.pc, stack := s.machineState.stack, execLength := s.machineState.execLength + 1,
        gasAvailable := s.machineState.gasAvailable.subNat mc,
        activeWords := s.machineState.activeWords, memory := s.machineState.memory,
        returnData := s.machineState.returnData, H_return := s.machineState.H_return } s.substate with hG
    set gv := (s.machineState.gasAvailable.subNat mc).subNat (gc - (UInt256.ofNat G).toNat) with hgv
    have hσ : s.accountMap = σ := hacc
    split at hXP
    · exact ⟨k, C, by unfold RD; exact Or.inl hXP⟩
    · rename_i hP
      have hGltgc : G < gc := by
        rw [hG, hgc]
        exact Ccallgas_lt_Ccall fork (AccountAddress.ofUInt256 target)
          (AccountAddress.ofUInt256 target) value gasArg s.accountMap
          { pc := s.machineState.pc, stack := s.machineState.stack,
            execLength := s.machineState.execLength + 1,
            gasAvailable := s.machineState.gasAvailable.subNat mc,
            activeWords := s.machineState.activeWords, memory := s.machineState.memory,
            returnData := s.machineState.returnData, H_return := s.machineState.H_return }
          s.substate
      exact RD.callNoCallMade hXP hgas hk hC (Nat.le_of_not_lt hP) hGltgc hcode
        (by rw [hpc]) rfl hgv (by rw [hmem]) (by rw [haw]) rfl (by rw [hσ]) hee hσ₀.1
        ((callSubstate_logSeries _ _ _).trans hσ₀.2)

/-- **`CALL` at the call-depth limit** (`ee.depth = 1024`, value `0`).  The EVM never invokes `Θ`:
    it takes the *no-call-made* branch, returning `0` (`z = false`) with the account map, memory and
    return data untouched — the cursor advances with `⟨0⟩` pushed.  Mirrors `RD.call`'s gas
    arithmetic but with the concrete else-tuple in place of `Θ`. -/

theorem RD.callValueDepthLimit {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {σ : AccountMap} {k C : ℕ}
    {gasArg target value inOffset inSize outOffset outSize : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc
          (gasArg :: target :: value :: inOffset :: inSize :: outOffset :: outSize :: t)
          mem aw rdata σ k C logs)
    (hperm : ee.perm = true)
    (hdec : decode code pc = some (.CALL, .none))
    (hdepth : ee.depth = 1024)
    (hov : t.length + 1 ≤ 1024) :
    ∃ k' C', RD fork code ee g s0 (pc + ⟨1⟩) (⟨0⟩ :: t)
        (ByteArray.empty.write 0 mem outOffset.toNat
          (min outSize (UInt256.ofNat ByteArray.empty.size)).toNat)
        (UInt256.ofNat (MachineState.M (MachineState.M aw.toNat inOffset.toNat inSize.toNat)
          outOffset.toNat outSize.toNat))
        ByteArray.empty σ k' C' logs :=
  RD.callValueDepthLimitOr h (Or.inl hperm) hdec hdepth hov

theorem RD.callDepthLimit {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {σ : AccountMap} {k C : ℕ}
    {gasArg target inOffset inSize outOffset outSize : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc
          (gasArg :: target :: ⟨0⟩ :: inOffset :: inSize :: outOffset :: outSize :: t)
          mem aw rdata σ k C logs)
    (hdec : decode code pc = some (.CALL, .none))
    (hdepth : ee.depth = 1024)
    (hov : t.length + 1 ≤ 1024) :
    ∃ k' C', RD fork code ee g s0 (pc + ⟨1⟩) (⟨0⟩ :: t)
        (ByteArray.empty.write 0 mem outOffset.toNat
          (min outSize (UInt256.ofNat ByteArray.empty.size)).toNat)
        (UInt256.ofNat (MachineState.M (MachineState.M aw.toNat inOffset.toNat inSize.toNat)
          outOffset.toNat outSize.toNat))
        ByteArray.empty σ k' C' logs := by
  unfold RD at h
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hσ₀⟩
  · exact ⟨k, C, by unfold RD; exact Or.inl hoog⟩
  · have hd : decode s.executionEnv.code s.machineState.pc = some (.CALL, .none) := by
      rw [hcode, hpc]; exact hdec
    have hdepth1024 : s.executionEnv.depth = 1024 := by rw [hee]; exact hdepth
    have st := step_call (fork := fork) s hd
    rw [hstk] at st
    have hovF : (t.length + 1 + 1 + 1 + 1 + 1 + 1 + 1 - 7 + 1 > 1024) = False := eq_false (by omega)
    have hstaticF : (¬ s.executionEnv.perm = true ∧ ({val := 0} : UInt256) ≠ {val := 0}) = False :=
      eq_false (by rintro ⟨_, h2⟩; exact h2 rfl)
    have hdepthF : (s.executionEnv.depth < 1024) = False :=
      eq_false (by rw [hdepth1024]; exact lt_irrefl _)
    have hbal : ∀ y : UInt256, (({val := 0} : UInt256) ≤ y) = True := fun y => eq_true (Fin.zero_le _)
    have hgtF : ∀ y : UInt256, (({val := 0} : UInt256) > y) = False := fun y => eq_false (Fin.not_lt_zero _)
    have hdeqT : (s.executionEnv.depth == 1024) = true := by rw [beq_iff_eq]; exact hdepth1024
    simp only [List.length_cons, hovF, hstaticF, if_false, hdepthF, hbal, hgtF, hdeqT,
      and_false, Bool.or_true, if_true] at st
    rw [collapse_two_stage, hcode] at st
    have hfuel : g.toNat + 1 - k = (g.toNat - k) + 1 := by omega
    have hXP := hX.trans (hfuel.symm ▸ X_peel (f := g.toNat - k) st)
    set mc := memoryExpansionCost s Operation.CALL with hmc
    set gc := Ccall fork (AccountAddress.ofUInt256 target) (AccountAddress.ofUInt256 target) { val := 0 } gasArg
      s.accountMap
      { pc := s.machineState.pc, stack := s.machineState.stack, execLength := s.machineState.execLength,
        gasAvailable := s.machineState.gasAvailable.subNat mc,
        activeWords := s.machineState.activeWords, memory := s.machineState.memory,
        returnData := s.machineState.returnData, H_return := s.machineState.H_return } s.substate with hgc
    set G := Ccallgas fork (AccountAddress.ofUInt256 target) (AccountAddress.ofUInt256 target) { val := 0 } gasArg
      s.accountMap
      { pc := s.machineState.pc, stack := s.machineState.stack, execLength := s.machineState.execLength + 1,
        gasAvailable := s.machineState.gasAvailable.subNat mc,
        activeWords := s.machineState.activeWords, memory := s.machineState.memory,
        returnData := s.machineState.returnData, H_return := s.machineState.H_return } s.substate with hG
    set gv := (s.machineState.gasAvailable.subNat mc).subNat (gc - (UInt256.ofNat G).toNat) with hgv
    have hσ : s.accountMap = σ := hacc
    split at hXP
    · exact ⟨k, C, by unfold RD; exact Or.inl hXP⟩
    · rename_i hP
      have hGltgc : G < gc := by
        rw [hG, hgc]
        exact Ccallgas_lt_Ccall fork (AccountAddress.ofUInt256 target)
          (AccountAddress.ofUInt256 target) { val := 0 } gasArg s.accountMap
          { pc := s.machineState.pc, stack := s.machineState.stack,
            execLength := s.machineState.execLength + 1,
            gasAvailable := s.machineState.gasAvailable.subNat mc,
            activeWords := s.machineState.activeWords, memory := s.machineState.memory,
            returnData := s.machineState.returnData, H_return := s.machineState.H_return }
          s.substate
      exact RD.callNoCallMade hXP hgas hk hC (Nat.le_of_not_lt hP) hGltgc hcode
        (by rw [hpc]) rfl hgv (by rw [hmem]) (by rw [haw]) rfl (by rw [hσ]) hee hσ₀.1
        ((callSubstate_logSeries _ _ _).trans hσ₀.2)

/-- `RD.callValueInsufficientBalance` specialized to empty input and no return-data copy. -/
theorem RD.callValueInsufficientBalanceEmptyInOutOr {code : ByteArray} {ee : ExecutionEnv}
    {g : Sat256} {s0 : State} {pc : UInt256} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {σ : AccountMap}
    {k C : ℕ} {gasArg target value inOffset outOffset : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc
          (gasArg :: target :: value :: inOffset :: ⟨0⟩ :: outOffset :: ⟨0⟩ :: t)
          mem aw rdata σ k C logs)
    (hperm : ee.perm = true ∨ value = ⟨0⟩)
    (hdec : decode code pc = some (.CALL, .none))
    (hbalance : ¬ value ≤ (σ.get? ee.codeOwner |>.elim ⟨0⟩ (·.balance)))
    (hdepth : ee.depth.val < 1024)
    (hov : t.length + 1 ≤ 1024) :
    ∃ k' C', RD fork code ee g s0 (pc + ⟨1⟩) (⟨0⟩ :: t)
      mem
      (UInt256.ofNat (MachineState.M (MachineState.M aw.toNat inOffset.toNat
        (⟨0⟩ : UInt256).toNat) outOffset.toNat (⟨0⟩ : UInt256).toNat))
      ByteArray.empty σ k' C' logs := by
  obtain ⟨k', C', rd⟩ :=
    RD.callValueInsufficientBalanceOr h hperm hdec hbalance hdepth hov
  have hmin :
      (min (⟨0⟩ : UInt256) (UInt256.ofNat ByteArray.empty.size)).toNat = 0 := by
    decide
  rw [hmin, byteArray_write_len_zero] at rd
  exact ⟨k', C', rd⟩

/-- `RD.callValueDepthLimit` specialized to empty input and no return-data copy. -/

theorem RD.callValueInsufficientBalanceEmptyInOut {code : ByteArray} {ee : ExecutionEnv}
    {g : Sat256} {s0 : State} {pc : UInt256} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {σ : AccountMap}
    {k C : ℕ} {gasArg target value inOffset outOffset : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc
          (gasArg :: target :: value :: inOffset :: ⟨0⟩ :: outOffset :: ⟨0⟩ :: t)
          mem aw rdata σ k C logs)
    (hperm : ee.perm = true)
    (hdec : decode code pc = some (.CALL, .none))
    (hbalance : ¬ value ≤ (σ.get? ee.codeOwner |>.elim ⟨0⟩ (·.balance)))
    (hdepth : ee.depth.val < 1024)
    (hov : t.length + 1 ≤ 1024) :
    ∃ k' C', RD fork code ee g s0 (pc + ⟨1⟩) (⟨0⟩ :: t)
      mem
      (UInt256.ofNat (MachineState.M (MachineState.M aw.toNat inOffset.toNat
        (⟨0⟩ : UInt256).toNat) outOffset.toNat (⟨0⟩ : UInt256).toNat))
      ByteArray.empty σ k' C' logs :=
  RD.callValueInsufficientBalanceEmptyInOutOr h (Or.inl hperm) hdec hbalance hdepth hov

theorem RD.callValueDepthLimitEmptyInOutOr {code : ByteArray} {ee : ExecutionEnv}
    {g : Sat256} {s0 : State} {pc : UInt256} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {σ : AccountMap}
    {k C : ℕ} {gasArg target value inOffset outOffset : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc
          (gasArg :: target :: value :: inOffset :: ⟨0⟩ :: outOffset :: ⟨0⟩ :: t)
          mem aw rdata σ k C logs)
    (hperm : ee.perm = true ∨ value = ⟨0⟩)
    (hdec : decode code pc = some (.CALL, .none))
    (hdepth : ee.depth = 1024)
    (hov : t.length + 1 ≤ 1024) :
    ∃ k' C', RD fork code ee g s0 (pc + ⟨1⟩) (⟨0⟩ :: t)
      mem
      (UInt256.ofNat (MachineState.M (MachineState.M aw.toNat inOffset.toNat
        (⟨0⟩ : UInt256).toNat) outOffset.toNat (⟨0⟩ : UInt256).toNat))
      ByteArray.empty σ k' C' logs := by
  obtain ⟨k', C', rd⟩ := RD.callValueDepthLimitOr h hperm hdec hdepth hov
  have hmin :
      (min (⟨0⟩ : UInt256) (UInt256.ofNat ByteArray.empty.size)).toNat = 0 := by
    decide
  rw [hmin, byteArray_write_len_zero] at rd
  exact ⟨k', C', rd⟩

/-- `RD.callDepthLimit` specialized to empty input and no return-data copy. -/

theorem RD.callValueDepthLimitEmptyInOut {code : ByteArray} {ee : ExecutionEnv}
    {g : Sat256} {s0 : State} {pc : UInt256} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {σ : AccountMap}
    {k C : ℕ} {gasArg target value inOffset outOffset : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc
          (gasArg :: target :: value :: inOffset :: ⟨0⟩ :: outOffset :: ⟨0⟩ :: t)
          mem aw rdata σ k C logs)
    (hperm : ee.perm = true)
    (hdec : decode code pc = some (.CALL, .none))
    (hdepth : ee.depth = 1024)
    (hov : t.length + 1 ≤ 1024) :
    ∃ k' C', RD fork code ee g s0 (pc + ⟨1⟩) (⟨0⟩ :: t)
      mem
      (UInt256.ofNat (MachineState.M (MachineState.M aw.toNat inOffset.toNat
        (⟨0⟩ : UInt256).toNat) outOffset.toNat (⟨0⟩ : UInt256).toNat))
      ByteArray.empty σ k' C' logs :=
  RD.callValueDepthLimitEmptyInOutOr h (Or.inl hperm) hdec hdepth hov

theorem RD.callDepthLimitEmptyInOut {code : ByteArray} {ee : ExecutionEnv} {g : Sat256}
    {s0 : State} {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {σ : AccountMap} {k C : ℕ}
    {gasArg target inOffset outOffset : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc
          (gasArg :: target :: ⟨0⟩ :: inOffset :: ⟨0⟩ :: outOffset :: ⟨0⟩ :: t)
          mem aw rdata σ k C logs)
    (hdec : decode code pc = some (.CALL, .none))
    (hdepth : ee.depth = 1024)
    (hov : t.length + 1 ≤ 1024) :
    ∃ k' C', RD fork code ee g s0 (pc + ⟨1⟩) (⟨0⟩ :: t)
      mem
      (UInt256.ofNat (MachineState.M (MachineState.M aw.toNat inOffset.toNat
        (⟨0⟩ : UInt256).toNat) outOffset.toNat (⟨0⟩ : UInt256).toNat))
      ByteArray.empty σ k' C' logs := by
  obtain ⟨k', C', rd⟩ := RD.callDepthLimit h hdec hdepth hov
  have hmin :
      (min (⟨0⟩ : UInt256) (UInt256.ofNat ByteArray.empty.size)).toNat = 0 := by
    decide
  rw [hmin, byteArray_write_len_zero] at rd
  exact ⟨k', C', rd⟩

/-- **Hoare while-rule for an `RD` loop** — the EVM analogue of `execWhile_var` (the Stele-side
    while-rule).  A variant-indexed invariant `Inv : ℕ → α → Prop` over the loop-carried state `α`
    (whose stack image is `stk a`), together with:
    * **`hexit`** — at variant `0` the guard's `JUMPI` falls through to `exit` with `exitStk`;
    * **`hbody`** — at variant `v+1` the guard (not taken) + body + back-jump returns to `header`
      with the state at variant `v`;

    drives the loop from any starting variant to the exit.  Memory / active-words / return-data /
    account map / env are loop-invariant (carried as fixed parameters); only the stack changes.  The
    step/gas counters are existential (they grow per iteration), exactly as in the per-contract
    hand-written version.  Proof: induction on the variant. -/
theorem RD.whileLoop {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {α : Type}
    (header exit : UInt256) (Inv : ℕ → α → Prop) (stk : α → List UInt256) (exitStk : List UInt256)
    (hexit : ∀ a, Inv 0 a → ∀ k C,
        RD fork code ee g s0 header (stk a) mem aw rdata acc k C logs →
        ∃ k' C', RD fork code ee g s0 exit exitStk mem aw rdata acc k' C' logs)
    (hbody : ∀ v a, Inv (v + 1) a → ∀ k C,
        RD fork code ee g s0 header (stk a) mem aw rdata acc k C logs →
        ∃ a' k' C', Inv v a' ∧ RD fork code ee g s0 header (stk a') mem aw rdata acc k' C' logs) :
    ∀ v a, Inv v a → ∀ k C,
      RD fork code ee g s0 header (stk a) mem aw rdata acc k C logs →
      ∃ k' C', RD fork code ee g s0 exit exitStk mem aw rdata acc k' C' logs := by
  intro v
  induction v with
  | zero => intro a hInv k C h; exact hexit a hInv k C h
  | succ v ih =>
    intro a hInv k C h
    obtain ⟨a', k', C', hInv', h'⟩ := hbody v a hInv k C h
    exact ih a' hInv' k' C' h'

/-- Variant-indexed `RD` while-rule for loops whose carried state changes the stack and scratch
    memory.  This is the same induction principle as `RD.whileLoop`, but `mem` and `aw` are read
    from the loop-carried state `α`; the exit cursor is returned with the final state. -/
theorem RD.whileLoopCarry {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {rdata : ByteArray} {acc : AccountMap} {α : Type}
    (header exit : UInt256) (Inv : ℕ → α → Prop) (stk : α → List UInt256)
    (mem : α → ByteArray) (aw : α → UInt256) (exitStk : α → List UInt256)
    (hexit : ∀ a, Inv 0 a → ∀ k C,
        RD fork code ee g s0 header (stk a) (mem a) (aw a) rdata acc k C logs →
        ∃ k' C', RD fork code ee g s0 exit (exitStk a) (mem a) (aw a) rdata acc k' C' logs)
    (hbody : ∀ v a, Inv (v + 1) a → ∀ k C,
        RD fork code ee g s0 header (stk a) (mem a) (aw a) rdata acc k C logs →
        ∃ a' k' C',
          Inv v a' ∧ RD fork code ee g s0 header (stk a') (mem a') (aw a') rdata acc k' C' logs) :
    ∀ v a, Inv v a → ∀ k C,
      RD fork code ee g s0 header (stk a) (mem a) (aw a) rdata acc k C logs →
      ∃ a' k' C',
        Inv 0 a' ∧ RD fork code ee g s0 exit (exitStk a') (mem a') (aw a') rdata acc k' C' logs := by
  intro v
  induction v with
  | zero =>
    intro a hInv k C h
    obtain ⟨k', C', h'⟩ := hexit a hInv k C h
    exact ⟨a, k', C', hInv, h'⟩
  | succ v ih =>
    intro a hInv k C h
    obtain ⟨a', k', C', hInv', h'⟩ := hbody v a hInv k C h
    exact ih a' hInv' k' C' h'

/-- Variant-indexed `RD` while-rule for loops whose carried state changes the header cursor and
    whose guard exit computes a separate exit memory/active-word cursor. -/
theorem RD.whileLoopCarryExit {code : ByteArray} {ee : ExecutionEnv} {g : Sat256}
    {s0 : State} {rdata : ByteArray}
    {acc : AccountMap} {α : Type}
    (header exit : UInt256) (Inv : ℕ → α → Prop) (stk : α → List UInt256)
    (mem : α → ByteArray) (aw : α → UInt256) (exitStk : α → List UInt256)
    (exitMem : α → ByteArray) (exitAw : α → UInt256)
    (hexit : ∀ a, Inv 0 a → ∀ k C,
        RD fork code ee g s0 header (stk a) (mem a) (aw a) rdata acc k C logs →
        ∃ k' C', RD fork code ee g s0 exit (exitStk a) (exitMem a) (exitAw a) rdata acc k' C' logs)
    (hbody : ∀ v a, Inv (v + 1) a → ∀ k C,
        RD fork code ee g s0 header (stk a) (mem a) (aw a) rdata acc k C logs →
        ∃ a' k' C',
          Inv v a' ∧ RD fork code ee g s0 header (stk a') (mem a') (aw a') rdata acc k' C' logs) :
    ∀ v a, Inv v a → ∀ k C,
      RD fork code ee g s0 header (stk a) (mem a) (aw a) rdata acc k C logs →
      ∃ a' k' C',
        Inv 0 a' ∧ RD fork code ee g s0 exit (exitStk a') (exitMem a') (exitAw a') rdata acc k' C' logs := by
  intro v
  induction v with
  | zero =>
    intro a hInv k C h
    obtain ⟨k', C', h'⟩ := hexit a hInv k C h
    exact ⟨a, k', C', hInv, h'⟩
  | succ v ih =>
    intro a hInv k C h
    obtain ⟨a', k', C', hInv', h'⟩ := hbody v a hInv k C h
    exact ih a' hInv' k' C' h'

/-- Variant-indexed `RD` while-rule for loops whose carried state changes the stack, scratch memory,
    **and persistent storage** (`acc`).  Same induction principle as `RD.whileLoopCarry`, but the
    account map is read from the loop-carried state `α` rather than being fixed. Drives a
    storage-mutating loop (e.g. a dynamic-array `push`) from any variant to the exit cursor. -/
theorem RD.whileLoopCarryFull {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {rdata : ByteArray} {α : Type}
    (header exit : UInt256) (Inv : ℕ → α → Prop) (stk : α → List UInt256)
    (mem : α → ByteArray) (aw : α → UInt256)
    (acc : α → AccountMap)
    (exitStk : α → List UInt256)
    (hexit : ∀ a, Inv 0 a → ∀ k C,
        RD fork code ee g s0 header (stk a) (mem a) (aw a) rdata (acc a) k C logs →
        ∃ k' C', RD fork code ee g s0 exit (exitStk a) (mem a) (aw a) rdata (acc a) k' C' logs)
    (hbody : ∀ v a, Inv (v + 1) a → ∀ k C,
        RD fork code ee g s0 header (stk a) (mem a) (aw a) rdata (acc a) k C logs →
        ∃ a' k' C',
          Inv v a' ∧ RD fork code ee g s0 header (stk a') (mem a') (aw a') rdata (acc a') k' C' logs) :
    ∀ v a, Inv v a → ∀ k C,
      RD fork code ee g s0 header (stk a) (mem a) (aw a) rdata (acc a) k C logs →
      ∃ a' k' C',
        Inv 0 a' ∧ RD fork code ee g s0 exit (exitStk a') (mem a') (aw a') rdata (acc a') k' C' logs := by
  intro v
  induction v with
  | zero =>
    intro a hInv k C h
    obtain ⟨k', C', h'⟩ := hexit a hInv k C h
    exact ⟨a, k', C', hInv, h'⟩
  | succ v ih =>
    intro a hInv k C h
    obtain ⟨a', k', C', hInv', h'⟩ := hbody v a hInv k C h
    exact ih a' hInv' k' C' h'

/-- If an `RD` cursor is claimed with consumed gas above the initial gas budget, the only possible
    branch of `RD` is the out-of-gas branch. -/
theorem RD.oog_of_cost_gt {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {stk : List UInt256} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {acc : AccountMap}
    {k C : ℕ}
    (h : RD fork code ee g s0 pc stk mem aw rdata acc k C logs) (hgt : g.toNat < C) :
    X fork (g.toNat + 1) (D_J code 0) s0 = .error .OutOfGass := by
  unfold RD at h
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata,
      hacc, hee, hσ₀⟩
  · exact hoog
  · omega

/-! ## Halting terminals (`RETURN` ⇒ success, `REVERT` ⇒ revert)

`RDret`/`RDrev` are the **terminal** analogues of `RD`: instead of a reached cursor, they record
that the whole run `X (g+1) … s0` has *halted* — with a success (returning bytes `o`, final
account map `acc` and log series `logs`) or a revert. The combinators `RD.ret`/`RD.rev` step the final `RETURN`/`REVERT`
off an `RD` cursor, so a terminating segment composes in the `|>.` chain (`… |>.push0 |>.push0
|>.rev …`) instead of breaking out via `.out` + a manual halt step. -/

/-- Halting-success terminal: `X (g+1) … s0` returns the bytes `o` with account map `acc` and log
    series `logs`. -/
def RDret (fork : Ethereum.Fork) (code : ByteArray) (g : Sat256) (s0 : State)
    (acc : AccountMap) (o : ByteArray) (logs : LogSeries := s0.substate.logSeries) : Prop :=
  X fork (g.toNat + 1) (D_J code 0) s0 = .error .OutOfGass
  ∨ ∃ s', X fork (g.toNat + 1) (D_J code 0) s0 = .ok (.success s' o)
        ∧ s'.accountMap = acc ∧ s'.substate.logSeries = logs

/-- Halting-revert terminal: `X (g+1) … s0` reverts. -/
def RDrev (fork : Ethereum.Fork) (code : ByteArray) (g : Sat256) (s0 : State) : Prop :=
  X fork (g.toNat + 1) (D_J code 0) s0 = .error .OutOfGass
  ∨ ∃ g' o, X fork (g.toNat + 1) (D_J code 0) s0 = .ok (.revert g' o)

/-! ## Static mode

With `ee.perm = false` the first `SSTORE`, `LOG*` or value-transferring `CALL` raises
`StaticModeViolation` (after its gas checks).  `RDstatic` is the terminal; the `RD.*Static`
combinators step a cursor at such an opcode into it. -/

/-- Static-halt terminal: `X (g+1) … s0` runs out of gas or raises `StaticModeViolation`. -/
def RDstatic (fork : Ethereum.Fork) (code : ByteArray) (g : Sat256) (s0 : State) : Prop :=
  X fork (g.toNat + 1) (D_J code 0) s0 = .error .OutOfGass
  ∨ X fork (g.toNat + 1) (D_J code 0) s0 = .error .StaticModeViolation

/-! A trace segment that contains a path's first forbidden opcode is stated as a permission
split: `(I.perm = true ∧ P) ∨ (I.perm = false ∧ RDstatic fork …)`, where `P` is the segment's
ordinary conclusion.  The two projections below select the live side. -/

theorem permSplit_true {I : ExecutionEnv} {P Q : Prop} (hperm : I.perm = true)
    (h : (I.perm = true ∧ P) ∨ (I.perm = false ∧ Q)) : P :=
  h.elim (·.2) (fun ⟨hf, _⟩ => by rw [hf] at hperm; cases hperm)

theorem permSplit_false {I : ExecutionEnv} {P Q : Prop} (hperm : I.perm = false)
    (h : (I.perm = true ∧ P) ∨ (I.perm = false ∧ Q)) : Q :=
  h.elim (fun ⟨ht, _⟩ => by rw [ht] at hperm; cases hperm) (·.2)

/-- Continue the live side of a permission split. -/
theorem permSplit_bind {I : ExecutionEnv} {P P' Q : Prop}
    (h : (I.perm = true ∧ P) ∨ (I.perm = false ∧ Q)) (f : I.perm = true → P → P') :
    (I.perm = true ∧ P') ∨ (I.perm = false ∧ Q) :=
  h.imp (fun ⟨hp, x⟩ => ⟨hp, f hp x⟩) id

/-- A segment that may store nothing (a loop running zero iterations) concludes
    `P ∨ (I.perm = false ∧ Q)`; a later unconditional store completes the split. -/
theorem staticOr_bind {I : ExecutionEnv} {P P' Q : Prop}
    (h : P ∨ (I.perm = false ∧ Q)) (f : P → (I.perm = true ∧ P') ∨ (I.perm = false ∧ Q)) :
    (I.perm = true ∧ P') ∨ (I.perm = false ∧ Q) :=
  h.elim f Or.inr

theorem RD.sstoreStatic {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {σ : AccountMap} {k C : ℕ} {slot val : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (slot :: val :: t) mem aw rdata σ k C logs)
    (hperm : ee.perm = false)
    (hdec : decode code pc = some (.SSTORE, .none))
    (hov : t.length ≤ 1024) :
    RDstatic fork code g s0 := by
  unfold RD at h
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, _, hk, hC, _, _, _, _, hee, _⟩
  · exact Or.inl hoog
  · have hperms : s.executionEnv.perm = false := by rw [hee]; exact hperm
    have st := sstore_xstep_static (fork := fork) hcode hpc hdec hperms hstk hov
    rcases stepStatic (g := g) st hk hC with h | h
    · exact Or.inl (hX.trans h)
    · exact Or.inr (hX.trans h)

theorem RD.log1Static {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {σ : AccountMap} {k C : ℕ} {a b c : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: c :: t) mem aw rdata σ k C logs)
    (hperm : ee.perm = false)
    (hdec : decode code pc = some (.LOG1, .none))
    (hov : t.length ≤ 1024) :
    RDstatic fork code g s0 := by
  unfold RD at h
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, _, hk, hC, _, _, _, _, hee, _⟩
  · exact Or.inl hoog
  · have hperms : s.executionEnv.perm = false := by rw [hee]; exact hperm
    have st := log1_xstep_static (fork := fork) hcode hpc hdec hperms hstk hov
    rcases stepStatic (g := g) st hk hC with h | h
    · exact Or.inl (hX.trans h)
    · exact Or.inr (hX.trans h)

theorem RD.log0Static {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {σ : AccountMap} {k C : ℕ} {a b : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: t) mem aw rdata σ k C logs)
    (hperm : ee.perm = false)
    (hdec : decode code pc = some (.LOG0, .none))
    (hov : t.length ≤ 1024) :
    RDstatic fork code g s0 := by
  unfold RD at h
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, _, hk, hC, _, _, _, _, hee, _⟩
  · exact Or.inl hoog
  · have hperms : s.executionEnv.perm = false := by rw [hee]; exact hperm
    have st := log0_xstep_static (fork := fork) hcode hpc hdec hperms hstk hov
    rcases stepStatic (g := g) st hk hC with h | h
    · exact Or.inl (hX.trans h)
    · exact Or.inr (hX.trans h)

theorem RD.log2Static {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {σ : AccountMap} {k C : ℕ} {a b c d : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: c :: d :: t) mem aw rdata σ k C logs)
    (hperm : ee.perm = false)
    (hdec : decode code pc = some (.LOG2, .none))
    (hov : t.length ≤ 1024) :
    RDstatic fork code g s0 := by
  unfold RD at h
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, _, hk, hC, _, _, _, _, hee, _⟩
  · exact Or.inl hoog
  · have hperms : s.executionEnv.perm = false := by rw [hee]; exact hperm
    have st := log2_xstep_static (fork := fork) hcode hpc hdec hperms hstk hov
    rcases stepStatic (g := g) st hk hC with h | h
    · exact Or.inl (hX.trans h)
    · exact Or.inr (hX.trans h)

theorem RD.log3Static {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {σ : AccountMap} {k C : ℕ} {a b c d e : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: c :: d :: e :: t) mem aw rdata σ k C logs)
    (hperm : ee.perm = false)
    (hdec : decode code pc = some (.LOG3, .none))
    (hov : t.length ≤ 1024) :
    RDstatic fork code g s0 := by
  unfold RD at h
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, _, hk, hC, _, _, _, _, hee, _⟩
  · exact Or.inl hoog
  · have hperms : s.executionEnv.perm = false := by rw [hee]; exact hperm
    have st := log3_xstep_static (fork := fork) hcode hpc hdec hperms hstk hov
    rcases stepStatic (g := g) st hk hC with h | h
    · exact Or.inl (hX.trans h)
    · exact Or.inr (hX.trans h)

theorem RD.log4Static {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {σ : AccountMap} {k C : ℕ} {a b c d e f : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: b :: c :: d :: e :: f :: t) mem aw rdata σ k C logs)
    (hperm : ee.perm = false)
    (hdec : decode code pc = some (.LOG4, .none))
    (hov : t.length ≤ 1024) :
    RDstatic fork code g s0 := by
  unfold RD at h
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, _, hk, hC, _, _, _, _, hee, _⟩
  · exact Or.inl hoog
  · have hperms : s.executionEnv.perm = false := by rw [hee]; exact hperm
    have st := log4_xstep_static (fork := fork) hcode hpc hdec hperms hstk hov
    rcases stepStatic (g := g) st hk hC with h | h
    · exact Or.inl (hX.trans h)
    · exact Or.inr (hX.trans h)

/-- A value-transferring `CALL` in static mode halts before the call is made. -/
theorem RD.callValueStatic {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {σ : AccountMap} {k C : ℕ}
    {gasArg target valueWord inOffset inSize outOffset outSize : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc
          (gasArg :: target :: valueWord :: inOffset :: inSize :: outOffset :: outSize :: t)
          mem aw rdata σ k C logs)
    (hperm : ee.perm = false) (hval : valueWord ≠ ⟨0⟩)
    (hdec : decode code pc = some (.CALL, .none))
    (hov : t.length + 1 ≤ 1024) :
    RDstatic fork code g s0 := by
  unfold RD at h
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, _, hk, hC, _, _, _, _, hee, _⟩
  · exact Or.inl hoog
  · have hperms : s.executionEnv.perm = false := by rw [hee]; exact hperm
    obtain ⟨_, st⟩ := call_xstep_static (fork := fork) hcode hpc hdec hperms hval hstk hov
    rcases stepStatic (g := g) st hk hC with h | h
    · exact Or.inl (hX.trans h)
    · exact Or.inr (hX.trans h)

def RDinvalid (fork : Ethereum.Fork) (code : ByteArray) (g : Sat256) (s0 : State) : Prop :=
  X fork (g.toNat + 1) (D_J code 0) s0 = .error .OutOfGass ∨
  X fork (g.toNat + 1) (D_J code 0) s0 = .error .InvalidInstruction

theorem RD.invalid {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {stk : List UInt256} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {acc : AccountMap} {k C : ℕ}
    (h : RD fork code ee g s0 pc stk mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.INVALID, .none)) :
    RDinvalid fork code g s0 := by
  unfold RD at h
  unfold RDinvalid
  rcases h with hoog | ⟨s, hX, hcode, hpc, _hstk, _hgas, hk, hC, _hmem, _haw,
      _hrdata, _hacc, _hee, _hworld⟩
  · exact Or.inl hoog
  · right
    have st := invalid_xstep (fork := fork) hcode hpc hdec
    have hfuel : g.toNat + 1 - k = (g.toNat - k) + 1 := by omega
    rw [hX, hfuel]
    exact Xstep_X_X_except (g.toNat - k) s (D_J code 0) .InvalidInstruction st

/-- Coupled variant-indexed loop rule for a solc bytecode loop and a Stele `for` loop.

This is the `RD.whileLoopCarryFull` analogue used when the source loop body may revert before the
variant reaches zero.  The caller supplies the bytecode transitions for the false-condition exit
and the true-condition body entry, plus a body step that either reverts both sides or produces the
next carried state. -/
theorem RD.execForLoopOrRevertCarryFull {cfg : Config} {contract : ContractDecl} {imms : Store}
    {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {rdata : ByteArray} {α : Type}
    (header bodyHeader exit : UInt256) (condExpr : Expr) (post body : List Stmt)
    (Inv : ℕ → α → Store → EVM.State → Prop) (stk : α → List UInt256)
    (mem : α → ByteArray) (aw : α → UInt256)
    (acc : α → AccountMap)
    (exitStk : α → List UInt256)
    (hfalse : ∀ a L evm, Inv 0 a L evm →
      evalExpr? cfg { contract := contract, locals := L, immutables := imms } evm condExpr = .ok (.bool false))
    (hexit : ∀ a L evm, Inv 0 a L evm → ∀ k C,
      RD fork code ee g s0 header (stk a) (mem a) (aw a) rdata (acc a) k C logs →
      ∃ k' C', RD fork code ee g s0 exit (exitStk a) (mem a) (aw a) rdata (acc a) k' C' logs)
    (htrue : ∀ v a L evm, Inv (v + 1) a L evm →
      evalExpr? cfg { contract := contract, locals := L, immutables := imms } evm condExpr = .ok (.bool true))
    (henter : ∀ v a L evm, Inv (v + 1) a L evm → ∀ k C,
      RD fork code ee g s0 header (stk a) (mem a) (aw a) rdata (acc a) k C logs →
      ∃ k' C', RD fork code ee g s0 bodyHeader (stk a) (mem a) (aw a) rdata (acc a) k' C' logs)
    (hbody : ∀ v a L evm, Inv (v + 1) a L evm → ∀ k C,
      RD fork code ee g s0 bodyHeader (stk a) (mem a) (aw a) rdata (acc a) k C logs →
      (ExecBlock fork cfg { contract := contract, locals := L, immutables := imms } evm body .reverted ∧
        RDrev fork code g s0) ∨
      ∃ a' L1 evm1 L2 evm2 k' C',
        (ExecBlock fork cfg { contract := contract, locals := L, immutables := imms } evm body
            (.ok { contract := contract, locals := L1, immutables := imms } evm1) ∨
          ExecBlock fork cfg { contract := contract, locals := L, immutables := imms } evm body
            (.continue { contract := contract, locals := L1, immutables := imms } evm1)) ∧
        ExecBlock fork cfg { contract := contract, locals := L1, immutables := imms } evm1 post
          (.ok { contract := contract, locals := L2, immutables := imms } evm2) ∧
        Inv v a' L2 evm2 ∧
        RD fork code ee g s0 header (stk a') (mem a') (aw a') rdata (acc a') k' C' logs) :
    ∀ v a L evm, Inv v a L evm → ∀ k C,
      RD fork code ee g s0 header (stk a) (mem a) (aw a) rdata (acc a) k C logs →
      (∃ a' L' evm' k' C',
        ExecForLoop fork cfg { contract := contract, locals := L, immutables := imms } evm condExpr post body
          (.ok { contract := contract, locals := L', immutables := imms } evm') ∧
        Inv 0 a' L' evm' ∧
        RD fork code ee g s0 exit (exitStk a') (mem a') (aw a') rdata (acc a') k' C' logs) ∨
      (ExecForLoop fork cfg { contract := contract, locals := L, immutables := imms } evm condExpr post body .reverted ∧
        RDrev fork code g s0) := by
  intro v
  induction v with
  | zero =>
      intro a L evm hInv k C rd
      obtain ⟨k', C', rdExit⟩ := hexit a L evm hInv k C rd
      exact Or.inl ⟨a, L, evm, k', C', ExecForLoop.falseDone (hfalse a L evm hInv),
        hInv, rdExit⟩
  | succ v ih =>
      intro a L evm hInv k C rd
      obtain ⟨k1, C1, rdBody⟩ := henter v a L evm hInv k C rd
      rcases hbody v a L evm hInv k1 C1 rdBody with hrev | hstep
      · exact Or.inr ⟨ExecForLoop.bodyRevert (htrue v a L evm hInv) hrev.1, hrev.2⟩
      · rcases hstep with
          ⟨a', L1, evm1, L2, evm2, k2, C2, hbodyStep, hpost, hInv', rdNext⟩
        rcases ih a' L2 evm2 hInv' k2 C2 rdNext with hdone | hloopRev
        · rcases hdone with ⟨a'', L', evm', k', C', hloop, hInv0, rdExit⟩
          rcases hbodyStep with hbodyOk | hbodyCont
          · exact Or.inl ⟨a'', L', evm', k', C',
              ExecForLoop.iterate (htrue v a L evm hInv) hbodyOk hpost hloop,
              hInv0, rdExit⟩
          · exact Or.inl ⟨a'', L', evm', k', C',
              ExecForLoop.continueIter (htrue v a L evm hInv) hbodyCont hpost hloop,
              hInv0, rdExit⟩
        · rcases hloopRev with ⟨hloop, hrdRev⟩
          rcases hbodyStep with hbodyOk | hbodyCont
          · exact Or.inr
              ⟨ExecForLoop.iterate (htrue v a L evm hInv) hbodyOk hpost hloop, hrdRev⟩
          · exact Or.inr
              ⟨ExecForLoop.continueIter (htrue v a L evm hInv) hbodyCont hpost hloop,
                hrdRev⟩

/-- `RD.execForLoopOrRevertCarryFull` whose body may also halt in static mode on both sides
(a write under `I.perm = false`). -/
theorem RD.execForLoopOrRevertOrStaticCarryFull {cfg : Config} {contract : ContractDecl}
    {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {rdata : ByteArray} {α : Type}
    (header bodyHeader exit : UInt256) (condExpr : Expr) (post body : List Stmt)
    (Inv : ℕ → α → Store → EVM.State → Prop) (stk : α → List UInt256)
    (mem : α → ByteArray) (aw : α → UInt256)
    (acc : α → AccountMap)
    (exitStk : α → List UInt256)
    (hfalse : ∀ a L evm, Inv 0 a L evm →
      evalExpr? cfg { contract := contract, locals := L } evm condExpr = .ok (.bool false))
    (hexit : ∀ a L evm, Inv 0 a L evm → ∀ k C,
      RD fork code ee g s0 header (stk a) (mem a) (aw a) rdata (acc a) k C logs →
      ∃ k' C', RD fork code ee g s0 exit (exitStk a) (mem a) (aw a) rdata (acc a) k' C' logs)
    (htrue : ∀ v a L evm, Inv (v + 1) a L evm →
      evalExpr? cfg { contract := contract, locals := L } evm condExpr = .ok (.bool true))
    (henter : ∀ v a L evm, Inv (v + 1) a L evm → ∀ k C,
      RD fork code ee g s0 header (stk a) (mem a) (aw a) rdata (acc a) k C logs →
      ∃ k' C', RD fork code ee g s0 bodyHeader (stk a) (mem a) (aw a) rdata (acc a) k' C' logs)
    (hbody : ∀ v a L evm, Inv (v + 1) a L evm → ∀ k C,
      RD fork code ee g s0 bodyHeader (stk a) (mem a) (aw a) rdata (acc a) k C logs →
      (ExecBlock fork cfg { contract := contract, locals := L } evm body .reverted ∧
        RDrev fork code g s0) ∨
      (ExecBlock fork cfg { contract := contract, locals := L } evm body .staticViolation ∧
        RDstatic fork code g s0) ∨
      ∃ a' L1 evm1 L2 evm2 k' C',
        (ExecBlock fork cfg { contract := contract, locals := L } evm body
            (.ok { contract := contract, locals := L1 } evm1) ∨
          ExecBlock fork cfg { contract := contract, locals := L } evm body
            (.continue { contract := contract, locals := L1 } evm1)) ∧
        ExecBlock fork cfg { contract := contract, locals := L1 } evm1 post
          (.ok { contract := contract, locals := L2 } evm2) ∧
        Inv v a' L2 evm2 ∧
        RD fork code ee g s0 header (stk a') (mem a') (aw a') rdata (acc a') k' C' logs) :
    ∀ v a L evm, Inv v a L evm → ∀ k C,
      RD fork code ee g s0 header (stk a) (mem a) (aw a) rdata (acc a) k C logs →
      (∃ a' L' evm' k' C',
        ExecForLoop fork cfg { contract := contract, locals := L } evm condExpr post body
          (.ok { contract := contract, locals := L' } evm') ∧
        Inv 0 a' L' evm' ∧
        RD fork code ee g s0 exit (exitStk a') (mem a') (aw a') rdata (acc a') k' C' logs) ∨
      (ExecForLoop fork cfg { contract := contract, locals := L } evm condExpr post body .reverted ∧
        RDrev fork code g s0) ∨
      (ExecForLoop fork cfg { contract := contract, locals := L } evm condExpr post body
          .staticViolation ∧
        RDstatic fork code g s0) := by
  intro v
  induction v with
  | zero =>
      intro a L evm hInv k C rd
      obtain ⟨k', C', rdExit⟩ := hexit a L evm hInv k C rd
      exact Or.inl ⟨a, L, evm, k', C', ExecForLoop.falseDone (hfalse a L evm hInv),
        hInv, rdExit⟩
  | succ v ih =>
      intro a L evm hInv k C rd
      obtain ⟨k1, C1, rdBody⟩ := henter v a L evm hInv k C rd
      rcases hbody v a L evm hInv k1 C1 rdBody with hrev | hst | hstep
      · exact Or.inr (Or.inl ⟨ExecForLoop.bodyRevert (htrue v a L evm hInv) hrev.1, hrev.2⟩)
      · exact Or.inr (Or.inr ⟨ExecForLoop.bodyStatic (htrue v a L evm hInv) hst.1, hst.2⟩)
      · rcases hstep with
          ⟨a', L1, evm1, L2, evm2, k2, C2, hbodyStep, hpost, hInv', rdNext⟩
        have hiter : ∀ {r : ExecResult},
            ExecForLoop fork cfg { contract := contract, locals := L2 } evm2 condExpr post body r →
            ExecForLoop fork cfg { contract := contract, locals := L } evm condExpr post body r := by
          intro r hloop
          rcases hbodyStep with hbodyOk | hbodyCont
          · exact ExecForLoop.iterate (htrue v a L evm hInv) hbodyOk hpost hloop
          · exact ExecForLoop.continueIter (htrue v a L evm hInv) hbodyCont hpost hloop
        rcases ih a' L2 evm2 hInv' k2 C2 rdNext with hdone | hloopRev | hloopSt
        · rcases hdone with ⟨a'', L', evm', k', C', hloop, hInv0, rdExit⟩
          exact Or.inl ⟨a'', L', evm', k', C', hiter hloop, hInv0, rdExit⟩
        · exact Or.inr (Or.inl ⟨hiter hloopRev.1, hloopRev.2⟩)
        · exact Or.inr (Or.inr ⟨hiter hloopSt.1, hloopSt.2⟩)

/-- A terminal opcode whose gas check fails leaves the whole run out of gas (shared by
    `RD.ret`/`RD.rev`).  `stepOOG` does not apply — it wants the *continue* control `.none`,
    whereas a halt step carries `.some (_, o)` — so we peel the erroring `Xstep` directly. -/
private theorem RD.terminalOOG {code : ByteArray} {g : Sat256} {s0 s : State} {k C cost : ℕ}
    {res : Except ExecutionException (State × Option (HaltCause × ByteArray))}
    (hgas : s.machineState.gasAvailable = g.subNat C)
    (hstep : Xstep fork (D_J code 0) s
              = if s.machineState.gasAvailable.toNat < cost then .error .OutOfGass else res)
    (hk : k ≤ C) (hC : C ≤ g.toNat) (hOOG : g.toNat < C + cost)
    (hX : X fork (g.toNat + 1) (D_J code 0) s0 = X fork (g.toNat + 1 - k) (D_J code 0) s) :
    X fork (g.toNat + 1) (D_J code 0) s0 = .error .OutOfGass := by
  rw [hX]
  have hgg : s.machineState.gasAvailable.toNat < cost := by
    rw [hgas, Sat256.subNat_toNat]
    omega
  have hstepE : Xstep fork (D_J code 0) s = .error .OutOfGass := by rw [hstep, if_pos hgg]
  have hfuel : g.toNat + 1 - k = (g.toNat + 1 - (k + 1)) + 1 := by omega
  rw [hfuel]; exact Ethereum.EVM.Xstep_X_X_except _ s _ _ hstepE

/-- `RETURNDATACOPY` terminal OOG: if the memory-expansion component alone is larger than the
    whole transaction gas, the reached cursor makes the entire run out of gas. -/
theorem RD.returndatacopyOOG_error {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c : UInt256} {t : List UInt256} (mcost : ℕ)
    (h : RD fork code ee g s0 pc (a :: b :: c :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.RETURNDATACOPY, .none))
    (hguard : b.toNat + c.toNat ≤ rdata.size)
    (hmc : Cₘ (M aw a c) - Cₘ aw = mcost)
    (hOOG : g.toNat < mcost)
    (hov : t.length ≤ 1024) :
    X fork (g.toNat + 1) (D_J code 0) s0 = .error .OutOfGass := by
  unfold RD at h
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, _hmem, haw, hrdata, _hacc, _hee, _hσ₀⟩
  · exact hoog
  · have hmcS : memoryExpansionCost s .RETURNDATACOPY = mcost := by
      simpa only [memoryExpansionCost, memoryExpansionCost.μᵢ', haw, hstk,
        List.getElem!_cons_zero, List.getElem!_cons_succ, M] using hmc
    have hmemok : ¬ b.toNat + c.toNat > s.machineState.returnData.size := by
      rw [hrdata]
      omega
    have st := returndatacopy_xstep (fork := fork) hcode hpc hdec hstk hmemok hov
    rw [hmcS] at st
    rw [collapse_two_stage] at st
    exact hX.trans (stepOOG hgas st hk hC (by
      have hcopy_nonneg :
          0 ≤ GasConstants.Gverylow + GasConstants.Gcopy * ((c.toNat + 31) / 32) :=
        Nat.zero_le _
      omega))

/-- `RETURNDATACOPY` terminal OOG, packaged as an `RDrev` for older call sites. -/
theorem RD.returndatacopyOOG {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c : UInt256} {t : List UInt256} (mcost : ℕ)
    (h : RD fork code ee g s0 pc (a :: b :: c :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.RETURNDATACOPY, .none))
    (hguard : b.toNat + c.toNat ≤ rdata.size)
    (hmc : Cₘ (M aw a c) - Cₘ aw = mcost)
    (hOOG : g.toNat < mcost)
    (hov : t.length ≤ 1024) :
    RDrev fork code g s0 :=
  Or.inl (RD.returndatacopyOOG_error mcost h hdec hguard hmc hOOG hov)

private theorem Xi_error_of_X_sat
    {σ σ₀ A I} {e} {g : Sat256}
    (h : X fork (g.toNat + 1) (D_J I.code 0)
            (initState σ σ₀ g A I) = .error e) :
    Ξ fork σ σ₀ g.toUInt256 A I = .error e :=
  Xi_error_of_X (g := g.toUInt256) (by
    simpa [initState, Sat256.ofUInt256, Sat256.toUInt256] using h)

private theorem Xi_revert_of_X_sat
    {σ σ₀ A I} {g' o} {g : Sat256}
    (h : X fork (g.toNat + 1) (D_J I.code 0)
            (initState σ σ₀ g A I)
          = .ok (.revert g' o)) :
    Ξ fork σ σ₀ g.toUInt256 A I = .ok (.revert g' o) :=
  Xi_revert_of_X (g := g.toUInt256) (by
    simpa [initState, Sat256.ofUInt256, Sat256.toUInt256] using h)

private theorem Xi_success_of_X_sat
    {σ σ₀ A I} {s' o} {g : Sat256}
    (h : X fork (g.toNat + 1) (D_J I.code 0)
            (initState σ σ₀ g A I)
          = .ok (.success s' o)) :
    Ξ fork σ σ₀ g.toUInt256 A I
      = .ok (.success (s'.accountMap, s'.machineState.gasAvailable.toUInt256,
                       s'.substate) o) :=
  Xi_success_of_X (g := g.toUInt256) (by
    simpa [initState, Sat256.ofUInt256, Sat256.toUInt256] using h)

/-- `RETURN`: terminate, returning `mem[off .. off+len]` (resolved to the literal `oval`).  Turns an
    `RD` cursor into the halting-success terminal `RDret`. -/
theorem RD.ret {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {off len : UInt256} {t : List UInt256} (mcost : ℕ) (oval : ByteArray)
    (h : RD fork code ee g s0 pc (off :: len :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.RETURN, .none))
    (hmc : Cₘ (M aw off len) - Cₘ aw = mcost)
    (hoval : mem.readWithPadding off.toNat len.toNat = oval)
    (hov : t.length ≤ 1024) :
    RDret fork code g s0 acc oval logs := by
  unfold RD at h
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, _hrdata, hacc, _hee, _hσ₀,
    hlogs⟩
  · exact Or.inl hoog
  · have hmcS : memoryExpansionCost s .RETURN = mcost := by
      simpa only [memoryExpansionCost, memoryExpansionCost.μᵢ', haw, hstk,
        List.getElem!_cons_zero, List.getElem!_cons_succ, M] using hmc
    have st := return_xstep (fork := fork) hcode hpc hdec hstk hov
    rw [hmcS, show s.machineState.memory.readWithPadding off.toNat len.toNat = oval from by
      rw [hmem, hoval]] at st
    by_cases gg : g.toNat < C + mcost
    · exact Or.inl (RD.terminalOOG hgas st hk hC gg hX)
    · exact Or.inr ⟨stReturn s off len t, hX.trans (stepHaltSuccess hgas st hk (by omega)),
        hacc, hlogs⟩

theorem RD.genRet {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {off len : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (off :: len :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.RETURN, .none))
    (hov : t.length ≤ 1024) :
    RDret fork code g s0 acc (mem.readWithPadding off.toNat len.toNat) logs := by
  exact RD.ret (memExpansionCost aw off len)
    (mem.readWithPadding off.toNat len.toNat) h hdec rfl rfl hov

/-- `STOP`: terminate with **empty** output (cost `Gzero = 0`).  Turns an `RD` cursor into the
    halting-success terminal `RDret fork … ByteArray.empty`. -/
theorem RD.stop {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {stk : List UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    (h : RD fork code ee g s0 pc stk mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.STOP, .none))
    (hov : stk.length ≤ 1024) :
    RDret fork code g s0 acc ByteArray.empty logs := by
  unfold RD at h
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, _hmem, _haw, _hrdata, hacc, _hee,
    _hσ₀, hlogs⟩
  · exact Or.inl hoog
  · have st := stop_xstep (fork := fork) hcode hpc hdec hstk hov
    refine Or.inr ⟨stStop s, hX.trans (stepHaltSuccess (cost := 0) hgas ?_ hk (by omega)),
      hacc, hlogs⟩
    rw [if_neg (Nat.not_lt_zero _)]; exact st

/-- `REVERT`: terminate with a revert returning `mem[off .. off+len]`.  Turns an `RD` cursor into the
    halting-revert terminal `RDrev`. -/
theorem RD.rev {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {off len : UInt256} {t : List UInt256} (mcost : ℕ)
    (h : RD fork code ee g s0 pc (off :: len :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.REVERT, .none))
    (hmc : Cₘ (M aw off len) - Cₘ aw = mcost)
    (hov : t.length ≤ 1024) :
    RDrev fork code g s0 := by
  unfold RD at h
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, _hmem, haw, _hrdata, _hacc, _hee⟩
  · exact Or.inl hoog
  · have hmcS : memoryExpansionCost s .REVERT = mcost := by
      simpa only [memoryExpansionCost, memoryExpansionCost.μᵢ', haw, hstk,
        List.getElem!_cons_zero, List.getElem!_cons_succ, M] using hmc
    have st := revert_xstep (fork := fork) hcode hpc hdec hstk hov
    rw [hmcS] at st
    by_cases gg : g.toNat < C + mcost
    · exact Or.inl (RD.terminalOOG hgas st hk hC gg hX)
    · exact Or.inr ⟨_, _, hX.trans (stepHaltRevert hgas st hk (by omega))⟩

theorem RD.genRev {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {off len : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (off :: len :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.REVERT, .none))
    (hov : t.length ≤ 1024) :
    RDrev fork code g s0 := by
  exact RD.rev (memExpansionCost aw off len) h hdec rfl hov

end Reasoning.Reach

namespace Reasoning.Theory

/-! ## Coverage helpers — build a `runtimeRefinementFor` case from a `Ξ` outcome -/

/-- `Ξ` runs out of gas ⇒ the `outOfGas` case. -/
theorem reEquiv_outOfGas {immutables : Store} {cfg contract σ σ₀ g A I}
    (h : Ξ fork σ σ₀ g A I = .error .OutOfGass) :
    runtimeRefinementFor fork cfg contract σ σ₀ g A I immutables :=
  .outOfGas h

/-- When a contract has no `receive`/`fallback`, a successful `dispatchMsg` is a successful
    selector dispatch: the receive and fallback arms of `dispatchMsg` are `none`.  Shared by the
    `decodingFailed`/`execution` coverage helpers below. -/
theorem selectorDispatchMsg_eq_some_of_dispatchMsg_eq_some
    {contract : ContractDecl} {calldata : ByteArray} {transition : TransitionDecl}
    (hreceive : contract.receive = none)
    (hfallback : contract.fallback = none)
    (h : dispatchMsg contract calldata = some transition) :
    selectorDispatchMsg contract calldata = some transition := by
  unfold dispatchMsg at h
  cases hsel : selectorDispatchMsg contract calldata with
  | none =>
      have hreceiveDispatch : receiveDispatchMsg contract calldata = none := by
        simp [receiveDispatchMsg, hreceive]
      rw [hsel, hreceiveDispatch, hfallback] at h
      simp at h
  | some selected =>
      rw [hsel] at h
      simpa using h

/-- Stele fails to dispatch and `Ξ` reverts ⇒ an execution producing `.noMatch`. -/
theorem reEquiv_noDispatch {immutables : Store} {cfg contract σ σ₀ g A I} {g' o}
    (hd : dispatchMsg contract I.calldata = none)
    (h : Ξ fork σ σ₀ g A I = .ok (.revert g' o)) :
    runtimeRefinementFor fork cfg contract σ σ₀ g A I immutables :=
  .execution h (.noMatch hd) (.noMatch rfl rfl)

/-- Stele dispatches but decoding fails and `Ξ` reverts ⇒ `decodingFailed`. The Stele body does
    not execute. -/
theorem reEquiv_decodingFailed {immutables : Store}
    {cfg contract σ σ₀ g A I} {t g' o}
    (hd : dispatchMsg contract I.calldata = some t)
    (hdec : cfg.externalABI.decodeCalldata? (t.params.map Param.name)
              (transitionSignature t).paramTypes I.calldata = none)
    (h : Ξ fork σ σ₀ g A I = .ok (.revert g' o))
    (hfallback : contract.fallback = none := by rfl)
    (hreceive : contract.receive = none := by rfl) :
    runtimeRefinementFor fork cfg contract σ σ₀ g A I immutables :=
  .execution h
    (.decodingFailed
      (selectorDispatchMsg_eq_some_of_dispatchMsg_eq_some hreceive hfallback hd) hdec)
    (.decodingFailed rfl rfl)

/-- The Stele transition executes (to `actRes`) and `Ξ`'s result matches ⇒ the `execution` case.
    Both executions start from `σ`; `hequiv` carries their result coupling, including account-map
    equality on success. -/
theorem reEquiv_execution {immutables : Store}
    {cfg contract σ σ₀ A I} {t callargs actRes}
    {g : UInt256}
    (hd : dispatchMsg contract I.calldata = some t)
    (hdec : cfg.externalABI.decodeCalldata? (t.params.map Param.name)
              (transitionSignature t).paramTypes I.calldata = some callargs)
    (hbody : ExecTransitionBody fork cfg contract
              (initState σ σ₀ (.ofUInt256 g) A I) callargs t.body actRes immutables)
    (hequiv : execResultsEquiv (Ξ fork σ σ₀ g A I) actRes (.abi t.returnType))
    (hfallback : contract.fallback = none := by rfl)
    (hreceive : contract.receive = none := by rfl) :
    runtimeRefinementFor fork cfg contract σ σ₀ g A I immutables :=
  .execution rfl
    (.intro (selectorDispatchMsg_eq_some_of_dispatchMsg_eq_some hreceive hfallback hd)
      rfl hdec rfl hbody)
    hequiv

/-- The receive transition executes without selector ABI decoding and `Ξ`'s result matches. -/
theorem reEquiv_receiveExecution {immutables : Store}
    {cfg contract σ σ₀ A I} {t actRes}
    {g : UInt256}
    (hreceive : receiveDispatchMsg contract I.calldata = some t)
    (hparams : t.params = [])
    (hreturn : t.returnType = [])
    (hbody : ExecTransitionBody fork cfg contract
              (initState σ σ₀ (.ofUInt256 g) A I) ∅ t.body actRes immutables)
    (hequiv : execResultsEquiv (Ξ fork σ σ₀ g A I) actRes (.abi [])) :
    runtimeRefinementFor fork cfg contract σ σ₀ g A I immutables :=
  .execution rfl (.receive hreceive hparams hreturn rfl hbody) hequiv

end Reasoning.Theory

namespace Reasoning.Reach

open Reasoning.Theory

/-! ## From RD terminals to Stele runtime-equivalence

`RDret`/`RDrev` record that the *whole* run `X (g+1) … (initState …)` halts.  These
eliminators carry that halting fact across the `X → Ξ` bridge (`Xi_*_of_X`) and into a
`runtimeRefinementFor` case, folding the out-of-gas alternative into `reEquiv_outOfGas`
*once*.  A revert/success segment therefore reaches the Stele layer compositionally — e.g.
`(powX_short …).reEquivNoDispatch hcode (powDispatch_none_short …)` — with no per-site
`rcases` / `Xi_*_of_X` / `reEquiv_*` plumbing.  All four are contract- and bytecode-generic
(`hcode : I.code = code` bridges the concrete bytecode back to `I.code`). -/

/-- Eliminate an `RDrev` into a `runtimeRefinementFor`: the OOG alternative becomes the
    `outOfGas` case automatically, and the continuation `k` receives the `Ξ`-level revert. -/
theorem RDrev.reEquivElim {immutables : Store}
    {cfg contract σ σ₀ A I} {g : Sat256}
    {code : ByteArray}
    (hcode : I.code = code)
    (h : RDrev fork code g (initState σ σ₀ g A I))
    (k : ∀ g' o,
          Ξ fork σ σ₀ g.toUInt256 A I = .ok (.revert g' o) →
          runtimeRefinementFor fork cfg contract σ σ₀
            g.toUInt256 A I immutables) :
    runtimeRefinementFor fork cfg contract σ σ₀
      g.toUInt256 A I immutables := by
  rcases h with hoog | ⟨g', o, hX⟩
  · exact reEquiv_outOfGas (Xi_error_of_X_sat (by rw [← hcode] at hoog; exact hoog))
  · exact k g' o (Xi_revert_of_X_sat (by rw [← hcode] at hX; exact hX))

/-- `RDrev fork ⇒ noMatch`: revert with Stele failing to dispatch; the Stele body does not run. -/
theorem RDrev.reEquivNoDispatch {immutables : Store}
    {cfg contract σ σ₀ A I} {g : Sat256}
    {code : ByteArray}
    (hcode : I.code = code) (h : RDrev fork code g (initState σ σ₀ g A I))
    (hd : dispatchMsg contract I.calldata = none) :
    runtimeRefinementFor fork cfg contract σ σ₀
      g.toUInt256 A I immutables :=
  h.reEquivElim hcode fun _ _ hrev => reEquiv_noDispatch hd hrev

/-- `RDrev fork ⇒ decodingFailed`: Stele dispatches to `t` but calldata-decoding fails; the Stele body
    does not run. -/
theorem RDrev.reEquivDecodingFailed {immutables : Store}
    {cfg contract σ σ₀ A I} {g : Sat256}
    {code : ByteArray} {t}
    (hcode : I.code = code) (h : RDrev fork code g (initState σ σ₀ g A I))
    (hd : dispatchMsg contract I.calldata = some t)
    (hdec : cfg.externalABI.decodeCalldata? (t.params.map Param.name)
              (transitionSignature t).paramTypes I.calldata = none)
    (hfallback : contract.fallback = none := by rfl)
    (hreceive : contract.receive = none := by rfl) :
    runtimeRefinementFor fork cfg contract σ σ₀
      g.toUInt256 A I immutables :=
  h.reEquivElim hcode fun _ _ hrev => reEquiv_decodingFailed hd hdec hrev hfallback hreceive

/-- Eliminate an `RDret` into a `runtimeRefinementFor`: the OOG alternative becomes the
    `outOfGas` case automatically; the continuation `k` receives the `Ξ`-level success, with
    the account map projected back to the carried `σ`, and the run's logs. -/
theorem RDret.reEquivElim {immutables : Store}
    {cfg contract σ σ₀ A I} {g : Sat256}
    {code o : ByteArray}
    (hcode : I.code = code)
    (h : RDret fork code g (initState σ σ₀ g A I) σ o logs)
    (k : ∀ (g' : UInt256) (A' : Substate),
          Ξ fork σ σ₀ g.toUInt256 A I = .ok (.success (σ, g', A') o) →
          A'.logSeries = logs →
          runtimeRefinementFor fork cfg contract σ σ₀
            g.toUInt256 A I immutables) :
    runtimeRefinementFor fork cfg contract σ σ₀
      g.toUInt256 A I immutables := by
  rcases h with hoog | ⟨s, hX, hacc, hlogs⟩
  · exact reEquiv_outOfGas (Xi_error_of_X_sat (by rw [← hcode] at hoog; exact hoog))
  · have hσ : s.accountMap = σ := hacc
    have hxi := Xi_success_of_X_sat (by rw [← hcode] at hX; exact hX)
    rw [hσ] at hxi
    exact k _ _ hxi hlogs

/-! ## Callable interface — exposing a segment's raw `Ξ` result

`xiResult` turns an `RDret`/`RDrev` over `initState` into the `Ξ`-level disjunction (out-of-gas or
the concrete halt). -/

/-- A success segment's **raw `Ξ` result**: either the run OOGs, or `Ξ` halts with success returning
    `o`, with the account map projected back to the carried `σ` and the logs `logs`. -/
theorem RDret.xiResult {σ σ₀ A I} {g : Sat256} {code o : ByteArray}
    (hcode : I.code = code)
    (h : RDret fork code g (initState σ σ₀ g A I) σ o logs) :
    Ξ fork σ σ₀ g.toUInt256 A I = .error .OutOfGass
    ∨ ∃ (g' : UInt256) (A' : Substate),
        Ξ fork σ σ₀ g.toUInt256 A I = .ok (.success (σ, g', A') o) ∧ A'.logSeries = logs := by
  rcases h with hoog | ⟨s, hX, hacc, hlogs⟩
  · exact Or.inl (Xi_error_of_X_sat (by rw [← hcode] at hoog; exact hoog))
  · have hσ : s.accountMap = σ := hacc
    have hxi := Xi_success_of_X_sat (by rw [← hcode] at hX; exact hX)
    rw [hσ] at hxi
    exact Or.inr ⟨_, _, hxi, hlogs⟩

/-- A revert segment's **raw `Ξ` result**: either the run OOGs, or `Ξ` halts with a revert. -/
theorem RDrev.xiResult {σ σ₀ A I} {g : Sat256} {code : ByteArray}
    (hcode : I.code = code)
    (h : RDrev fork code g (initState σ σ₀ g A I)) :
    Ξ fork σ σ₀ g.toUInt256 A I = .error .OutOfGass
    ∨ ∃ (g' : UInt256) (o : ByteArray), Ξ fork σ σ₀ g.toUInt256 A I = .ok (.revert g' o) := by
  rcases h with hoog | ⟨g', o, hX⟩
  · exact Or.inl (Xi_error_of_X_sat (by rw [← hcode] at hoog; exact hoog))
  · exact Or.inr ⟨g', o, Xi_revert_of_X_sat (by rw [← hcode] at hX; exact hX)⟩

/-! ## Static-halt terminals to Stele runtime-equivalence -/

/-- A static-mode segment's **raw `Ξ` result**: out of gas, or a `StaticModeViolation` halt. -/
theorem RDstatic.xiResult {σ σ₀ A I} {g : Sat256} {code : ByteArray}
    (hcode : I.code = code) (h : RDstatic fork code g (initState σ σ₀ g A I)) :
    Ξ fork σ σ₀ g.toUInt256 A I = .error .OutOfGass
    ∨ Ξ fork σ σ₀ g.toUInt256 A I = .error .StaticModeViolation := by
  rcases h with hoog | hst
  · exact Or.inl (Xi_error_of_X_sat (by rw [← hcode] at hoog; exact hoog))
  · exact Or.inr (Xi_error_of_X_sat (by rw [← hcode] at hst; exact hst))

/-- Eliminate an `RDstatic` into a `runtimeRefinementFor`: the OOG alternative becomes the
    `outOfGas` case; the continuation `k` receives the `Ξ`-level static halt. -/
theorem RDstatic.reEquivElim {immutables : Store} {cfg contract σ σ₀ A I} {g : Sat256} {code : ByteArray}
    (hcode : I.code = code) (h : RDstatic fork code g (initState σ σ₀ g A I))
    (k : Ξ fork σ σ₀ g.toUInt256 A I = .error .StaticModeViolation →
          runtimeRefinementFor fork cfg contract σ σ₀ g.toUInt256 A I immutables) :
    runtimeRefinementFor fork cfg contract σ σ₀ g.toUInt256 A I immutables := by
  rcases h.xiResult hcode with hoog | hst
  · exact reEquiv_outOfGas hoog
  · exact k hst

/-- `RDstatic fork ⇒ execution` with `staticHalt`: the dispatched Stele body also halts in static mode. -/
theorem RDstatic.reEquivStaticHalt {immutables : Store} {cfg contract σ σ₀ A I} {g : Sat256} {code : ByteArray}
    {t callargs}
    (hcode : I.code = code) (h : RDstatic fork code g (initState σ σ₀ g A I))
    (hd : dispatchMsg contract I.calldata = some t)
    (hdec : cfg.externalABI.decodeCalldata? (t.params.map Param.name)
              (transitionSignature t).paramTypes I.calldata = some callargs)
    (hbody : ExecTransitionBody fork cfg contract
              (initState σ σ₀ g A I) callargs t.body .staticViolation immutables)
    (hfallback : contract.fallback = none := by rfl)
    (hreceive : contract.receive = none := by rfl) :
    runtimeRefinementFor fork cfg contract σ σ₀ g.toUInt256 A I immutables :=
  h.reEquivElim hcode fun hst =>
    reEquiv_execution hd hdec hbody (by rw [hst]; exact execResultsEquiv.staticHalt rfl rfl)
      hfallback hreceive

/-- The `receive` twin of `RDstatic.reEquivStaticHalt`. -/
theorem RDstatic.reEquivReceiveStaticHalt {immutables : Store} {cfg contract σ σ₀ A I} {g : Sat256}
    {code : ByteArray} {t}
    (hcode : I.code = code) (h : RDstatic fork code g (initState σ σ₀ g A I))
    (hreceive : receiveDispatchMsg contract I.calldata = some t)
    (hparams : t.params = []) (hreturn : t.returnType = [])
    (hbody : ExecTransitionBody fork cfg contract (initState σ σ₀ g A I) ∅ t.body .staticViolation immutables) :
    runtimeRefinementFor fork cfg contract σ σ₀ g.toUInt256 A I immutables :=
  h.reEquivElim hcode fun hst =>
    reEquiv_receiveExecution hreceive hparams hreturn hbody
      (by rw [hst]; exact execResultsEquiv.staticHalt rfl rfl)

/-! ## `evm_run` — a boilerplate-eliding chain builder

Every straight-line combinator above ends in the *same* two trailing proofs: a decode
fact (`by decide`, since on the concrete contracts the bytecode is a literal) and a
stack-depth bound (`by evm_ov`).  Writing them out on each of ~50 ops per segment is
pure noise.  `evm_run base with [op, op, …]` threads `base` through the listed
combinators left-to-right, auto-supplying both proofs:

```
exact evm_run h with [
  jumpdest, push0, dup2, swap1, pop,          -- uniform ops: ` (by decide) (by evm_ov)`
  push2 ⟨174⟩,                                -- a push carries its value, proofs still auto
  jumpiT hb hjd, jump hjd, jumpiNT hb,        -- control flow: value proofs inline, decode/ov auto
  raw routine9c hret (by evm_ov),             -- anything else: written verbatim after `raw`
  raw ret 0 oval (by decide) hmc hoval (by evm_ov) ]
```

Only `decode`/overflow are inferred; every *value* proof (`hjd`, `hb`, `hret`, memory
costs, …) is still supplied explicitly, so nothing about the proof is hidden.  Use
`raw` for any op whose argument shape is not `… (by decide) (by evm_ov)`
(`mstore`/`mload`/`ret`/`rev`/`routine*`). -/

/-- Universal stack-depth discharger: reduce concrete `length`s then `omega` (which also
    picks up a variable tail's bound from context); fall back to bare `omega`. -/
macro "evm_ov" : tactic =>
  `(tactic| first | (simp only [List.length_cons, List.length_nil]; omega) | omega)

/-- Discharge concrete memory costs, including the word-sized `M` expression. -/
macro "mem_cost" : term =>
  `(by
      first
      | rfl
      | decide
      | (simp only [M]; decide)
      | (intro s haws hstks
         set_option linter.unusedSimpArgs false in
           simp only [memoryExpansionCost, memoryExpansionCost.μᵢ', haws, hstks,
             List.getElem!_cons_zero, List.getElem!_cons_succ]
         decide))

/-- One step of an `evm_run` chain. -/
declare_syntax_cat evmStep
/-- Verbatim step: the combinator and all its arguments are written out unchanged. -/
syntax "raw " ident (term:max)* : evmStep
/-- Cooked step: combinator + value args; decode/overflow proofs are auto-supplied. -/
syntax ident (term:max)* : evmStep

syntax "evm_run " term:max " with " "[" evmStep,* "]" : term

open Lean in
macro_rules
  | `(evm_run $base:term with [ $steps,* ]) => do
      let mut acc := base
      for s in steps.getElems do
        match s with
        | `(evmStep| raw $op:ident $args*) =>
            acc ← `($(acc).$op $args*)
        | `(evmStep| $op:ident $args*) =>
            -- The first auto-supplied proof is the `decode code pc = …` obligation; discharge it
            -- with `native_decide` rather than `decide`.  `decode` kernel-reduces by scanning the
            -- bytecode `ByteArray` literal (O(pc) per step), so `decide` costs ~300–450ms per
            -- opcode on large bytecode; `native_decide` compiles the check and runs it in
            -- ~15ms.  This adds no new trust category: every `jump (by jump_dest)` already trusts the
            -- compiler via `native_decide`, so the proofs depend on it pervasively already.
            match op.getId with
            | `jump    => acc ← `($(acc).jump (by native_decide) $(args[0]!) (by evm_ov))
            | `jumpiT  => acc ← `($(acc).jumpiT (by native_decide) $(args[0]!) $(args[1]!) (by evm_ov))
            | `jumpiNT => acc ← `($(acc).jumpiNT (by native_decide) $(args[0]!) (by evm_ov))
            | _        => acc ← `($(acc).$op $args* (by native_decide) (by evm_ov))
        | _ => Macro.throwUnsupported
      return acc


/-- **SELFBALANCE**: push the code owner's balance (`acc.get? ee.codeOwner |>.elim ⟨0⟩ (·.balance)`)
    onto the stack (cost `Glow = 5`, pc += 1). -/
theorem RD.selfbalance {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {stk : List UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    (h : RD fork code ee g s0 pc stk mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.SELFBALANCE, .none))
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩)
      ((acc.get? ee.codeOwner |>.elim ⟨0⟩ (·.balance)) :: stk) mem aw rdata acc
      (k + 1) (C + GasConstants.Glow) logs := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata, hacc, hee, hworld⟩
  · exact Or.inl hoog
  · have st := selfbalance_xstep (fork := fork) hcode hpc hdec hstk hov
    by_cases gg : g.toNat < C + GasConstants.Glow
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · refine Or.inr ⟨stSelfbalance s,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_,
        (by have : 1 ≤ GasConstants.Glow := (by decide); omega), by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stSelfbalance]; exact hcode
      · simp only [stSelfbalance]; rw [hpc]
      · simp only [stSelfbalance]; rw [hstk, hee, hacc]
      · simp only [stSelfbalance]; rw [hgas, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stSelfbalance]; exact hmem
      · simp only [stSelfbalance]; exact haw
      · simp only [stSelfbalance]; exact hrdata
      · simp only [stSelfbalance]; exact hacc
      · exact hee
      · exact hworld


theorem RD.mloadSymbolic {code I g s0 pc offset R mem aw rdata acc k C}
    (h : RD fork code I g s0 pc (offset :: R) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.MLOAD, .none)) (hov : R.length + 1 ≤ 1024) :
    RD fork code I g s0 (pc + ⟨1⟩) (loadedWord mem offset :: R)
      mem (expandedWords aw offset ⟨32⟩) rdata acc (k + 1)
      (C + (expansionCost aw offset ⟨32⟩ + 3)) logs := by
  exact h.mload (expansionCost aw offset ⟨32⟩) (loadedWord mem offset)
    (expandedWords aw offset ⟨32⟩) hdec rfl rfl rfl hov

theorem RD.mstoreSymbolic {code I g s0 pc offset value R mem aw rdata acc k C}
    (h : RD fork code I g s0 pc (offset :: value :: R) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.MSTORE, .none)) (hov : R.length ≤ 1024) :
    RD fork code I g s0 (pc + ⟨1⟩) R (value.toByteArray.write 0 mem offset.toNat 32)
      (expandedWords aw offset ⟨32⟩) rdata acc (k + 1)
      (C + (expansionCost aw offset ⟨32⟩ + 3)) logs := by
  exact h.mstore (expansionCost aw offset ⟨32⟩) _ _ hdec rfl rfl rfl hov

theorem RD.log1Symbolic {code I g s0 pc offset size topic R mem aw rdata acc k C}
    (h : RD fork code I g s0 pc (offset :: size :: topic :: R) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.LOG1, .none)) (hperm : I.perm = true)
    (hov : R.length ≤ 1024) :
    ∃ k' C', RD fork code I g s0 (pc + ⟨1⟩) R mem (expandedWords aw offset size)
      rdata acc k' C' (logs.push (logEntry I #[topic] mem offset size)) := by
  refine ⟨_, _, h.log1 (expansionCost aw offset size) _ hdec hperm rfl rfl hov⟩

theorem RD.revertSymbolic {code I g s0 pc offset size R mem aw rdata acc k C}
    (h : RD fork code I g s0 pc (offset :: size :: R) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.REVERT, .none)) (hov : R.length ≤ 1024) :
    RDrev fork code g s0 := by
  exact h.rev (expansionCost aw offset size) hdec rfl hov

theorem RD.calldatacopyAny
    {code : ByteArray} {I : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc offset source len aw : UInt256} {mem rdata : ByteArray}
    {acc : AccountMap} {R : List UInt256} {k C : Nat}
    (rd : RD fork code I g s0 pc (offset :: source :: len :: R) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.CALLDATACOPY, .none)) (hov : R.length ≤ 1024) :
    RD fork code I g s0 (pc + ⟨1⟩) R (I.calldata.write source.toNat mem offset.toNat len.toNat)
      (UInt256.ofNat (MachineState.M aw.toNat offset.toNat len.toNat)) rdata acc (k + 1)
      (C + (Cₘ (UInt256.ofNat (MachineState.M aw.toNat offset.toNat len.toNat)) - Cₘ aw +
        (GasConstants.Gverylow + GasConstants.Gcopy * ((len.toNat + 31) / 32)))) logs := by
  exact RD.calldatacopy _ _ _ rd hdec (by rfl) rfl rfl hov

theorem RD.codecopyAny
    {code : ByteArray} {I : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc offset source len aw : UInt256} {mem rdata : ByteArray}
    {acc : AccountMap} {R : List UInt256} {k C : Nat}
    (rd : RD fork code I g s0 pc (offset :: source :: len :: R) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.CODECOPY, .none)) (hov : R.length ≤ 1024) :
    RD fork code I g s0 (pc + ⟨1⟩) R (code.write source.toNat mem offset.toNat len.toNat)
      (UInt256.ofNat (MachineState.M aw.toNat offset.toNat len.toNat)) rdata acc (k + 1)
      (C + (Cₘ (UInt256.ofNat (MachineState.M aw.toNat offset.toNat len.toNat)) - Cₘ aw +
        (GasConstants.Gverylow + GasConstants.Gcopy * ((len.toNat + 31) / 32)))) logs := by
  exact RD.codecopy _ _ _ rd hdec (by rfl) rfl rfl hov

theorem RD.revAny
    {code : ByteArray} {I : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc offset len aw : UInt256} {mem rdata : ByteArray}
    {acc : AccountMap} {R : List UInt256} {k C : Nat}
    (rd : RD fork code I g s0 pc (offset :: len :: R) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.REVERT, .none)) (hov : R.length ≤ 1024) :
    RDrev fork code g s0 := by
  exact RD.rev (Cₘ (UInt256.ofNat (MachineState.M aw.toNat offset.toNat len.toNat)) - Cₘ aw)
    rd hdec (by rfl) hov


theorem RD.invalidHalt {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {stk : List UInt256} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {acc : AccountMap} {k C : ℕ}
    (h : RD fork code ee g s0 pc stk mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.INVALID, .none)) : RDinvalid fork code g s0 := by
  rcases h with hoog | ⟨s, hX, hcode, hpc, _, _, hk, _, _, _, _, _, _, _⟩
  · exact Or.inl hoog
  · have hstep : Xstep fork (D_J code 0) s = .error .InvalidInstruction := by
      have hd : decode s.executionEnv.code s.machineState.pc = some (.INVALID, .none) := by
        rw [hcode, hpc]
        exact hdec
      simpa only [hcode] using Ethereum.EVM.step_invalid s hd
    have hfuel : g.toNat + 1 - k = (g.toNat + 1 - (k + 1)) + 1 := by omega
    exact Or.inr (hX.trans (by
      rw [hfuel]
      exact Ethereum.EVM.Xstep_X_X_except _ s _ _ hstep))

theorem RD.mstoreWord
    {code : ByteArray} {I : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc offset value aw : UInt256} {mem rdata : ByteArray}
    {acc : AccountMap} {R : List UInt256} {k C : Nat}
    (rd : RD fork code I g s0 pc (offset :: value :: R) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.MSTORE, .none)) (hov : R.length ≤ 1024) :
    RD fork code I g s0 (pc + ⟨1⟩) R (value.toByteArray.write 0 mem offset.toNat 32)
      (memoryWordActiveWords aw offset) rdata acc (k + 1)
      (C + (Cₘ (memoryWordActiveWords aw offset) - Cₘ aw + 3)) logs := by
  exact RD.mstore _ _ _ rd hdec
    (by rfl) rfl rfl hov

theorem RD.mloadWord
    {code : ByteArray} {I : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc offset aw value : UInt256} {mem rdata : ByteArray}
    {acc : AccountMap} {R : List UInt256} {k C : Nat}
    (rd : RD fork code I g s0 pc (offset :: R) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.MLOAD, .none))
    (hvalue : memoryWordLoad mem offset = value) (hov : R.length + 1 ≤ 1024) :
    RD fork code I g s0 (pc + ⟨1⟩) (value :: R) mem (memoryWordActiveWords aw offset) rdata acc
      (k + 1) (C + (Cₘ (memoryWordActiveWords aw offset) - Cₘ aw + 3)) logs := by
  exact RD.mload _ _ _ rd hdec rfl hvalue rfl hov

theorem RD.invalidError {code : ByteArray} {ee : ExecutionEnv} {g : Sat256}
    {s0 : State} {pc : UInt256} {stk : List UInt256} {mem : ByteArray}
    {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    (h : RD fork code ee g s0 pc stk mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.INVALID, .none)) :
    X fork (g.toNat + 1) (D_J code 0) s0 = .error .OutOfGass ∨
      X fork (g.toNat + 1) (D_J code 0) s0 = .error .InvalidInstruction := by
  rcases RD.conclude h with hoog | ⟨k', C', s', hX, hcode, hpc, _hstk, _hgas, hk, hC,
    _hmem, _haw, _hrdata, _hacc⟩
  · exact Or.inl hoog
  · have hdec' : decode s'.executionEnv.code s'.machineState.pc = some (.INVALID, .none) := by
      rw [hcode, hpc]
      exact hdec
    have hstep : Xstep fork (D_J code 0) s' = .error .InvalidInstruction := by
      have hstep' := Ethereum.EVM.step_invalid (fork := fork) s' hdec'
      simpa [hcode] using hstep'
    have hfuel : g.toNat + 1 - k' = (g.toNat + 1 - (k' + 1)) + 1 := by
      omega
    exact Or.inr (by
      rw [hX, hfuel]
      exact Ethereum.EVM.Xstep_X_X_except _ s' _ _ hstep)

theorem RD.log2Symbolic {code I g s0 pc offset size topic1 topic2 R mem aw rdata acc k C}
    (h : RD fork code I g s0 pc (offset :: size :: topic1 :: topic2 :: R) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.LOG2, .none)) (hperm : I.perm = true)
    (hov : R.length ≤ 1024) :
    ∃ k' C', RD fork code I g s0 (pc + ⟨1⟩) R mem (expandedWords aw offset size) rdata acc k' C'
      (logs.push (logEntry I #[topic1, topic2] mem offset size)) := by
  unfold RD at h
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata,
    hacc, hee, hworld⟩
  · exact ⟨k, C, Or.inl hoog⟩
  · have hmc : memoryExpansionCost s .LOG2 = expansionCost aw offset size := by
      simp only [memoryExpansionCost, memoryExpansionCost.μᵢ', haw, hstk]
      rfl
    have hp : s.executionEnv.perm = true := by rw [hee]; exact hperm
    have st := log2_xstep (fork := fork) hcode hpc hdec hp hstk hov
    rw [hmc] at st
    let cost := expansionCost aw offset size +
      (GasConstants.Glog + GasConstants.Glogdata * size.toNat + 2 * GasConstants.Glogtopic)
    by_cases gg : g.toNat < C + cost
    · exact ⟨k, C, Or.inl (hX.trans (stepOOG hgas st hk hC gg))⟩
    · refine ⟨k + 1, C + cost, Or.inr ⟨stLog2 s offset size topic1 topic2 R,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), hcode, ?_, rfl, ?_, ?_,
        Nat.not_lt.mp gg, hmem, ?_, hrdata, hacc, hee, hworld.1, ?_⟩⟩
      · simp only [stLog2]; rw [hpc]
      · simp only [stLog2, hmc, cost]
        rw [hgas, Sat256.subNat_sub_add_of_sub_sub, Sat256.subNat_sub_add_of_sub_sub]
      · have hlog : 1 ≤ GasConstants.Glog := by decide
        dsimp only [cost]
        omega
      · simp only [stLog2, expandedWords, haw]
      · simp only [stLog2, logEntry, hworld.2, hee, hmem]

theorem RD.log2OfCost {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    {a b c d : UInt256} {t : List UInt256} (mcost : ℕ) (awout : UInt256)
    (h : RD fork code ee g s0 pc (a :: b :: c :: d :: t) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.LOG2, .none)) (hperm : ee.perm = true)
    (hmc : Cₘ (M aw a b) - Cₘ aw = mcost)
    (hawout : UInt256.ofNat (MachineState.M aw.toNat a.toNat b.toNat) = awout)
    (hov : t.length ≤ 1024) :
    RD fork code ee g s0 (pc + ⟨1⟩) t mem awout rdata acc (k + 1)
      (C + (mcost + (GasConstants.Glog + GasConstants.Glogdata * b.toNat
        + 2 * GasConstants.Glogtopic))) (logs.push (logEntry ee #[c, d] mem a b)) := by
  unfold RD at h ⊢
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata,
      hacc, hee, hworld⟩
  · exact Or.inl hoog
  · have hmcS : memoryExpansionCost s .LOG2 = mcost := by
      simpa only [memoryExpansionCost, memoryExpansionCost.μᵢ', haw, hstk,
        List.getElem!_cons_zero, List.getElem!_cons_succ, M] using hmc
    have hperms : s.executionEnv.perm = true := by
      rw [hee]
      exact hperm
    have st := log2_xstep (fork := fork) hcode hpc hdec hperms hstk hov
    rw [hmcS] at st
    by_cases gg : g.toNat < C + (mcost
        + (GasConstants.Glog + GasConstants.Glogdata * b.toNat + 2 * GasConstants.Glogtopic))
    · exact Or.inl (hX.trans (stepOOG hgas st hk hC (by omega)))
    · refine Or.inr ⟨stLog2 s a b c d t,
        hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_,
          (by have : 1 ≤ GasConstants.Glog := (by decide); omega), by omega,
          ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stLog2]
        exact hcode
      · simp only [stLog2]
        rw [hpc]
      · simp only [stLog2]
      · simp only [stLog2, hmcS]
        rw [hgas, Sat256.subNat_sub_add_of_sub_sub, Sat256.subNat_sub_add_of_sub_sub]
      · simp only [stLog2]
        exact hmem
      · simp only [stLog2]
        rw [haw, hawout]
      · simp only [stLog2]
        exact hrdata
      · simp only [stLog2]
        exact hacc
      · simp only [stLog2]
        exact hee
      · refine ⟨hworld.1, ?_⟩
        simp only [stLog2, logEntry, hworld.2, hee, hmem]

theorem RD.returndatacopySymbolic {code I g s0 pc dest src size R mem aw rdata acc k C}
    (h : RD fork code I g s0 pc (dest :: src :: size :: R) mem aw rdata acc k C logs)
    (hdec : decode code pc = some (.RETURNDATACOPY, .none))
    (hguard : src.toNat + size.toNat ≤ rdata.size) (hov : R.length ≤ 1024) :
    ∃ k' C', RD fork code I g s0 (pc + ⟨1⟩) R
      (rdata.write src.toNat mem dest.toNat size.toNat) (expandedWords aw dest size)
      rdata acc k' C' logs := by
  exact ⟨_, _, h.returndatacopy (expansionCost aw dest size) _ _ hdec hguard rfl rfl rfl hov⟩

/-- **Ξ-level corollary** of `RD.invalidError` for a top-level run (`s0 = initState …`,
    `code = I.code`, `g : Sat256`): the transaction either runs out of gas or aborts with
    `.error .InvalidInstruction`. The right disjunct is exactly the EVM-side argument
    `execResultsEquiv.invalidHalt` / `ctorResultEquiv.invalidHalt` consumes; the left feeds the
    `outOfGas` case. -/
theorem RD.reachInvalidHaltXi {σ σ₀ A I} {g : Sat256}
    {ee : ExecutionEnv} {pc : UInt256} {stk : List UInt256} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {acc : AccountMap} {k C : ℕ}
    (h : RD fork I.code ee g (Reasoning.Theory.initState σ σ₀ g A I) pc stk mem aw rdata acc k C logs)
    (hdec : decode I.code pc = some (.INVALID, .none)) :
    Ξ fork σ σ₀ g.toUInt256 A I = .error .OutOfGass
    ∨ Ξ fork σ σ₀ g.toUInt256 A I = .error .InvalidInstruction := by
  rcases RD.invalidError h hdec with hoog | hinv
  · exact Or.inl (Xi_error_of_X (g := g.toUInt256)
      (by simpa [Reasoning.Theory.initState, Sat256.ofUInt256, Sat256.toUInt256] using hoog))
  · exact Or.inr (Xi_error_of_X (g := g.toUInt256)
      (by simpa [Reasoning.Theory.initState, Sat256.ofUInt256, Sat256.toUInt256] using hinv))

/-- `PUSH8` reach combinator (via the width-generic `pushConst`); `bite` pushes `WAD` (`0xde0b…`)
with `PUSH8`. -/
theorem RD.push8 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {stk : List UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {acc : AccountMap} {k C : ℕ}
    (h : RD fork code ee g s0 pc stk mem aw rdata acc k C logs) (argv : UInt256)
    (hdec : decode code pc = some (.Push .PUSH8, some (argv, 8)))
    (hov : stk.length + 1 ≤ 1024) :
    RD fork code ee g s0 (pc + UInt256.ofNat 9) (argv :: stk) mem aw rdata acc (k + 1) (C + 3) logs :=
  h.pushConst argv (by decide) hdec hov

/-- Local wrapper for `RD.sload` that preserves the consumed-cost lower bound. -/
theorem RD.sloadMono {code : ByteArray} {ee : ExecutionEnv} {g : Sat256} {s0 : State}
    {pc : UInt256} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray}
    {σ : AccountMap} {k C : ℕ}
    {a : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (a :: t) mem aw rdata σ k C logs)
    (hdec : decode code pc = some (.SLOAD, .none)) (hov : t.length + 1 ≤ 1024) :
    ∃ k' C',
      C ≤ C' ∧
        RD fork code ee g s0 (pc + ⟨1⟩)
          ((σ.get? ee.codeOwner |>.option ⟨0⟩ (fun ac => ac.storage.getD a ⟨0⟩)) :: t)
          mem aw rdata σ k' C' logs := by
  unfold RD at h
  rcases h with hoog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, hrdata,
      hacc, hee, hworld⟩
  · exact ⟨k, C, le_rfl, Or.inl hoog⟩
  · have st := sload_xstep (fork := fork) hcode hpc hdec hstk hov
    have hσ : s.accountMap = σ := hacc
    have hco : s.executionEnv.codeOwner = ee.codeOwner := by rw [hee]
    by_cases gg : g.toNat < C + Csload (a :: t) s.substate s.executionEnv
    · exact ⟨k, C, le_rfl, Or.inl (hX.trans (stepOOG hgas st hk hC gg))⟩
    · refine ⟨k + 1, C + Csload (a :: t) s.substate s.executionEnv, ?_, Or.inr ?_⟩
      · omega
      · refine ⟨stSload s a t,
          hX.trans (stepContinue hgas st hk (Nat.not_lt.mp gg)), ?_, ?_, ?_, ?_,
          ?_, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [stSload]; exact hcode
        · simp only [stSload]; rw [hpc]
        · simp only [stSload]; rw [hσ, hco]
        · simp only [stSload]; rw [hgas, Sat256.subNat_sub_add_of_sub_sub]
        · have : 1 ≤ Csload (a :: t) s.substate s.executionEnv := by
            unfold Csload
            split <;> decide
          omega
        · simp only [stSload]; exact hmem
        · simp only [stSload]; exact haw
        · simp only [stSload]; exact hrdata
        · simp only [stSload]; rw [hσ]
        · simp only [stSload]; exact hee
        · simp only [stSload]; exact hworld

theorem RD.selectorSplitNotTakenPush2 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256}
    {s0 : State} {pc next selWord pivot tgt : UInt256} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {acc : AccountMap}
    {k C : ℕ} {rest : List UInt256}
    (h : RD fork code ee g s0 pc (selWord :: rest) mem aw rdata acc k C logs)
    (hdup : decode code pc = some (.DUP1, .none))
    (hpush4 : decode code (selArmPush4Pc pc) = some (.Push .PUSH4, some (pivot, 4)))
    (hgt : decode code (selArmEqPc pc) = some (.GT, .none))
    (hop : Operation.POp.PUSH2 ≠ .PUSH0)
    (hpushT : decode code (selArmPushTgtPc pc) = some (.Push .PUSH2, some (tgt, 2)))
    (hjumpi : decode code (selArmJumpiPc pc 2) = some (.JUMPI, .none))
    (hb : UInt256.gt pivot selWord = ⟨0⟩) (hnext : selArmNextPc pc 2 = next)
    (hov : rest.length + 3 ≤ 1024) :
    RD fork code ee g s0 next (selWord :: rest) mem aw rdata acc (k + 5) (C + 22) logs := by
  rw [← hnext]
  exact h.selectorSplitNotTaken hdup hpush4 hgt hop hpushT hjumpi hb hov

theorem RD.selectorSplitTakenPush2 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256}
    {s0 : State} {pc selWord pivot tgt : UInt256} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {acc : AccountMap}
    {k C : ℕ} {rest : List UInt256}
    (h : RD fork code ee g s0 pc (selWord :: rest) mem aw rdata acc k C logs)
    (hdup : decode code pc = some (.DUP1, .none))
    (hpush4 : decode code (selArmPush4Pc pc) = some (.Push .PUSH4, some (pivot, 4)))
    (hgt : decode code (selArmEqPc pc) = some (.GT, .none))
    (hop : Operation.POp.PUSH2 ≠ .PUSH0)
    (hpushT : decode code (selArmPushTgtPc pc) = some (.Push .PUSH2, some (tgt, 2)))
    (hjumpi : decode code (selArmJumpiPc pc 2) = some (.JUMPI, .none))
    (hb : UInt256.gt pivot selWord ≠ ⟨0⟩) (hjd : (D_J code 0).contains tgt = true)
    (hov : rest.length + 3 ≤ 1024) :
    RD fork code ee g s0 tgt (selWord :: rest) mem aw rdata acc (k + 5) (C + 22) logs :=
  h.selectorSplitTaken hdup hpush4 hgt hop hpushT hjumpi hb hjd hov

theorem RD.selectorArmNotTakenPush2 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256}
    {s0 : State} {pc next selWord sel tgt : UInt256} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {acc : AccountMap}
    {k C : ℕ} {rest : List UInt256}
    (h : RD fork code ee g s0 pc (selWord :: rest) mem aw rdata acc k C logs)
    (hdup : decode code pc = some (.DUP1, .none))
    (hpush4 : decode code (selArmPush4Pc pc) = some (.Push .PUSH4, some (sel, 4)))
    (heq : decode code (selArmEqPc pc) = some (.EQ, .none))
    (hop : Operation.POp.PUSH2 ≠ .PUSH0)
    (hpushT : decode code (selArmPushTgtPc pc) = some (.Push .PUSH2, some (tgt, 2)))
    (hjumpi : decode code (selArmJumpiPc pc 2) = some (.JUMPI, .none))
    (hb : UInt256.eq sel selWord = ⟨0⟩) (hnext : selArmNextPc pc 2 = next)
    (hov : rest.length + 3 ≤ 1024) :
    RD fork code ee g s0 next (selWord :: rest) mem aw rdata acc (k + 5) (C + 22) logs := by
  rw [← hnext]
  exact h.selectorArmNotTaken hdup hpush4 heq hop hpushT hjumpi hb hov

theorem RD.selectorArmTakenPush2 {code : ByteArray} {ee : ExecutionEnv} {g : Sat256}
    {s0 : State} {pc selWord sel tgt : UInt256} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {acc : AccountMap}
    {k C : ℕ} {rest : List UInt256}
    (h : RD fork code ee g s0 pc (selWord :: rest) mem aw rdata acc k C logs)
    (hdup : decode code pc = some (.DUP1, .none))
    (hpush4 : decode code (selArmPush4Pc pc) = some (.Push .PUSH4, some (sel, 4)))
    (heq : decode code (selArmEqPc pc) = some (.EQ, .none))
    (hop : Operation.POp.PUSH2 ≠ .PUSH0)
    (hpushT : decode code (selArmPushTgtPc pc) = some (.Push .PUSH2, some (tgt, 2)))
    (hjumpi : decode code (selArmJumpiPc pc 2) = some (.JUMPI, .none))
    (hb : UInt256.eq sel selWord ≠ ⟨0⟩) (hjd : (D_J code 0).contains tgt = true)
    (hov : rest.length + 3 ≤ 1024) :
    RD fork code ee g s0 tgt (selWord :: rest) mem aw rdata acc (k + 5) (C + 22) logs :=
  h.selectorArmTaken hdup hpush4 heq hop hpushT hjumpi hb hjd hov

end Reasoning.Reach

/-! ## Memory gas and final account maps -/

namespace Reasoning.Theory

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option autoImplicit false
set_option maxRecDepth 2000000
set_option maxHeartbeats 2000000

theorem mstoreCost_eq_machineState_M {aw off : UInt256} :
    Cₘ (M aw off ⟨32⟩) - Cₘ aw =
      Cₘ (UInt256.ofNat (MachineState.M aw.toNat off.toNat 32)) - Cₘ aw := by
  rfl

/-- `REVERT` memory-expansion cost is `0` when the reverted region `[off, off+len)` is already within
    active-words (`M aw off len = aw`). Mirrors `mloadCost0`/`memoryCost_zero_of_M_eq'`. -/
theorem memoryCost_zero_of_M_eq {aw off len : UInt256}
    (hM : UInt256.ofNat (MachineState.M aw.toNat off.toNat len.toNat) = aw) :
    Cₘ (M aw off len) - Cₘ aw = 0 := by
  simp [M, hM]

theorem memoryCost_zero_of_M_eq' {aw off sz : UInt256}
    (hM : UInt256.ofNat (MachineState.M aw.toNat off.toNat sz.toNat) = aw) :
    Cₘ (M aw off sz) - Cₘ aw = 0 := by
  simp [M, hM]

theorem mloadCost0 {aw off : UInt256}
    (hM : UInt256.ofNat (MachineState.M aw.toNat off.toNat 32) = aw) :
    Cₘ (M aw off ⟨32⟩) - Cₘ aw = 0 := by
  exact memoryExpansionCost_zero_of_aw_stable hM

theorem mloadCostZero {aw off : UInt256}
    (hawOff : UInt256.ofNat (MachineState.M aw.toNat off.toNat 32) = aw) :
    Cₘ (M aw off ⟨32⟩) - Cₘ aw = 0 :=
  memoryExpansionCost_zero_of_aw_stable hawOff

/-- Lift a return trace whose final account map may differ from the initial map to `Ξ`. -/
theorem RDretXiResultAccountMap {σ σ₀ A I} {g : Sat256} {code o : ByteArray}
    {acc : AccountMap} (hcode : I.code = code)
    (h : RDret fork code g (initState σ σ₀ g A I) acc o logs) :
    Ξ fork σ σ₀ g.toUInt256 A I = .error .OutOfGass ∨
      ∃ (g' : UInt256) (A' : Substate),
        Ξ fork σ σ₀ g.toUInt256 A I = .ok (.success (acc, g', A') o) ∧ A'.logSeries = logs := by
  rcases h with hOOG | ⟨s, hX, hacc, hlogs⟩
  · exact Or.inl (Xi_error_of_X (g := g.toUInt256) (by
      rw [← hcode] at hOOG
      simpa [initState, Sat256.ofUInt256, Sat256.toUInt256] using hOOG))
  · have hxi := Xi_success_of_X (g := g.toUInt256) (by
      rw [← hcode] at hX
      simpa [initState, Sat256.ofUInt256, Sat256.toUInt256] using hX)
    rw [hacc] at hxi
    exact Or.inr ⟨_, _, hxi, hlogs⟩

theorem RDretXiResultAccountMapReordered {σ σ' σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv}
    {g : Sat256} {code o : ByteArray}
    (hcode : I.code = code)
    (h : RDret fork code g (initState σ σ₀ g A I) σ' o logs) :
    Ξ fork σ σ₀ g.toUInt256 A I = .error .OutOfGass
    ∨ ∃ (g' : UInt256) (A' : Substate),
        Ξ fork σ σ₀ g.toUInt256 A I =
          .ok (.success (σ', g', A') o) ∧ A'.logSeries = logs := by
  rcases h with hoog | ⟨s, hX, hacc, hlogs⟩
  · exact Or.inl (Xi_error_of_X (g := g.toUInt256) (by
      rw [← hcode] at hoog
      simpa [initState, Sat256.ofUInt256, Sat256.toUInt256] using hoog))
  · have hσ : s.accountMap = σ' := hacc
    have hxi := Xi_success_of_X (g := g.toUInt256) (by
      rw [← hcode] at hX
      simpa [initState, Sat256.ofUInt256, Sat256.toUInt256] using hX)
    rw [hσ] at hxi
    exact Or.inr ⟨_, _, hxi, hlogs⟩

end Reasoning.Theory
