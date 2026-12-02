import Stele.Semantics
import Reasoning.SteleBody

/-!
# Blocks that run to their end

Two facts used to take a Stele body apart at a chosen statement:

* `execBlock_append_inv`: a run of `s₁ ++ s₂` is a run of `s₁` that falls through, followed by a
  run of `s₂`, or a run of `s₁` that ends the block;
* `ExecBlock.falls`: a block without `return`, `break`, `continue` and loops (`StraightBlock`)
  falls through, reverts, or halts in static mode.  It never ends with a state in any other way.
  The bodies of the internal functions it calls may be anything: an internal call falls through
  when its callee returns.
-/

namespace CallDepth

open Stele Reasoning.Theory

variable {fork : Ethereum.Fork}

/-- A run of `s₁ ++ s₂`: `s₁` falls through and `s₂` runs from there, or `s₁` ends the block. -/
theorem execBlock_append_inv {cfg : Config} {s₂ : List Stmt} :
    ∀ {s₁ : List Stmt} {f : Frame} {e : EVM.State} {r : ExecResult},
      ExecBlock fork cfg f e (s₁ ++ s₂) r →
      (∃ f₁ e₁, ExecBlock fork cfg f e s₁ (.ok f₁ e₁) ∧ ExecBlock fork cfg f₁ e₁ s₂ r) ∨
        (ExecBlock fork cfg f e s₁ r ∧ ∀ f' e', r ≠ .ok f' e') := by
  intro s₁
  induction s₁ with
  | nil => intro f e r h; exact Or.inl ⟨f, e, ExecBlock.nil, h⟩
  | cons stmt rest ih =>
    intro f e r h
    cases h with
    | consNormal hst hrest =>
      rcases ih hrest with ⟨f₁, e₁, h₁, h₂⟩ | ⟨h₁, hterm⟩
      · exact Or.inl ⟨f₁, e₁, ExecBlock.consNormal hst h₁, h₂⟩
      · exact Or.inr ⟨ExecBlock.consNormal hst h₁, hterm⟩
    | consReturn hst => exact Or.inr ⟨ExecBlock.consReturn hst, fun _ _ h => by cases h⟩
    | consRevert hst => exact Or.inr ⟨ExecBlock.consRevert hst, fun _ _ h => by cases h⟩
    | consBreak hst => exact Or.inr ⟨ExecBlock.consBreak hst, fun _ _ h => by cases h⟩
    | consContinue hst => exact Or.inr ⟨ExecBlock.consContinue hst, fun _ _ h => by cases h⟩
    | consStatic hst => exact Or.inr ⟨ExecBlock.consStatic hst, fun _ _ h => by cases h⟩

mutual

/-- Statements that cannot end a block with a state: no `return`, `break`, `continue`, no loop. -/
inductive Straight : Stmt → Prop where
  | letDecl {name ty expr} : Straight (.letDecl name ty expr)
  | letGas {name} : Straight (.letGas name)
  | assign {origin slot expr} : Straight (.assign origin slot expr)
  | require {cond} : Straight (.require cond)
  | ite {cond thenB elseB} : StraightBlock thenB → StraightBlock elseB →
      Straight (.ite cond thenB elseB)
  | internalCall {name args retVar} : Straight (.internalCall name args retVar)
  | externalCall {receiver name eth args retVar perm} :
      Straight (.externalCall receiver name eth args retVar perm)
  | lowLevelCall {receiver eth cdata okVar dataVar perm} :
      Straight (.lowLevelCall receiver eth cdata okVar dataVar perm)
  | checkedCall {receiver name eth args retVar onSuccess errVar onFail perm} :
      StraightBlock onSuccess → StraightBlock onFail →
      Straight (.checkedCall receiver name eth args retVar onSuccess errVar onFail perm)
  | emit {name args} : Straight (.emit name args)

/-- `Straight` for every statement of a block. -/
inductive StraightBlock : List Stmt → Prop where
  | nil : StraightBlock []
  | cons {stmt stmts} : Straight stmt → StraightBlock stmts → StraightBlock (stmt :: stmts)

end

theorem StraightBlock.append {s₁ s₂ : List Stmt} (h₁ : StraightBlock s₁) (h₂ : StraightBlock s₂) :
    StraightBlock (s₁ ++ s₂) := by
  induction s₁ with
  | nil => exact h₂
  | cons s ss ih =>
    cases h₁ with
    | cons hs hss => exact .cons hs (ih hss)

/-- The result falls through, reverts, or halts in static mode. -/
def Falls (r : ExecResult) : Prop :=
  (∃ f e, r = .ok f e) ∨ r = .reverted ∨ r = .staticViolation

/-- A result that falls through and carries a state is `.ok`. -/
theorem Falls.ok_of_state {r : ExecResult} (h : Falls r) {evm : EVM.State}
    (hr : resultState? r = some evm) : ∃ f, r = .ok f evm := by
  rcases h with ⟨f, e, rfl⟩ | rfl | rfl
  · simp only [resultState?_ok, Option.some.injEq] at hr
    subst hr
    exact ⟨f, rfl⟩
  · simp at hr
  · simp at hr

/-- **A straight statement falls through, reverts, or halts in static mode.** -/
theorem ExecStmt.falls {cfg : Config} {stele : Frame} {evm : EVM.State} {stmt : Stmt}
    {r : ExecResult} (h : ExecStmt fork cfg stele evm stmt r) : Straight stmt → Falls r := by
  induction h using ExecStmt.rec
    (motive_2 := fun _ _ _ _ _ _ _ => True)
    (motive_3 := fun _ _ body r _ => StraightBlock body → Falls r)
    (motive_4 := fun _ _ _ _ _ => True)
  -- statement forms that `Straight` does not cover
  all_goals try (intro hs; cases hs; done)
  -- loops and function bodies
  all_goals try exact True.intro
  -- results that are literally `.ok`, `.reverted` or `.staticViolation`
  all_goals try
    (intros
     first
      | exact Or.inl ⟨_, _, rfl⟩
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr rfl))
  case iteTrue =>
    intros; rename_i ih hs
    cases hs with
    | ite hthen helse => exact ih hthen
  case iteFalse =>
    intros; rename_i ih hs
    cases hs with
    | ite hthen helse => exact ih helse
  case checkedCallSuccess =>
    intros; rename_i ih hs
    cases hs with
    | checkedCall hsucc hfail => exact ih hsucc
  case checkedCallFail =>
    intros; rename_i ih hs
    cases hs with
    | checkedCall hsucc hfail => exact ih hfail
  case consNormal =>
    rename_i ihs ihb hs
    cases hs with
    | cons h₁ h₂ => exact ihb h₂
  case consReturn =>
    rename_i ih hs
    cases hs with
    | cons h₁ h₂ => exact ih h₁
  case consBreak =>
    rename_i ih hs
    cases hs with
    | cons h₁ h₂ => exact ih h₁
  case consContinue =>
    rename_i ih hs
    cases hs with
    | cons h₁ h₂ => exact ih h₁

/-- **A straight block falls through, reverts, or halts in static mode.** -/
theorem ExecBlock.falls {cfg : Config} {stele : Frame} {evm : EVM.State} {body : List Stmt}
    {r : ExecResult} (h : ExecBlock fork cfg stele evm body r) (hs : StraightBlock body) :
    Falls r :=
  ExecStmt.falls
    (ExecStmt.iteTrue (condExpr := .boolLit true) (elseB := []) (by rw [evalExpr?]; rfl) h)
    (.ite hs .nil)

/-! ## Blocks that end with a state

A block that ends with a state did not revert at its first statement.  The lemmas below take the
first statement of such a block apart; `evm'` is the state the block ends with. -/

section State

variable {cfg : Config} {stele : Frame} {evm evm' : EVM.State} {rest : List Stmt}
  {r : ExecResult}

theorem execBlock_nil_state (h : ExecBlock fork cfg stele evm [] r) : r = .ok stele evm := by
  cases h
  rfl

theorem execBlock_require_cons_state {c : Expr}
    (h : ExecBlock fork cfg stele evm (.require c :: rest) r)
    (hr : resultState? r = some evm') :
    evalExpr? cfg stele evm c = .ok (.bool true) ∧ ExecBlock fork cfg stele evm rest r := by
  rcases execBlock_require_cons h with rfl | h
  · simp at hr
  · exact h

theorem execBlock_letDecl_cons_state {name : Ident} {ty : Option ABI.ABIType} {e : Expr}
    (h : ExecBlock fork cfg stele evm (.letDecl name ty e :: rest) r)
    (hr : resultState? r = some evm') :
    ∃ v, evalExpr? cfg stele evm e = .ok v ∧
      ExecBlock fork cfg { stele with locals := stele.locals.insert name v } evm rest r := by
  rcases execBlock_letDecl_cons h with rfl | h
  · simp at hr
  · exact h

theorem execBlock_assign_cons_state {origin : VarOrigin} {ref : StorageRef} {e : Expr}
    (h : ExecBlock fork cfg stele evm (.assign origin ref e :: rest) r)
    (hr : resultState? r = some evm') :
    ∃ v stele' evm₁, evalExpr? cfg stele evm e = .ok v ∧
      assignStorageRef? cfg stele evm origin ref v = .ok (stele', evm₁) ∧
      ExecBlock fork cfg stele' evm₁ rest r := by
  rcases execBlock_assign_cons h with rfl | rfl | h
  · simp at hr
  · simp at hr
  · exact h

theorem execBlock_ite_cons_state {c : Expr} {t e : List Stmt}
    (ht : StraightBlock t) (he : StraightBlock e)
    (h : ExecBlock fork cfg stele evm (.ite c t e :: rest) r)
    (hr : resultState? r = some evm') :
    (evalExpr? cfg stele evm c = .ok (.bool true) ∧
        ∃ f₁ e₁, ExecBlock fork cfg stele evm t (.ok f₁ e₁) ∧ ExecBlock fork cfg f₁ e₁ rest r) ∨
      (evalExpr? cfg stele evm c = .ok (.bool false) ∧
        ∃ f₁ e₁, ExecBlock fork cfg stele evm e (.ok f₁ e₁) ∧ ExecBlock fork cfg f₁ e₁ rest r) := by
  have hfalls : ∀ {r' : ExecResult}, ExecStmt fork cfg stele evm (.ite c t e) r' → Falls r' :=
    fun h' => ExecStmt.falls h' (.ite ht he)
  cases h with
  | consNormal hst hrest =>
    cases hst with
    | iteTrue hc hb => exact Or.inl ⟨hc, _, _, hb, hrest⟩
    | iteFalse hc hb => exact Or.inr ⟨hc, _, _, hb, hrest⟩
  | consReturn hst => rcases hfalls hst with ⟨f, e, h⟩ | h | h <;> cases h
  | consRevert hst => simp at hr
  | consBreak hst => rcases hfalls hst with ⟨f, e, h⟩ | h | h <;> cases h
  | consContinue hst => rcases hfalls hst with ⟨f, e, h⟩ | h | h <;> cases h
  | consStatic hst => simp at hr

theorem execBlock_internalCall_cons_state {name : Ident} {args : List Expr} {retVar : Ident}
    (h : ExecBlock fork cfg stele evm (.internalCall name args retVar :: rest) r)
    (hr : resultState? r = some evm') :
    ∃ argVals callee locals calleeStele calleeEvm value,
      evalExprs? cfg stele evm args = .ok argVals ∧
      lookupCallable? stele.contract name = some callee ∧
      bindParams? callee.params argVals = some locals ∧
      ExecFuncBody fork cfg { stele with locals := locals } evm callee.body
        (.returned calleeStele calleeEvm value) ∧
      ExecBlock fork cfg (resumeAfterInternalCall stele retVar value) calleeEvm rest r := by
  cases h with
  | consNormal hst hrest =>
    cases hst with
    | internalCallReturn hargs hlook hbind hbody =>
      exact ⟨_, _, _, _, _, _, hargs, hlook, hbind, hbody, hrest⟩
  | consReturn hst => cases hst
  | consRevert hst => simp at hr
  | consBreak hst => cases hst
  | consContinue hst => cases hst
  | consStatic hst => simp at hr

theorem execBlock_lowLevelCall_cons_state {receiver eth cdata : Expr} {okVar dataVar : Ident}
    {perm : Bool}
    (h : ExecBlock fork cfg stele evm
      (.lowLevelCall receiver eth cdata okVar dataVar perm :: rest) r)
    (hr : resultState? r = some evm') :
    ∃ target sendVal calldata z evm₁ out,
      evalExpr? cfg stele evm receiver = .ok (.address target) ∧
      evalExpr? cfg stele evm eth = .ok (.int sendVal) ∧
      evalExpr? cfg stele evm cdata = .ok (.bytes calldata) ∧
      callViaEVM fork evm (EVM.address target) sendVal calldata (z, evm₁, out) perm ∧
      ExecBlock fork cfg
        { stele with
          locals := (stele.locals.insert okVar (.bool z)).insert dataVar (.bytes out) }
        evm₁ rest r := by
  cases h with
  | consNormal hst hrest =>
    cases hst with
    | lowLevelCallSuccess _ hrec heth hdata hcall =>
      exact ⟨_, _, _, true, _, _, hrec, heth, hdata, hcall, hrest⟩
    | lowLevelCallFailure _ hrec heth hdata hcall =>
      exact ⟨_, _, _, false, _, _, hrec, heth, hdata, hcall, hrest⟩
  | consReturn hst => cases hst
  | consRevert hst => simp at hr
  | consBreak hst => cases hst
  | consContinue hst => cases hst
  | consStatic hst => simp at hr

theorem execBlock_externalCall_cons_state {receiver : Expr} {name : Ident} {eth : Expr}
    {args : List Expr} {retVar : Ident} {perm : Bool}
    (h : ExecBlock fork cfg stele evm
      (.externalCall receiver name eth args retVar perm :: rest) r)
    (hr : resultState? r = some evm') :
    ∃ target sendVal argVals evm₁ out value,
      evalExpr? cfg stele evm receiver = .ok (.address target) ∧
      evalExpr? cfg stele evm eth = .ok (.int sendVal) ∧
      evalExprs? cfg stele evm args = .ok argVals ∧
      typedCallViaEVM fork cfg evm (EVM.address target) name sendVal argVals (true, evm₁, out)
        perm ∧
      cfg.externalABI.decode? name out = some value ∧
      ExecBlock fork cfg
        { stele with locals := stele.locals.insert retVar (collapseReturns value) } evm₁ rest
        r := by
  cases h with
  | consNormal hst hrest =>
    cases hst with
    | externalCallSuccess _ hrec heth hargs hcall hdec =>
      exact ⟨_, _, _, _, _, _, hrec, heth, hargs, hcall, hdec, hrest⟩
  | consReturn hst => cases hst
  | consRevert hst => simp at hr
  | consBreak hst => cases hst
  | consContinue hst => cases hst
  | consStatic hst => simp at hr

theorem execBlock_checkedCall_cons_state {receiver : Expr} {name : Ident} {eth : Expr}
    {args : List Expr} {retVar errVar : Ident} {onSuccess onFail : List Stmt} {perm : Bool}
    (hs : StraightBlock onSuccess) (hf : StraightBlock onFail)
    (h : ExecBlock fork cfg stele evm
      (.checkedCall receiver name eth args retVar onSuccess errVar onFail perm :: rest) r)
    (hr : resultState? r = some evm') :
    ∃ target sendVal argVals,
      evalExpr? cfg stele evm receiver = .ok (.address target) ∧
      evalExpr? cfg stele evm eth = .ok (.int sendVal) ∧
      evalExprs? cfg stele evm args = .ok argVals ∧
      ((∃ evm₁ out value f₁ e₁,
          typedCallViaEVM fork cfg evm (EVM.address target) name sendVal argVals
            (true, evm₁, out) perm ∧
          cfg.externalABI.decode? name out = some value ∧
          ExecBlock fork cfg
            { stele with locals := stele.locals.insert retVar (collapseReturns value) } evm₁
            onSuccess (.ok f₁ e₁) ∧
          ExecBlock fork cfg f₁ e₁ rest r) ∨
        (∃ evm₁ out f₁ e₁,
          typedCallViaEVM fork cfg evm (EVM.address target) name sendVal argVals
            (false, evm₁, out) perm ∧
          ExecBlock fork cfg { stele with locals := stele.locals.insert errVar (.bytes out) }
            evm₁ onFail (.ok f₁ e₁) ∧
          ExecBlock fork cfg f₁ e₁ rest r)) := by
  have hfalls : ∀ {r' : ExecResult},
      ExecStmt fork cfg stele evm
        (.checkedCall receiver name eth args retVar onSuccess errVar onFail perm) r' →
      Falls r' := fun h' => ExecStmt.falls h' (.checkedCall hs hf)
  cases h with
  | consNormal hst hrest =>
    cases hst with
    | checkedCallSuccess _ hrec heth hargs hcall hdec hb =>
      exact ⟨_, _, _, hrec, heth, hargs, Or.inl ⟨_, _, _, _, _, hcall, hdec, hb, hrest⟩⟩
    | checkedCallFail _ hrec heth hargs hcall hb =>
      exact ⟨_, _, _, hrec, heth, hargs, Or.inr ⟨_, _, _, _, hcall, hb, hrest⟩⟩
  | consReturn hst => rcases hfalls hst with ⟨f, e, h⟩ | h | h <;> cases h
  | consRevert hst => simp at hr
  | consBreak hst => rcases hfalls hst with ⟨f, e, h⟩ | h | h <;> cases h
  | consContinue hst => rcases hfalls hst with ⟨f, e, h⟩ | h | h <;> cases h
  | consStatic hst => simp at hr

end State

/-! ## Statements that change no state

`Quiet N stmt`: the statement only checks conditions and binds or assigns local variables whose
names are in `N`.  A quiet block leaves the EVM state as it is and changes no other local. -/

mutual

/-- Statements that neither write storage nor call: `let`, assignments to locals, `require`,
conditionals of such statements, `return`.  The locals they bind or assign are in `N`. -/
inductive Quiet (N : List Ident) : Stmt → Prop where
  | letDecl {name ty expr} : name ∈ N → Quiet N (.letDecl name ty expr)
  | assignLocal {slot expr} : slot.base ∈ N → Quiet N (.assign .localVar slot expr)
  | require {cond} : Quiet N (.require cond)
  | ite {cond thenB elseB} : QuietBlock N thenB → QuietBlock N elseB →
      Quiet N (.ite cond thenB elseB)
  | return {exprs} : Quiet N (.return exprs)

/-- `Quiet` for every statement of a block. -/
inductive QuietBlock (N : List Ident) : List Stmt → Prop where
  | nil : QuietBlock N []
  | cons {stmt stmts} : Quiet N stmt → QuietBlock N stmts → QuietBlock N (stmt :: stmts)

end

/-- The frame `s` belongs to the same contract as `stele` and differs from it only in the locals
named in `N`. -/
def FrameAgrees (N : List Ident) (stele s : Frame) : Prop :=
  s.contract = stele.contract ∧ s.immutables = stele.immutables ∧
    ∀ k, k ∉ N → s.locals.get? k = stele.locals.get? k

theorem FrameAgrees.refl (N : List Ident) (stele : Frame) : FrameAgrees N stele stele :=
  ⟨rfl, rfl, fun _ _ => rfl⟩

theorem FrameAgrees.trans {N : List Ident} {f₁ f₂ f₃ : Frame} (h₁ : FrameAgrees N f₁ f₂)
    (h₂ : FrameAgrees N f₂ f₃) : FrameAgrees N f₁ f₃ :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, fun k hk => (h₂.2.2 k hk).trans (h₁.2.2 k hk)⟩

theorem FrameAgrees.insert {N : List Ident} (stele : Frame) {name : Ident} (h : name ∈ N)
    (v : Value) : FrameAgrees N stele { stele with locals := stele.locals.insert name v } := by
  refine ⟨rfl, rfl, fun k hk => ?_⟩
  have hne : name ≠ k := fun heq => hk (heq ▸ h)
  simp [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, hne]

/-- What a quiet statement leaves: the same EVM state, and a frame that agrees with the initial
one outside `N`. -/
def QuietPost (N : List Ident) (stele : Frame) (evm : EVM.State) : ExecResult → Prop
  | .ok s e => FrameAgrees N stele s ∧ e = evm
  | .returned s e _ => FrameAgrees N stele s ∧ e = evm
  | .break s e => FrameAgrees N stele s ∧ e = evm
  | .continue s e => FrameAgrees N stele s ∧ e = evm
  | .reverted => True
  | .noMatch => True
  | .decodingFailed => True
  | .staticViolation => True

theorem QuietPost.trans {N : List Ident} {f₁ f₂ : Frame} {evm : EVM.State} {r : ExecResult}
    (h₁ : FrameAgrees N f₁ f₂) (h₂ : QuietPost N f₂ evm r) : QuietPost N f₁ evm r := by
  cases r <;> first | exact True.intro | exact ⟨h₁.trans h₂.1, h₂.2⟩

/-- An assignment to a local changes that local only, and no EVM state. -/
theorem assignLocal_inv {cfg : Config} {stele stele' : Frame} {evm evm' : EVM.State}
    {slot : StorageRef} {value : Value}
    (h : assignStorageRef? cfg stele evm .localVar slot value = .ok (stele', evm')) :
    evm' = evm ∧ ∃ root', stele' = { stele with locals := stele.locals.insert slot.base root' } := by
  simp only [assignStorageRef?] at h
  split at h
  · rename_i root hroot
    cases hupd : updateLocalPath? cfg stele evm root slot.steps value with
    | ok root' =>
      simp only [hupd, bind, EvalResult.bind, pure, EvalResult.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, root', rfl⟩
    | revert => simp [hupd, bind, EvalResult.bind] at h
    | error e => simp [hupd, bind, EvalResult.bind] at h
  · simp at h

/-- **A quiet statement changes no EVM state.** -/
theorem ExecStmt.quiet {N : List Ident} {cfg : Config} {stele : Frame} {evm : EVM.State}
    {stmt : Stmt} {r : ExecResult} (h : ExecStmt fork cfg stele evm stmt r) :
    Quiet N stmt → QuietPost N stele evm r := by
  induction h using ExecStmt.rec
    (motive_2 := fun _ _ _ _ _ _ _ => True)
    (motive_3 := fun stele evm body r _ => QuietBlock N body → QuietPost N stele evm r)
    (motive_4 := fun _ _ _ _ _ => True)
  -- statement forms that `Quiet` does not cover
  all_goals try (intro hq; cases hq; done)
  -- loops and function bodies
  all_goals try exact True.intro
  -- results without a state
  all_goals try (intros; exact True.intro)
  case letDecl =>
    intros; rename_i hq
    cases hq with
    | letDecl hname => exact ⟨FrameAgrees.insert _ hname _, rfl⟩
  case assign =>
    intros; rename_i hassign hq
    cases hq with
    | assignLocal hbase =>
      obtain ⟨rfl, root', rfl⟩ := assignLocal_inv hassign
      exact ⟨FrameAgrees.insert _ hbase _, rfl⟩
  case requireTrue => intros; exact ⟨FrameAgrees.refl _ _, rfl⟩
  case iteTrue =>
    intros; rename_i ih hq
    cases hq with
    | ite hthen helse => exact ih hthen
  case iteFalse =>
    intros; rename_i ih hq
    cases hq with
    | ite hthen helse => exact ih helse
  case «return» => intros; exact ⟨FrameAgrees.refl _ _, rfl⟩
  case nil => exact ⟨FrameAgrees.refl _ _, rfl⟩
  case consNormal =>
    rename_i ihs ihb hq
    cases hq with
    | cons h₁ h₂ =>
      obtain ⟨hf, rfl⟩ := ihs h₁
      exact QuietPost.trans hf (ihb h₂)
  case consReturn =>
    rename_i ih hq
    cases hq with
    | cons h₁ h₂ => exact ih h₁
  case consBreak =>
    rename_i ih hq
    cases hq with
    | cons h₁ h₂ => exact ih h₁
  case consContinue =>
    rename_i ih hq
    cases hq with
    | cons h₁ h₂ => exact ih h₁

/-- **A quiet block changes no EVM state.** -/
theorem ExecBlock.quiet {N : List Ident} {cfg : Config} {stele : Frame} {evm : EVM.State}
    {body : List Stmt} {r : ExecResult} (h : ExecBlock fork cfg stele evm body r)
    (hq : QuietBlock N body) : QuietPost N stele evm r :=
  ExecStmt.quiet
    (ExecStmt.iteTrue (condExpr := .boolLit true) (elseB := []) (by rw [evalExpr?]; rfl) h)
    (.ite hq .nil)

/-- A quiet block that ends with a state ends in the state it started in. -/
theorem ExecBlock.quiet_state {N : List Ident} {cfg : Config} {stele : Frame}
    {evm evm' : EVM.State} {body : List Stmt} {r : ExecResult}
    (h : ExecBlock fork cfg stele evm body r) (hq : QuietBlock N body)
    (hr : resultState? r = some evm') : evm' = evm := by
  have hpost := ExecBlock.quiet h hq
  cases r <;> simp only [resultState?, Option.some.injEq, reduceCtorEq] at hr <;>
    first | (subst hr; exact hpost.2)

/-- A block that starts with quiet statements: they fall through without changing the state, and
the rest runs from a frame that differs only in the locals named in `N`. -/
theorem quiet_prefix {N : List Ident} {cfg : Config} {stele : Frame} {evm evm' : EVM.State}
    {pre rest : List Stmt} {r : ExecResult} (hq : QuietBlock N pre) (hs : StraightBlock pre)
    (h : ExecBlock fork cfg stele evm (pre ++ rest) r) (hr : resultState? r = some evm') :
    ∃ f₁, FrameAgrees N stele f₁ ∧ ExecBlock fork cfg f₁ evm rest r := by
  rcases execBlock_append_inv h with ⟨f₁, e₁, h₁, h₂⟩ | ⟨h₁, hterm⟩
  · obtain ⟨hagree, rfl⟩ := ExecBlock.quiet h₁ hq
    exact ⟨f₁, hagree, h₂⟩
  · obtain ⟨f, rfl⟩ := (ExecBlock.falls h₁ hs).ok_of_state hr
    exact absurd rfl (hterm _ _)

/-- A frame that differs only in locals outside `B` shadows no name of `B`. -/
theorem FrameAgrees.noShadow {N B : List Ident} {stele s : Frame} (h : FrameAgrees N stele s)
    (hdisj : ∀ b ∈ B, b ∉ N) (hns : ∀ b ∈ B, stele.locals.get? b = none) :
    ∀ b ∈ B, s.locals.get? b = none :=
  fun b hb => (h.2.2 b (hdisj b hb)).trans (hns b hb)

end CallDepth
