import Stele.Semantics
import Reasoning.SteleBody
import Reasoning.Storage
import EVM.Accounts

/-!
# What a Stele body can do to the EVM state

A Stele execution changes the EVM state only at storage assignments, at external calls, and at
`emit`s, which append a log.  This file turns that into a proof rule.  Fix a relation `R` on EVM
states that is reflexive and transitive.  If

* every assignment to a storage reference in `W` relates the state before to the state after,
* every typed external call does,
* every low-level call whose calldata expression is in `D` does, and
* appending a log does,

then every execution of a body that assigns storage only through references in `W` relates its
initial state to its final one (`ExecStmt.effects`, `ExecBlock.effects`, `ExecFuncBody.effects`).

`Effects contract B W D stmt` is the condition on the body.  It is syntactic.  It lists the
statement forms that are covered: `new`, `delegatecall`, `push`, `pop`, `delete`, storage aliases
and transient assignments are not.  A low-level call is covered when its calldata expression
satisfies `D` (`NoRaw` admits none).  It also asks that no local variable has a name in `B`.
`B` is meant to hold the names of the storage variables: a local variable with such a name could
hold a storage alias, and an assignment to the storage variable would then go through the alias.

The file also says what a storage assignment does.  An assignment to an elementary location that
succeeds writes one slot of the executing account (`assignStorageRef_storage_scalar_inv`).  The
write updates the slot values (`slotsOf_storageStore`) and changes no code and no balance
(`code_storageStore`, `balOf_storageStore`, `totalEth_storageStore`).
-/

namespace Reasoning.Theory

open Stele

variable {fork : Ethereum.Fork}

/-- No local variable has a name in `B`. -/
def NoShadow (B : List Ident) (locals : Store) : Prop :=
  ∀ b ∈ B, locals.get? b = none

theorem NoShadow.insert {B : List Ident} {locals : Store} (h : NoShadow B locals)
    {name : Ident} (hname : name ∉ B) (value : Value) : NoShadow B (locals.insert name value) := by
  intro b hb
  have hne : name ≠ b := fun heq => hname (heq ▸ hb)
  have hb' : b ∉ locals := by simpa using h b hb
  simp [hne, hb']

/-- Updating a local that exists keeps `NoShadow`: its name is not in `B`. -/
theorem NoShadow.insert_of_get? {B : List Ident} {locals : Store} (h : NoShadow B locals)
    {name : Ident} {old : Value} (hold : locals.get? name = some old) (value : Value) :
    NoShadow B (locals.insert name value) := by
  refine h.insert (fun hmem => ?_) value
  rw [h name hmem] at hold
  cases hold

/-- No calldata expression: a body with `Effects … NoRaw` makes no low-level call. -/
def NoRaw : Expr → Prop := fun _ => False

mutual

/-- The statements covered by `ExecStmt.effects`.  Storage is assigned only through references
in `W`, a low-level call has its calldata expression in `D`, and no local variable is given a
name in `B`. -/
inductive Effects (contract : ContractDecl) (B : List Ident) (W : StorageRef → Prop)
    (D : Expr → Prop) : Stmt → Prop where
  | letDecl {name ty expr} : name ∉ B → Effects contract B W D (.letDecl name ty expr)
  | letGas {name} : name ∉ B → Effects contract B W D (.letGas name)
  | assignLocal {slot expr} : Effects contract B W D (.assign .localVar slot expr)
  | assignStorage {slot expr} : W slot → Effects contract B W D (.assign .storage slot expr)
  | require {cond} : Effects contract B W D (.require cond)
  | while {cond body} : EffectsBlock contract B W D body → Effects contract B W D (.while cond body)
  | for {init cond post body} : EffectsBlock contract B W D init →
      EffectsBlock contract B W D post → EffectsBlock contract B W D body →
      Effects contract B W D (.for init cond post body)
  | ite {cond thenB elseB} : EffectsBlock contract B W D thenB → EffectsBlock contract B W D elseB →
      Effects contract B W D (.ite cond thenB elseB)
  | internalCall {name args retVar} : retVar ∉ B →
      (∀ callee, lookupCallable? contract name = some callee → ∀ p ∈ callee.params, p.name ∉ B) →
      (∀ callee, lookupCallable? contract name = some callee →
        EffectsBlock contract B W D callee.body) →
      Effects contract B W D (.internalCall name args retVar)
  | externalCall {receiver name eth args retVar perm} : retVar ∉ B →
      Effects contract B W D (.externalCall receiver name eth args retVar perm)
  | checkedCall {receiver name eth args retVar onSuccess errVar onFail perm} :
      retVar ∉ B → errVar ∉ B →
      EffectsBlock contract B W D onSuccess → EffectsBlock contract B W D onFail →
      Effects contract B W D
        (.checkedCall receiver name eth args retVar onSuccess errVar onFail perm)
  | lowLevelCall {receiver eth cdata okVar dataVar perm} : okVar ∉ B → dataVar ∉ B → D cdata →
      Effects contract B W D (.lowLevelCall receiver eth cdata okVar dataVar perm)
  | return {exprs} : Effects contract B W D (.return exprs)
  | break : Effects contract B W D .break
  | continue : Effects contract B W D .continue
  | emit {name args} : Effects contract B W D (.emit name args)

/-- `Effects` for every statement of a block. -/
inductive EffectsBlock (contract : ContractDecl) (B : List Ident) (W : StorageRef → Prop)
    (D : Expr → Prop) : List Stmt → Prop where
  | nil : EffectsBlock contract B W D []
  | cons {stmt stmts} : Effects contract B W D stmt → EffectsBlock contract B W D stmts →
      EffectsBlock contract B W D (stmt :: stmts)

end

theorem EffectsBlock.append {contract : ContractDecl} {B : List Ident} {W : StorageRef → Prop}
    {s₁ s₂ : List Stmt} (h₁ : EffectsBlock contract B W D s₁) (h₂ : EffectsBlock contract B W D s₂) :
    EffectsBlock contract B W D (s₁ ++ s₂) := by
  induction s₁ with
  | nil => exact h₂
  | cons s ss ih =>
    cases h₁ with
    | cons hs hss => exact .cons hs (ih hss)

/-- What `ExecStmt.effects` concludes about a result: if it carries a state, the frame still
belongs to the contract, no local has a name in `B`, and the state is `R`-related to the initial
one. -/
def Post (contract : ContractDecl) (B : List Ident) (R : EVM.State → EVM.State → Prop)
    (evm : EVM.State) : ExecResult → Prop
  | .ok s e => s.contract = contract ∧ NoShadow B s.locals ∧ R evm e
  | .returned s e _ => s.contract = contract ∧ NoShadow B s.locals ∧ R evm e
  | .break s e => s.contract = contract ∧ NoShadow B s.locals ∧ R evm e
  | .continue s e => s.contract = contract ∧ NoShadow B s.locals ∧ R evm e
  | .reverted => True
  | .noMatch => True
  | .decodingFailed => True
  | .staticViolation => True

section

variable {contract : ContractDecl} {B : List Ident} {R : EVM.State → EVM.State → Prop}

theorem Post.trans (htrans : ∀ x y z, R x y → R y z → R x z) {evm evm' : EVM.State}
    {r : ExecResult} (h : R evm evm') (hr : Post contract B R evm' r) : Post contract B R evm r := by
  cases r <;> first | exact trivial | exact ⟨hr.1, hr.2.1, htrans _ _ _ h hr.2.2⟩

/-- The parameters of a callee are its only locals. -/
theorem noShadow_of_bindParams {params : List FunctionParam} {args : List Value} {locals : Store}
    (h : bindParams? params args = some locals) (hparams : ∀ p ∈ params, p.name ∉ B) :
    NoShadow B locals := by
  induction params generalizing args locals with
  | nil =>
    cases args with
    | nil =>
      simp only [bindParams?, Option.some.injEq] at h
      subst h
      intro b _
      simp
    | cons _ _ => simp [bindParams?] at h
  | cons p ps ih =>
    cases args with
    | nil => simp [bindParams?] at h
    | cons v vs =>
      simp only [bindParams?] at h
      cases hrest : bindParams? ps vs with
      | none => simp [hrest] at h
      | some rest =>
        simp only [hrest, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at h
        subst h
        exact (ih hrest (fun q hq => hparams q (List.mem_cons_of_mem _ hq))).insert
          (hparams p (List.mem_cons_self)) v

end

/-- The state a result carries is related to the initial one. -/
theorem Post.of_resultState {contract : ContractDecl} {B : List Ident}
    {R : EVM.State → EVM.State → Prop} {evm evm' : EVM.State} {r : ExecResult}
    (h : Post contract B R evm r) (hr : Reasoning.Theory.resultState? r = some evm') :
    R evm evm' := by
  cases r <;> simp only [Reasoning.Theory.resultState?, Option.some.injEq, reduceCtorEq] at hr <;>
    first | (subst hr; exact h.2.2)

/-- The hypotheses of `ExecStmt.effects`: `R` is reflexive and transitive, and holds across every
assignment to a storage reference in `W`, every typed external call, every low-level call whose
calldata is in `D`, and every appended log. -/
structure EffectRules (fork : Ethereum.Fork) (cfg : Config) (contract : ContractDecl)
    (B : List Ident) (W : StorageRef → Prop) (D : Expr → Prop)
    (R : EVM.State → EVM.State → Prop) : Prop where
  refl : ∀ evm, R evm evm
  trans : ∀ {x y z}, R x y → R y z → R x z
  /-- An assignment to a storage reference in `W`. -/
  assign : ∀ {stele : Frame} {evm : EVM.State} {slot : StorageRef} {value : Value}
    {stele' : Frame} {evm' : EVM.State},
    stele.contract = contract → NoShadow B stele.locals → W slot →
    assignStorageRef? cfg stele evm .storage slot value = .ok (stele', evm') → R evm evm'
  /-- A typed external call: the calldata is the encoding of the arguments. -/
  typedCall : ∀ {evm : EVM.State} {target : EVM.Address} {name : Ident} {value : ℤ}
    {args : List Value} {z : Bool} {evm' : EVM.State} {out : EVM.Bytes} {perm : Bool},
    typedCallViaEVM fork cfg evm target name value args (z, evm', out) perm → R evm evm'
  /-- A low-level call whose calldata is the value of an expression in `D`. -/
  rawCall : ∀ {stele : Frame} {evm : EVM.State} {cdata : Expr} {target : EVM.Address} {value : ℤ}
    {calldata : EVM.Bytes} {z : Bool} {evm' : EVM.State} {out : EVM.Bytes} {perm : Bool},
    stele.contract = contract → D cdata →
    evalExpr? cfg stele evm cdata = .ok (.bytes calldata) →
    callViaEVM fork evm target value calldata (z, evm', out) perm → R evm evm'
  /-- An `emit` appends a log. -/
  emit : ∀ {evm : EVM.State} {log : Ethereum.LogEntry}, R evm (appendLog evm log)

section

variable {cfg : Config} {contract : ContractDecl} {B : List Ident} {W : StorageRef → Prop}
  {D : Expr → Prop}
  {R : EVM.State → EVM.State → Prop}

theorem EffectRules.post_trans (rules : EffectRules fork cfg contract B W D R)
    {evm evm' : EVM.State} {r : ExecResult} (h : R evm evm') (hr : Post contract B R evm' r) :
    Post contract B R evm r :=
  Post.trans (R := R) (fun _ _ _ => rules.trans) h hr

/-- An assignment to a local changes neither the contract of the frame nor the EVM state. -/
theorem assignLocal_ok {stele stele' : Frame} {evm evm' : EVM.State} {slot : StorageRef}
    {value : Value} (hns : NoShadow B stele.locals)
    (h : assignStorageRef? cfg stele evm .localVar slot value = .ok (stele', evm')) :
    stele'.contract = stele.contract ∧ NoShadow B stele'.locals ∧ evm' = evm := by
  simp only [assignStorageRef?] at h
  split at h
  · rename_i root hroot
    cases hupd : updateLocalPath? cfg stele evm root slot.steps value with
    | ok root' =>
      simp only [hupd, bind, EvalResult.bind, pure, EvalResult.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, hns.insert_of_get? hroot root', rfl⟩
    | revert => simp [hupd, bind, EvalResult.bind] at h
    | error e => simp [hupd, bind, EvalResult.bind] at h
  · simp at h

/-- An assignment to storage leaves the frame alone. -/
theorem assignStorage_frame {stele stele' : Frame} {evm evm' : EVM.State} {slot : StorageRef}
    {value : Value}
    (h : assignStorageRef? cfg stele evm .storage slot value = .ok (stele', evm')) :
    stele' = stele := by
  unfold assignStorageRef? at h
  cases hres : resolveStorageRef? cfg stele evm slot with
  | ok res =>
    obtain ⟨er, ty⟩ := res
    cases hw : cfg.storageBackend.write er ty value evm with
    | ok evm'' =>
      simp only [hres, hw, bind, EvalResult.bind, pure, EvalResult.ok.injEq, Prod.mk.injEq] at h
      exact h.1.symm
    | revert => simp [hres, hw, bind, EvalResult.bind] at h
    | error e => simp [hres, hw, bind, EvalResult.bind] at h
  | revert => simp [hres, bind, EvalResult.bind] at h
  | error e => simp [hres, bind, EvalResult.bind] at h

/-- **Effects of a statement.**  See the file header. -/
theorem ExecStmt.effects (rules : EffectRules fork cfg contract B W D R)
    {stele : Frame} {evm : EVM.State} {stmt : Stmt} {r : ExecResult}
    (h : ExecStmt fork cfg stele evm stmt r) :
    stele.contract = contract → NoShadow B stele.locals → Effects contract B W D stmt →
      Post contract B R evm r := by
  induction h using ExecStmt.rec
    (motive_2 := fun stele evm _ post body r _ =>
      stele.contract = contract → NoShadow B stele.locals → EffectsBlock contract B W D post →
        EffectsBlock contract B W D body → Post contract B R evm r)
    (motive_3 := fun stele evm body r _ =>
      stele.contract = contract → NoShadow B stele.locals → EffectsBlock contract B W D body →
        Post contract B R evm r)
    (motive_4 := fun stele evm body r _ =>
      stele.contract = contract → NoShadow B stele.locals → EffectsBlock contract B W D body →
        Post contract B R evm r)
  -- statement forms that `Effects` does not cover
  all_goals try (intro hc hns heff; cases heff; done)
  -- results without a state
  all_goals try (intros; exact True.intro)
  case letDecl =>
    intros; rename_i hc hns heff
    cases heff with
    | letDecl hname => exact ⟨hc, hns.insert hname _, rules.refl _⟩
  case letGas =>
    intros; rename_i hc hns heff
    cases heff with
    | letGas hname => exact ⟨hc, hns.insert hname _, rules.refl _⟩
  case assign =>
    intros; rename_i hassign hc hns heff
    cases heff with
    | assignLocal =>
      obtain ⟨h1, h2, h3⟩ := assignLocal_ok hns hassign
      subst h3
      exact ⟨h1.trans hc, h2, rules.refl _⟩
    | assignStorage hW =>
      have hfr := assignStorage_frame hassign
      subst hfr
      exact ⟨hc, hns, rules.assign hc hns hW hassign⟩
  case requireTrue => intros; rename_i hc hns heff; exact ⟨hc, hns, rules.refl _⟩
  case whileFalse => intros; rename_i hc hns heff; exact ⟨hc, hns, rules.refl _⟩
  case whileTrue =>
    intros; rename_i ihb ihr hc hns heff
    cases heff with
    | «while» hbody =>
      obtain ⟨hc', hns', hR⟩ := ihb hc hns hbody
      exact rules.post_trans hR (ihr hc' hns' (.while hbody))
  case whileReturn =>
    intros; rename_i ihb hc hns heff
    cases heff with
    | «while» hbody => exact ihb hc hns hbody
  case whileBreak =>
    intros; rename_i ihb hc hns heff
    cases heff with
    | «while» hbody => exact ihb hc hns hbody
  case whileContinue =>
    intros; rename_i ihb ihr hc hns heff
    cases heff with
    | «while» hbody =>
      obtain ⟨hc', hns', hR⟩ := ihb hc hns hbody
      exact rules.post_trans hR (ihr hc' hns' (.while hbody))
  case «for» =>
    intros; rename_i ihinit ihloop hc hns heff
    cases heff with
    | «for» hinit hpost hbody =>
      obtain ⟨hc', hns', hR⟩ := ihinit hc hns hinit
      exact rules.post_trans hR (ihloop hc' hns' hpost hbody)
  case forInitReturn =>
    intros; rename_i ih hc hns heff
    cases heff with
    | «for» hinit hpost hbody => exact ih hc hns hinit
  case iteTrue =>
    intros; rename_i ih hc hns heff
    cases heff with
    | ite hthen helse => exact ih hc hns hthen
  case iteFalse =>
    intros; rename_i ih hc hns heff
    cases heff with
    | ite hthen helse => exact ih hc hns helse
  case internalCallReturn =>
    intros; rename_i hlookup hbind hbody ih hc hns heff
    cases heff with
    | internalCall hret hparams hcallee =>
      rw [hc] at hlookup
      obtain ⟨-, -, hR⟩ :=
        ih hc (noShadow_of_bindParams hbind (hparams _ hlookup)) (hcallee _ hlookup)
      exact ⟨hc, hns.insert hret _, hR⟩
  case externalCallSuccess =>
    intros; rename_i hcall hdecode hc hns heff
    cases heff with
    | externalCall hret => exact ⟨hc, hns.insert hret _, rules.typedCall hcall⟩
  case checkedCallSuccess =>
    intros; rename_i hcall hdecode hblock ih hc hns heff
    cases heff with
    | checkedCall hret herr hsucc hfail =>
      exact rules.post_trans (rules.typedCall hcall) (ih hc (hns.insert hret _) hsucc)
  case checkedCallFail =>
    intros; rename_i hcall hblock ih hc hns heff
    cases heff with
    | checkedCall hret herr hsucc hfail =>
      exact rules.post_trans (rules.typedCall hcall) (ih hc (hns.insert herr _) hfail)
  case lowLevelCallSuccess =>
    intros; rename_i hdata hcall hc hns heff
    cases heff with
    | lowLevelCall hok hdat hD =>
      exact ⟨hc, (hns.insert hok _).insert hdat _, rules.rawCall hc hD hdata hcall⟩
  case lowLevelCallFailure =>
    intros; rename_i hdata hcall hc hns heff
    cases heff with
    | lowLevelCall hok hdat hD =>
      exact ⟨hc, (hns.insert hok _).insert hdat _, rules.rawCall hc hD hdata hcall⟩
  case «return» => intros; rename_i hc hns heff; exact ⟨hc, hns, rules.refl _⟩
  case «break» => intros; rename_i hc hns heff; exact ⟨hc, hns, rules.refl _⟩
  case «continue» => intros; rename_i hc hns heff; exact ⟨hc, hns, rules.refl _⟩
  case emit => intros; rename_i hc hns heff; exact ⟨hc, hns, rules.emit⟩
  -- the loop of a `for`
  case falseDone => rename_i hc hns hpost hbody; exact ⟨hc, hns, rules.refl _⟩
  case bodyReturn => rename_i ih hc hns hpost hbody; exact ih hc hns hbody
  case bodyBreak => rename_i ih hc hns hpost hbody; exact ih hc hns hbody
  case iterate =>
    rename_i ihb ihp ihl hc hns hpost hbody
    obtain ⟨hc₁, hns₁, hR₁⟩ := ihb hc hns hbody
    obtain ⟨hc₂, hns₂, hR₂⟩ := ihp hc₁ hns₁ hpost
    exact rules.post_trans hR₁
      (rules.post_trans hR₂ (ihl hc₂ hns₂ hpost hbody))
  case continueIter =>
    rename_i ihb ihp ihl hc hns hpost hbody
    obtain ⟨hc₁, hns₁, hR₁⟩ := ihb hc hns hbody
    obtain ⟨hc₂, hns₂, hR₂⟩ := ihp hc₁ hns₁ hpost
    exact rules.post_trans hR₁
      (rules.post_trans hR₂ (ihl hc₂ hns₂ hpost hbody))
  -- blocks
  case nil => rename_i hc hns heff; exact ⟨hc, hns, rules.refl _⟩
  case consNormal =>
    rename_i ihs ihb hc hns heff
    cases heff with
    | cons hs hss =>
      obtain ⟨hc', hns', hR⟩ := ihs hc hns hs
      exact rules.post_trans hR (ihb hc' hns' hss)
  case consReturn =>
    rename_i ih hc hns heff
    cases heff with
    | cons hs hss => exact ih hc hns hs
  case consBreak =>
    rename_i ih hc hns heff
    cases heff with
    | cons hs hss => exact ih hc hns hs
  case consContinue =>
    rename_i ih hc hns heff
    cases heff with
    | cons hs hss => exact ih hc hns hs
  -- function bodies
  case execBlockOK => rename_i ih hc hns heff; exact ih hc hns heff
  case execBlockRet => rename_i ih hc hns heff; exact ih hc hns heff
  case execBlockBreak => rename_i ih hc hns heff; exact ih hc hns heff
  case execBlockContinue => rename_i ih hc hns heff; exact ih hc hns heff

/-- **Effects of a block.** -/
theorem ExecBlock.effects (rules : EffectRules fork cfg contract B W D R)
    {stele : Frame} {evm : EVM.State} {body : List Stmt} {r : ExecResult}
    (h : ExecBlock fork cfg stele evm body r)
    (hc : stele.contract = contract) (hns : NoShadow B stele.locals)
    (heff : EffectsBlock contract B W D body) : Post contract B R evm r :=
  ExecStmt.effects rules
    (ExecStmt.iteTrue (condExpr := .boolLit true) (elseB := []) (by rw [evalExpr?]; rfl) h)
    hc hns (.ite heff .nil)

/-- **Effects of a function body.** -/
theorem ExecFuncBody.effects (rules : EffectRules fork cfg contract B W D R)
    {stele : Frame} {evm : EVM.State} {body : List Stmt} {r : ExecResult}
    (h : ExecFuncBody fork cfg stele evm body r)
    (hc : stele.contract = contract) (hns : NoShadow B stele.locals)
    (heff : EffectsBlock contract B W D body) : Post contract B R evm r := by
  cases h with
  | execBlockOK hb => have h := ExecBlock.effects rules hb hc hns heff; exact h
  | execBlockRet hb => exact ExecBlock.effects rules hb hc hns heff
  | execBlockRevert _ => exact True.intro
  | execBlockBreak hb => have h := ExecBlock.effects rules hb hc hns heff; exact h
  | execBlockContinue hb => have h := ExecBlock.effects rules hb hc hns heff; exact h
  | execBlockStatic _ => exact True.intro

/-- A function body that returns relates its initial state to its final one. -/
theorem ExecFuncBody.effects_returned (rules : EffectRules fork cfg contract B W D R)
    {stele stele' : Frame} {evm evm' : EVM.State} {body : List Stmt} {ret : Option (List Value)}
    (h : ExecFuncBody fork cfg stele evm body (.returned stele' evm' ret))
    (hc : stele.contract = contract) (hns : NoShadow B stele.locals)
    (heff : EffectsBlock contract B W D body) : R evm evm' :=
  (ExecFuncBody.effects rules h hc hns heff).2.2

end

/-! ## Storage assignments -/

section

open Ethereum Ethereum.EVM CallDepth

attribute [-simp] Std.ExtTreeMap.get?_eq_getElem?

/-- A successful write to a storage location is one slot write to the executing account. -/
theorem storageLocStore_some {evm evm' : EVM.State} {loc : StorageLoc} {value : Value}
    (h : storageLocStore evm loc value = some evm') :
    ∃ w, evm' = Stele.EVM.storageStore evm evm.executionEnv.codeOwner loc.slot w := by
  unfold storageLocStore at h
  cases hv : valueToWord value with
  | none => simp [hv, bind, Option.bind] at h
  | some word =>
    simp only [hv, bind, Option.bind, Option.some.injEq] at h
    exact ⟨_, h.symm⟩

/-- An assignment to an elementary storage location, when it succeeds, is one slot write to the
executing account and leaves the frame alone. -/
theorem assignStorageRef_storage_scalar_inv {cfg : Config} {layout : StorageLayout}
    {stele stele' : Frame} {evm evm' : EVM.State}
    {slot : StorageRef} {er : EvaledStorageRef} {ty : StorageType} {loc : StorageLoc}
    {value : Value}
    (hbase : stele.locals.get? slot.base = none)
    (her : evalStorageRef cfg stele evm slot = .ok er)
    (hty : storageTypeAt? stele.contract.storage er = some ty)
    (hbackend : cfg.storageBackend = solidityStorageBackend layout)
    (hloc : layout er = some (.leaf loc))
    (hleaf : (∃ t, ty = .elem t) ∨ (∃ name, ty = .contract name))
    (h : assignStorageRef? cfg stele evm .storage slot value = .ok (stele', evm')) :
    stele' = stele ∧
      ∃ w, evm' = Stele.EVM.storageStore evm evm.executionEnv.codeOwner loc.slot w := by
  cases hstore : storageLocStore evm loc value with
  | some evm'' =>
    have hok := Reasoning.Theory.assignStorageRef_storage_scalar_value hbase her hty hbackend hloc
      hleaf hstore
    rw [hok] at h
    simp only [EvalResult.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, storageLocStore_some hstore⟩
  | none =>
    exfalso
    rcases hleaf with ⟨t, rfl⟩ | ⟨name, rfl⟩ <;>
      simp [assignStorageRef?, Reasoning.Theory.resolveStorageRef?_ok hbase her hty, hbackend,
        solidityStorageBackend, solidityWriteStorage?, solidityLeafLoc?_of_leaf hloc, hstore,
        EvalResult.ofOption, EvalResult.bind, bind] at h

/-- A Stele storage read is a read of `slotsOf`. -/
theorem storageLoad_eq_slotsOf (evm : EVM.State) (a : AccountAddress) (k : UInt256) :
    Stele.EVM.storageLoad evm a k = slotsOf evm.accountMap a k := by
  unfold Stele.EVM.storageLoad State.lookupAccount slotsOf
  cases hget : evm.accountMap.get? a with
  | none => rw [getD_eq_of_get?_none hget]; rfl
  | some acc => rw [getD_eq_of_get?_some hget]; rfl

/-- A Stele storage write to an existing account updates one slot. -/
theorem slotsOf_storageStore {evm : EVM.State} {a : AccountAddress} {acc : Account}
    (hacc : evm.accountMap.get? a = some acc) (k w : UInt256) :
    slotsOf (Stele.EVM.storageStore evm a k w).accountMap a =
      Function.update (slotsOf evm.accountMap a) k w := by
  funext k'
  rw [← storageLoad_eq_slotsOf]
  by_cases hk : k' = k
  · subst hk
    rw [Function.update_self]
    exact Reasoning.Theory.storageLoad_storageStore_same_present evm a hacc k' w
  · rw [Function.update_of_ne hk, Reasoning.Theory.storageLoad_storageStore_ne evm a hk,
      storageLoad_eq_slotsOf]

/-- A Stele storage write changes no code. -/
theorem code_storageStore (evm : EVM.State) (a : AccountAddress) (k w : UInt256)
    (q : AccountAddress) :
    ((Stele.EVM.storageStore evm a k w).accountMap.getD q default).code =
      (evm.accountMap.getD q default).code := by
  unfold Stele.EVM.storageStore State.lookupAccount
  cases hget : evm.accountMap.get? a with
  | none => rfl
  | some acc =>
    simp only [Option.option, State.setAccount]
    refine (accountCodeStateEq_insert_preserve evm.accountMap a (acc.updateStorage k w) ?_ q).symm
    rw [getD_eq_of_get?_some hget]
    unfold Account.updateStorage
    split <;> rfl

/-- A Stele storage write changes no balance. -/
theorem balOf_storageStore (evm : EVM.State) (a : AccountAddress) (k w : UInt256)
    (x : AccountAddress) :
    balOf (Stele.EVM.storageStore evm a k w).accountMap x = balOf evm.accountMap x := by
  unfold Stele.EVM.storageStore State.lookupAccount
  cases hget : evm.accountMap.get? a with
  | none => rfl
  | some acc =>
    simp only [Option.option, State.setAccount]
    by_cases hx : x = a
    · subst hx
      rw [balOf_insert_self]
      unfold balOf
      rw [getD_eq_of_get?_some hget]
      unfold Account.updateStorage
      split <;> rfl
    · rw [balOf_insert_ne _ _ hx]

/-- A Stele storage write does not change the total balance. -/
theorem totalEth_storageStore (evm : EVM.State) (a : AccountAddress) (k w : UInt256) :
    totalEth (Stele.EVM.storageStore evm a k w).accountMap = totalEth evm.accountMap :=
  Finset.sum_congr rfl fun x _ => balOf_storageStore evm a k w x

end

end Reasoning.Theory
