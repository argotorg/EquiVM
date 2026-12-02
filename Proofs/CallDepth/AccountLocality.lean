import Ethereum.Theory.AccountLocality
import Ethereum.Theory.ReturnDataBound

/-!
# Account locality, with the depth of own-code runs

EVMLean's `Ethereum/Theory/AccountLocality.lean` shows that a message call or a contract creation
changes an account only through a sequence of steps, each of which either leaves the account's
nonce, code and storage alone, or is a complete run of the account's own code.  That statement does
not say at which call depth those runs happen.

This file proves the same statement with that information added: every own-code run in the
sequence happens at depth at least `dmin`, and its calldata is shorter than `2^256` bytes.  A call
at depth `e` that does not target the account only produces own-code runs at depth `e + 1` or
deeper (`account_changes_consistent_weak_of_Theta`).  This is what an induction on the call depth
needs.

## Provenance

The file is derived from `Ethereum/Theory/AccountLocality.lean` of EVMLean
(https://github.com/lefterislazar/EVMLean, commit `c518608fb0cd80b3694b78d0a05be155f74db4d0`),
which is licensed under the Apache License, Version 2.0.  Changes made here:

* `account_change_consistent` takes the minimum depth `dmin`; its own-code constructor carries
  `dmin ≤ e` and the calldata bound; the unused constructor `by_own_code` is dropped;
* the lemmas about the relation are restated for it, and the ones that step into a deeper call
  take `Fact (dmin + n ≤ 1024)`;
* the statements about `Θ` and `Lambda` give the depth;
* the definitions the relation is built from (`unchanged`, `sendEth`, `sendEthCreate`,
  `account_dead`) and their lemmas are used from EVMLean instead of being repeated.

The opcode-level lemmas are private in EVMLean, so they are repeated here unchanged.  They are
public here, because `Proofs.CallDepth.Frame` uses them.
-/

namespace Ethereum
namespace EVM
namespace DepthLocality

variable {fork : Fork}

attribute [-simp] Std.ExtTreeMap.get?_eq_getElem?

variable {σ σ₀ σ' : AccountMap}
variable {A A' : Substate}
variable {s o r acc pc : AccountAddress}
variable {g g' p v v' : UInt256}
variable {d i o' : ByteArray}
variable {e : Fin 1025}
variable {H : BlockHeader}
variable {blobVersionedHashes : List ByteArray}
variable {blocks : ProcessedBlocks}
variable {w z : Bool}
variable {ζ : Option ByteArray}
variable {f n : Nat}
variable {validJumps : Array UInt256}
variable {state state' : State}
variable {I : ExecutionEnv}
variable {dmin : ℕ}

/-- One change of the account `acc` that EVM execution can make.  As in EVMLean, except that a run
of `acc`'s own code is at depth at least `dmin` and has calldata shorter than `2^256` bytes. -/
inductive account_change_consistent (dmin : ℕ) (acc : AccountAddress) :
    AccountMap → AccountMap → Prop where
  | unchanged {σ σ'}:
    unchanged acc σ σ'
    → account_change_consistent dmin acc σ σ'

  | init_dead {σ σ'}:
    account_dead σ acc
    → account_change_consistent dmin acc σ σ'

  | call_prelude {σ r s v z}:
    account_change_consistent dmin acc σ (sendEth r s v z σ)

  | create_prelude {σ a s v z}:
    account_change_consistent dmin acc σ (sendEthCreate a s v z σ)

  | by_own_code_from_start
    {σ σ₀ σ' : AccountMap}
    {A A' : Substate}
    {s o : AccountAddress}
    {g g' p v v' : UInt256}
    {d o' : ByteArray}
    {e : Fin 1025}
    {H : BlockHeader}
    {blobVersionedHashes : List ByteArray}
    {blocks : ProcessedBlocks}
    {w z : Bool} {fork : Fork} :
    dmin ≤ e.val
    → d.size < UInt256.size
    → Θ fork σ σ₀ A s o acc
        (toExecute fork σ acc) g p v v' d e H blobVersionedHashes blocks w =
      (σ', g', A', z, o')
    → account_change_consistent dmin acc σ σ'

/-- The changes of `acc` between two account maps: a sequence of `account_change_consistent`
steps. -/
def account_changes_consistent (dmin : ℕ) (acc : AccountAddress) :=
  Relation.ReflTransGen (account_change_consistent dmin acc)

/-- A larger minimum depth is a stronger statement. -/
lemma account_change_consistent_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂)
    (hc : account_change_consistent d₂ acc σ σ') : account_change_consistent d₁ acc σ σ' := by
  cases hc with
  | unchanged hu => exact .unchanged hu
  | init_dead hd => exact .init_dead hd
  | call_prelude => exact .call_prelude
  | create_prelude => exact .create_prelude
  | by_own_code_from_start hd hsize hΘ => exact .by_own_code_from_start (Nat.le_trans h hd) hsize hΘ

/-- A larger minimum depth is a stronger statement. -/
lemma account_changes_consistent_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂)
    (hc : account_changes_consistent d₂ acc σ σ') : account_changes_consistent d₁ acc σ σ' :=
  Relation.ReflTransGen.mono (fun _ _ => account_change_consistent_mono h) hc

lemma account_changes_consistent_rfl :
    ∀ acc, account_changes_consistent dmin acc σ σ := by
  intro
  simp [account_changes_consistent]
  apply Relation.ReflTransGen.single
  apply account_change_consistent.unchanged
  apply unchanged_rfl

lemma account_changes_consistent_insert_ne
    (acc k : AccountAddress) (σ : AccountMap) (new : Account)
    (h : acc ≠ k) :
    account_changes_consistent dmin acc σ (σ.insert k new) := by
  simp [account_changes_consistent]
  apply Relation.ReflTransGen.single
  apply account_change_consistent.unchanged
  exact unchanged_insert_of_different_core acc k σ new h

lemma account_changes_consistent_of_accountMap_eq
    (acc : AccountAddress) {σ σ' : AccountMap}
    (h : σ' = σ) :
    account_changes_consistent dmin acc σ σ' := by
  subst h
  exact account_changes_consistent_rfl acc

lemma account_changes_consistent_insert_same_core
    (acc k : AccountAddress) (σ : AccountMap) (new : Account)
    (hnew : ∀ old, σ.get? k = some old →
      old.nonce = new.nonce ∧ old.code = new.code ∧
      old.storage = new.storage ∧ old.tstorage = new.tstorage ∧ old.balance ≤ new.balance) :
    account_changes_consistent dmin acc σ (σ.insert k new) := by
  simp [account_changes_consistent]
  apply Relation.ReflTransGen.single
  apply account_change_consistent.unchanged
  exact unchanged_insert_of_same_core acc k σ new hnew

lemma account_changes_consistent_insert_insert_same_core
    (acc k₁ k₂ : AccountAddress) (σ : AccountMap)
    (new₁ new₂ : Account)
    (hnew₁ : ∀ old, σ.get? k₁ = some old →
      old.nonce = new₁.nonce ∧ old.code = new₁.code ∧
      old.storage = new₁.storage ∧ old.tstorage = new₁.tstorage ∧ old.balance ≤ new₁.balance)
    (hnew₂ : ∀ old, (σ.insert k₁ new₁).get? k₂ = some old →
      old.nonce = new₂.nonce ∧ old.code = new₂.code ∧
      old.storage = new₂.storage ∧ old.tstorage = new₂.tstorage ∧ old.balance ≤ new₂.balance) :
    account_changes_consistent dmin acc σ ((σ.insert k₁ new₁).insert k₂ new₂) := by
  simp [account_changes_consistent]
  apply Relation.ReflTransGen.single
  apply account_change_consistent.unchanged
  exact unchanged_insert_insert_of_same_core acc k₁ k₂ σ new₁ new₂ hnew₁ hnew₂

lemma account_changes_consistent_init_dead
    (hdead : account_dead σ acc) :
    account_changes_consistent dmin acc σ σ' := by
  simp [account_changes_consistent]
  apply Relation.ReflTransGen.single
  exact account_change_consistent.init_dead hdead

lemma account_changes_consistent_sendEth_prelude
    (acc r s : AccountAddress) (v : UInt256) (z : Bool) (σ : AccountMap) :
    account_changes_consistent dmin acc σ (sendEth r s v z σ) := by
  simp [account_changes_consistent]
  apply Relation.ReflTransGen.single
  exact account_change_consistent.call_prelude

lemma account_changes_consistent_sendEthCreate_prelude
    (acc a s : AccountAddress) (v : UInt256) (z : Bool) (σ : AccountMap) :
    account_changes_consistent dmin acc σ (sendEthCreate a s v z σ) := by
  simp [account_changes_consistent]
  apply Relation.ReflTransGen.single
  exact account_change_consistent.create_prelude

lemma account_changes_consistent_trans
    (h₁ : account_changes_consistent dmin acc σ σ')
    (h₂ : account_changes_consistent dmin acc σ' σ₀) :
    account_changes_consistent dmin acc σ σ₀ :=
  Relation.ReflTransGen.trans h₁ h₂

lemma account_changes_consistent_insert_fresh_then_insert_ne
    (acc k owner : AccountAddress) (σ : AccountMap) (new newOwner : Account)
    (hk : σ.get? k = none) (hacc : acc ≠ owner) :
    account_changes_consistent dmin acc σ ((σ.insert k new).insert owner newOwner) :=
  account_changes_consistent_trans
    (account_changes_consistent_insert_same_core acc k σ new
      (by
        intro old hold
        rw [hk] at hold
        contradiction))
    (account_changes_consistent_insert_ne acc owner (σ.insert k new) newOwner hacc)

lemma sendEth_true_get?_some_get?_some_ne
    (r s : AccountAddress) (v : UInt256) (σ : AccountMap) (racc sacc : Account)
    (hr : σ.get? r = some racc) (hs : σ.get? s = some sacc) (hne : r ≠ s) :
    sendEth r s v true σ =
      (σ.insert r
          { nonce := racc.nonce, balance := racc.balance + v, storage := racc.storage,
            code := racc.code, tstorage := racc.tstorage }).insert s
        { nonce := sacc.nonce, balance := sacc.balance - v, storage := sacc.storage,
          code := sacc.code, tstorage := sacc.tstorage } := by
  have hcmp : compare s r ≠ .eq := accountAddress_compare_ne_eq_of_ne (by
    intro hsr
    exact hne hsr.symm)
  have hr' : σ[r]? = some racc := by
    simpa only [Std.ExtTreeMap.get?_eq_getElem?] using hr
  have hs' : σ[s]? = some sacc := by
    simpa only [Std.ExtTreeMap.get?_eq_getElem?] using hs
  simp [sendEth, hr', hs', Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_insert,
    Std.LawfulEqCmp.compare_eq_iff_eq, hne]

lemma depth_succ_measure {e : Fin 1025} {n : Nat}
    (hdepth : 1024 - e.val = n + 1) (hlt : e < 1024) :
    1024 - (e + 1).val = n := by
  have hltVal : e.val < 1024 := by simpa using hlt
  have hval : (e + 1).val = e.val + 1 := by
    rw [Fin.val_add_eq_of_add_lt]
    simp
    omega
  omega

lemma account_changes_consistent_of_call_except_recipient_succ_depth
    {gasCost n : Nat}
    {gas source recipient t value value' inOffset inSize outOffset outSize x : UInt256}
    {permission : Bool} {evmState state' : State} {acc : AccountAddress}
    (hdepth : 1024 - evmState.executionEnv.depth.val = n + 1)
    (ihTheta : ∀ fork σ σ₀ A s o r c g p v v' d (e : Fin 1025) H
        (blobVersionedHashesᵢ : List ByteArray) (blocksᵢ : ProcessedBlocks) w
        σ' g' A' z o',
        1024 - e.val = n →
          Θ fork σ σ₀ A s o r c g p v v' d e H blobVersionedHashesᵢ blocksᵢ w =
            (σ', g', A', z, o') →
          acc ≠ r →
          account_changes_consistent dmin acc σ σ')
    (hacc : acc ≠ AccountAddress.ofUInt256 recipient)
    (h : call fork gasCost gas source recipient t value value'
        inOffset inSize outOffset outSize permission evmState = .ok (x, state')) :
    account_changes_consistent dmin acc evmState.accountMap state'.accountMap := by
  unfold call at h
  simp at h
  split at h
  · rename_i hcall
    rcases h with ⟨_, hstate⟩
    rw [← hstate]
    simp
    let θ := Θ (fork := fork) (blobVersionedHashes := evmState.executionEnv.blobVersionedHashes) (blocks := evmState.executionEnv.blocks)
      evmState.accountMap evmState.σ₀
      (callSubstate fork evmState.accountMap (AccountAddress.ofUInt256 t) evmState.substate)
      (AccountAddress.ofUInt256 source) evmState.executionEnv.sender
      (AccountAddress.ofUInt256 recipient)
      (toExecute fork evmState.accountMap (AccountAddress.ofUInt256 t))
      (UInt256.ofNat
        (Ccallgas fork (AccountAddress.ofUInt256 t) (AccountAddress.ofUInt256 recipient)
          value gas evmState.accountMap evmState.machineState evmState.substate))
      (UInt256.ofNat evmState.executionEnv.gasPrice) value value'
      (evmState.machineState.memory.readWithPadding inOffset.toNat inSize.toNat)
      (evmState.executionEnv.depth + 1) evmState.executionEnv.header permission
    exact ihTheta
      _ evmState.accountMap evmState.σ₀
      (callSubstate fork evmState.accountMap (AccountAddress.ofUInt256 t) evmState.substate)
      (AccountAddress.ofUInt256 source) evmState.executionEnv.sender
      (AccountAddress.ofUInt256 recipient)
      (toExecute fork evmState.accountMap (AccountAddress.ofUInt256 t))
      (UInt256.ofNat
        (Ccallgas fork (AccountAddress.ofUInt256 t) (AccountAddress.ofUInt256 recipient)
          value gas evmState.accountMap evmState.machineState evmState.substate))
      (UInt256.ofNat evmState.executionEnv.gasPrice) value value'
      (evmState.machineState.memory.readWithPadding inOffset.toNat inSize.toNat)
      (evmState.executionEnv.depth + 1) evmState.executionEnv.header
      evmState.executionEnv.blobVersionedHashes evmState.executionEnv.blocks permission
      θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2
      (depth_succ_measure hdepth hcall.2) rfl hacc
  · rcases h with ⟨_, hstate⟩
    rw [← hstate]
    simp
    exact account_changes_consistent_rfl acc

lemma account_changes_consistent_of_call_recipient_own_code_succ_depth
    [hdmin : Fact (dmin + n ≤ 1024)]
    {gasCost : Nat}
    {gas source recipient t value value' inOffset inSize outOffset outSize x : UInt256}
    {permission : Bool} {evmState state' : State} {acc : AccountAddress}
    (hdepth : 1024 - evmState.executionEnv.depth.val = n + 1)
    (hsame : AccountAddress.ofUInt256 t = AccountAddress.ofUInt256 recipient)
    (hacc : acc = AccountAddress.ofUInt256 recipient)
    (h : call fork gasCost gas source recipient t value value'
        inOffset inSize outOffset outSize permission evmState = .ok (x, state')) :
    account_changes_consistent dmin acc evmState.accountMap state'.accountMap := by
  subst acc
  unfold call at h
  simp at h
  split at h
  · rename_i hcall
    rcases h with ⟨_, hstate⟩
    rw [← hstate]
    simp
    rw [hsame]
    simp [account_changes_consistent]
    exact Relation.ReflTransGen.single
      (account_change_consistent.by_own_code_from_start
        (by
          have hm := depth_succ_measure hdepth hcall.2
          have hlt := (evmState.executionEnv.depth + 1).isLt
          have hd := hdmin.out
          omega)
        (Nat.lt_of_le_of_lt (ByteArray.readWithPadding_size_le _ _ _) inSize.val.isLt)
        rfl)
  · rcases h with ⟨_, hstate⟩
    rw [← hstate]
    simp
    exact account_changes_consistent_rfl (AccountAddress.ofUInt256 recipient)

lemma create_accountMap_eq_at_max_depth
    {value offset size : UInt256} {salt : Option ByteArray}
    {evmState result : State} {x : UInt256}
    (hdepth : evmState.executionEnv.depth = 1024)
    (h : create fork value offset size salt evmState = .ok (x, result)) :
    result.accountMap = evmState.accountMap := by
  unfold create at h
  simp [hdepth, bind, Except.bind, pure, Except.pure] at h
  repeat' (split at h <;> try simp at h)
  all_goals
    try contradiction
    rcases h with ⟨_, hstate⟩
    have hm := congrArg State.accountMap hstate
    simpa using hm.symm

lemma account_changes_consistent_of_create_except_owner_succ_depth
    {n : Nat} {value offset size x : UInt256} {salt : Option ByteArray}
    {evmState state' : State} {acc : AccountAddress}
    (hdepth : 1024 - evmState.executionEnv.depth.val = n + 1)
    (ihLambda : ∀ fork σ σ₀ A s o g p v i (e : Fin 1025) ζ H
        (blobVersionedHashesᵢ : List ByteArray) (blocksᵢ : ProcessedBlocks) w a σ' g' A' z o',
        1024 - e.val = n →
          Lambda fork σ σ₀ A s o g p v i e ζ H blobVersionedHashesᵢ blocksᵢ w =
            (a, σ', g', A', z, o') →
          account_changes_consistent dmin acc σ σ')
    (hacc : acc ≠ evmState.executionEnv.codeOwner)
    (h : create fork value offset size salt evmState = .ok (x, state')) :
    account_changes_consistent dmin acc evmState.accountMap state'.accountMap := by
  let owner := (evmState.accountMap.get? evmState.executionEnv.codeOwner).getD default
  let σStar := evmState.accountMap.insert evmState.executionEnv.codeOwner
    {owner with nonce := owner.nonce + ⟨1⟩}
  unfold create at h
  by_cases hnonce : owner.nonce.toNat ≥ 2^64 - 1
  · simp [bind, Except.bind, pure, Except.pure] at h
    repeat' (split at h <;> try simp at h)
    all_goals
      first
      | contradiction
      | rcases h with ⟨_, hstate⟩
        rw [← hstate]
        simp
        exact account_changes_consistent_rfl acc
  · by_cases hCreate :
        value ≤ (evmState.accountMap.get? evmState.executionEnv.codeOwner |>.option ⟨0⟩ (·.balance)) ∧
          evmState.executionEnv.depth < 1024 ∧
          (evmState.machineState.memory.readWithPadding offset.toNat size.toNat).size ≤ 49152
    · let lambdaRes := Lambda fork σStar evmState.σ₀ evmState.substate
        evmState.executionEnv.codeOwner evmState.executionEnv.sender
        (UInt256.ofNat (L evmState.machineState.gasAvailable.toNat))
        (UInt256.ofNat evmState.executionEnv.gasPrice) value
        (evmState.machineState.memory.readWithPadding offset.toNat size.toNat)
        ⟨evmState.executionEnv.depth.val + 1, Nat.succ_lt_succ hCreate.2.1⟩
        salt evmState.executionEnv.header evmState.executionEnv.blobVersionedHashes
        evmState.executionEnv.blocks evmState.executionEnv.perm
      have hpre : account_changes_consistent dmin acc evmState.accountMap σStar :=
        account_changes_consistent_insert_ne acc evmState.executionEnv.codeOwner
          evmState.accountMap {owner with nonce := owner.nonce + ⟨1⟩} hacc
      have hmeasure :
          1024 - (⟨evmState.executionEnv.depth.val + 1,
            Nat.succ_lt_succ hCreate.2.1⟩ : Fin 1025).val = n := by
        simp
        omega
      have hrec : account_changes_consistent dmin acc σStar lambdaRes.2.1 :=
        ihLambda _ σStar evmState.σ₀ evmState.substate
          evmState.executionEnv.codeOwner evmState.executionEnv.sender
          (UInt256.ofNat (L evmState.machineState.gasAvailable.toNat))
          (UInt256.ofNat evmState.executionEnv.gasPrice) value
          (evmState.machineState.memory.readWithPadding offset.toNat size.toNat)
          ⟨evmState.executionEnv.depth.val + 1, Nat.succ_lt_succ hCreate.2.1⟩
          salt evmState.executionEnv.header
          evmState.executionEnv.blobVersionedHashes evmState.executionEnv.blocks
          evmState.executionEnv.perm lambdaRes.1 lambdaRes.2.1 lambdaRes.2.2.1 lambdaRes.2.2.2.1
          lambdaRes.2.2.2.2.1 lambdaRes.2.2.2.2.2 hmeasure rfl
      simp [hCreate, bind, Except.bind, pure, Except.pure] at h
      repeat' (split at h <;> try simp at h)
      all_goals
        first
        | contradiction
        | rcases h with ⟨_, hstate⟩
          rw [← hstate]
          simpa [lambdaRes, σStar, owner] using account_changes_consistent_trans hpre hrec
    · simp [hCreate, bind, Except.bind, pure, Except.pure] at h
      repeat' (split at h <;> try simp at h)
      all_goals
        first
        | contradiction
        | rcases h with ⟨_, hstate⟩
          rw [← hstate]
          simp
          exact account_changes_consistent_rfl acc

lemma lambda_create_not_failed_bool
    (b : Bool) (P Q R S : Prop) [Decidable P] [Decidable Q] [Decidable R] [Decidable S] :
    (!b && (!decide P && (!decide Q && (!decide R || !decide S)))) =
      decide (¬ (b = true ∨ P ∨ Q ∨ R ∧ S)) := by
  by_cases hb : b = true <;> by_cases hP : P <;> by_cases hQ : Q <;>
    by_cases hR : R <;> by_cases hS : S <;> simp [hb, hP, hQ, hR, hS]

lemma execUnOp_accountMap_eq
    {f : Primop.Unary} {state state' : State}
    (h : execUnOp f state = .ok state') :
    state'.accountMap = state.accountMap := by
  unfold execUnOp at h
  split at h <;> try contradiction
  injection h with hstate
  rw [← hstate]
  simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC]

lemma execBinOp_accountMap_eq
    {f : Primop.Binary} {state state' : State}
    (h : execBinOp f state = .ok state') :
    state'.accountMap = state.accountMap := by
  unfold execBinOp at h
  split at h <;> try contradiction
  injection h with hstate
  rw [← hstate]
  simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC]

lemma execTriOp_accountMap_eq
    {f : Primop.Ternary} {state state' : State}
    (h : execTriOp f state = .ok state') :
    state'.accountMap = state.accountMap := by
  unfold execTriOp at h
  split at h <;> try contradiction
  injection h with hstate
  rw [← hstate]
  simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC]

lemma machineStateOp_accountMap_eq
    {f : MachineState → UInt256} {state state' : State}
    (h : machineStateOp f state = .ok state') :
    state'.accountMap = state.accountMap := by
  unfold machineStateOp at h
  injection h with hstate
  rw [← hstate]
  simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC]

lemma executionEnvOp_accountMap_eq
    {f : ExecutionEnv → UInt256} {state state' : State}
    (h : executionEnvOp f state = .ok state') :
    state'.accountMap = state.accountMap := by
  unfold executionEnvOp at h
  injection h with hstate
  rw [← hstate]
  simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC]

lemma unaryExecutionEnvOp_accountMap_eq
    {f : ExecutionEnv → UInt256 → UInt256} {state state' : State}
    (h : unaryExecutionEnvOp f state = .ok state') :
    state'.accountMap = state.accountMap := by
  unfold unaryExecutionEnvOp at h
  split at h <;> try contradiction
  injection h with hstate
  rw [← hstate]
  simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC]

lemma unaryStateOp_sameState_accountMap_eq
    {f : State → UInt256 → UInt256} {state state' : State}
    (h : unaryStateOp (fun s v => (s, f s v)) state = .ok state') :
    state'.accountMap = state.accountMap := by
  unfold unaryStateOp at h
  split at h <;> try contradiction
  injection h with hstate
  rw [← hstate]
  simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC]

lemma unaryStateOp_accountMap_eq
    {f : State → UInt256 → State × UInt256} {state state' : State}
    (hf : ∀ s v, (f s v).1.accountMap = s.accountMap)
    (h : unaryStateOp f state = .ok state') :
    state'.accountMap = state.accountMap := by
  unfold unaryStateOp at h
  split at h <;> try contradiction
  injection h with hstate
  rw [← hstate]
  simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC, hf]

lemma stateOp_accountMap_eq
    {f : State → UInt256} {state state' : State}
    (h : stateOp f state = .ok state') :
    state'.accountMap = state.accountMap := by
  unfold stateOp at h
  injection h with hstate
  rw [← hstate]
  simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC]

lemma binaryMachineStateOp_accountMap_eq
    {f : MachineState → UInt256 → UInt256 → MachineState} {state state' : State}
    (h : binaryMachineStateOp f state = .ok state') :
    state'.accountMap = state.accountMap := by
  unfold binaryMachineStateOp at h
  split at h <;> try contradiction
  injection h with hstate
  rw [← hstate]
  simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC]

lemma binaryMachineStateOp'_accountMap_eq
    {f : MachineState → UInt256 → UInt256 → UInt256 × MachineState} {state state' : State}
    (h : binaryMachineStateOp' f state = .ok state') :
    state'.accountMap = state.accountMap := by
  unfold binaryMachineStateOp' at h
  split at h <;> try contradiction
  injection h with hstate
  rw [← hstate]
  simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC]

lemma ternaryMachineStateOp_accountMap_eq
    {f : MachineState → UInt256 → UInt256 → UInt256 → MachineState} {state state' : State}
    (h : ternaryMachineStateOp f state = .ok state') :
    state'.accountMap = state.accountMap := by
  unfold ternaryMachineStateOp at h
  split at h <;> try contradiction
  injection h with hstate
  rw [← hstate]
  simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC]

lemma ternaryCopyOp_accountMap_eq
    {f : State → UInt256 → UInt256 → UInt256 → State} {state state' : State}
    (hcopy : ∀ s a b c, (f s a b c).accountMap = s.accountMap)
    (h : ternaryCopyOp f state = .ok state') :
    state'.accountMap = state.accountMap := by
  unfold ternaryCopyOp at h
  split at h <;> try contradiction
  injection h with hstate
  rw [← hstate]
  simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC, hcopy]

lemma quaternaryCopyOp_accountMap_eq
    {f : State → UInt256 → UInt256 → UInt256 → UInt256 → State} {state state' : State}
    (hcopy : ∀ s a b c d, (f s a b c d).accountMap = s.accountMap)
    (h : quaternaryCopyOp f state = .ok state') :
    state'.accountMap = state.accountMap := by
  unfold quaternaryCopyOp at h
  split at h <;> try contradiction
  injection h with hstate
  rw [← hstate]
  simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC, hcopy]

lemma calldatacopy_accountMap_eq
    (state : State) (mstart datastart size : UInt256) :
    (calldatacopy state mstart datastart size).accountMap = state.accountMap := by
  simp [calldatacopy]

lemma codeCopy_accountMap_eq
    (state : State) (mstart cstart size : UInt256) :
    (codeCopy state mstart cstart size).accountMap = state.accountMap := by
  simp [codeCopy]

lemma extCodeCopy'_accountMap_eq
    (state : State) (a mstart cstart size : UInt256) :
    (extCodeCopy' state a mstart cstart size).accountMap = state.accountMap := by
  simp [extCodeCopy', Ethereum.State.lookupAccount]

lemma sstore_account_changes_consistent_ne
    {state : State} {acc : AccountAddress} (key value : UInt256)
    (hacc : acc ≠ state.executionEnv.codeOwner) :
    account_changes_consistent dmin acc state.accountMap
      (Ethereum.State.sstore state key value).accountMap := by
  cases hfind : state.accountMap.get? state.executionEnv.codeOwner with
  | none =>
      simp [Ethereum.State.sstore, Ethereum.State.lookupAccount, hfind]
      exact account_changes_consistent_rfl acc
  | some owner =>
      simp [Ethereum.State.sstore, Ethereum.State.lookupAccount,
        Ethereum.State.setAccount, Ethereum.State.addAccessedStorageKey, hfind]
      split
      · exact account_changes_consistent_insert_ne acc state.executionEnv.codeOwner _ _ hacc
      · exact account_changes_consistent_insert_ne acc state.executionEnv.codeOwner _ _ hacc

lemma tstore_account_changes_consistent_ne
    {state : State} {acc : AccountAddress} (key value : UInt256)
    (hacc : acc ≠ state.executionEnv.codeOwner) :
    account_changes_consistent dmin acc state.accountMap
      (Ethereum.State.tstore state key value).accountMap := by
  cases hfind : state.accountMap.get? state.executionEnv.codeOwner with
  | none =>
      simp [Ethereum.State.tstore, Ethereum.State.lookupAccount, hfind]
      exact account_changes_consistent_rfl acc
  | some owner =>
      simp [Ethereum.State.tstore, Ethereum.State.lookupAccount,
        Ethereum.State.updateAccount, hfind]
      exact account_changes_consistent_insert_ne acc state.executionEnv.codeOwner _ _ hacc

lemma binaryStateOp_account_changes_consistent
    {op : State → UInt256 → UInt256 → State} {state state' : State} {acc : AccountAddress}
    (hop : ∀ a b, account_changes_consistent dmin acc state.accountMap (op state a b).accountMap)
    (h : binaryStateOp op state = .ok state') :
    account_changes_consistent dmin acc state.accountMap state'.accountMap := by
  unfold binaryStateOp at h
  split at h <;> try contradiction
  injection h with hstate
  rw [← hstate]
  exact hop _ _

lemma dup_accountMap_eq
    {n : Nat} {state state' : State}
    (h : dup n state = .ok state') :
    state'.accountMap = state.accountMap := by
  unfold dup at h
  by_cases hlen : (List.take n state.machineState.stack).length = n
  · rw [if_pos hlen] at h
    injection h with hstate
    rw [← hstate]
    simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC]
  · rw [if_neg hlen] at h
    contradiction

lemma swap_accountMap_eq
    {n : Nat} {state state' : State}
    (h : swap n state = .ok state') :
    state'.accountMap = state.accountMap := by
  unfold swap at h
  by_cases hlen : (List.take (n + 1) state.machineState.stack).length = n + 1
  · rw [if_pos hlen] at h
    injection h with hstate
    rw [← hstate]
    simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC]
  · rw [if_neg hlen] at h
    contradiction

lemma logOp_accountMap_eq
    {μ₀ μ₁ : UInt256} {topics : Array UInt256} {state : State} :
    (logOp μ₀ μ₁ topics state).accountMap = state.accountMap := by
  simp [logOp]

lemma evmLogOp_accountMap_eq
    {μ₀ μ₁ : UInt256} {topics : Array UInt256} {state : State} :
    (evmLogOp state μ₀ μ₁ topics).accountMap = state.accountMap := by
  simp [evmLogOp, logOp_accountMap_eq]

lemma step_stoparith_accountMap_eq
    {op : Operation.SAOp} {gasCost : Nat} {arg : Option (UInt256 × Nat)}
    {state state' : State}
    (h : step fork gasCost (.StopArith op, arg) state = .ok state') :
    state'.accountMap = state.accountMap := by
  cases op with
  | STOP =>
      simp [step] at h
      rw [← h]
  | ADD =>
      simp [step] at h
      have hm := execBinOp_accountMap_eq h
      simpa using hm
  | MUL =>
      simp [step] at h
      have hm := execBinOp_accountMap_eq h
      simpa using hm
  | SUB =>
      simp [step] at h
      have hm := execBinOp_accountMap_eq h
      simpa using hm
  | DIV =>
      simp [step] at h
      have hm := execBinOp_accountMap_eq h
      simpa using hm
  | SDIV =>
      simp [step] at h
      have hm := execBinOp_accountMap_eq h
      simpa using hm
  | MOD =>
      simp [step] at h
      have hm := execBinOp_accountMap_eq h
      simpa using hm
  | SMOD =>
      simp [step] at h
      have hm := execBinOp_accountMap_eq h
      simpa using hm
  | ADDMOD =>
      simp [step] at h
      have hm := execTriOp_accountMap_eq h
      simpa using hm
  | MULMOD =>
      simp [step] at h
      have hm := execTriOp_accountMap_eq h
      simpa using hm
  | EXP =>
      simp [step] at h
      have hm := execBinOp_accountMap_eq h
      simpa using hm
  | SIGNEXTEND =>
      simp [step] at h
      have hm := execBinOp_accountMap_eq h
      simpa using hm

lemma step_compbit_accountMap_eq
    {op : Operation.CBLOp} {gasCost : Nat} {arg : Option (UInt256 × Nat)}
    {state state' : State}
    (h : step fork gasCost (.CompBit op, arg) state = .ok state') :
    state'.accountMap = state.accountMap := by
  cases op <;> simp [step] at h <;> (try split at h) <;>
    first
    | (have hm := execBinOp_accountMap_eq h; simpa using hm)
    | (have hm := execUnOp_accountMap_eq h; simpa using hm)
    | cases h

lemma step_keccak_accountMap_eq
    {op : Operation.KOp} {gasCost : Nat} {arg : Option (UInt256 × Nat)}
    {state state' : State}
    (h : step fork gasCost (.Keccak op, arg) state = .ok state') :
    state'.accountMap = state.accountMap := by
  cases op
  simp [step] at h
  have hm := binaryMachineStateOp'_accountMap_eq h
  simpa using hm

lemma step_env_accountMap_eq
    {op : Operation.EOp} {gasCost : Nat} {arg : Option (UInt256 × Nat)}
    {state state' : State}
    (h : step fork gasCost (.Env op, arg) state = .ok state') :
    state'.accountMap = state.accountMap := by
  cases op <;> simp [step] at h
  · have hm := executionEnvOp_accountMap_eq h; simpa using hm
  · have hm := unaryStateOp_accountMap_eq
      (f := Ethereum.State.balance)
      (by intro s v; simp [Ethereum.State.balance, Ethereum.State.addAccessedAccount])
      h
    simpa using hm
  · have hm := executionEnvOp_accountMap_eq h; simpa using hm
  · have hm := executionEnvOp_accountMap_eq h; simpa using hm
  · have hm := executionEnvOp_accountMap_eq h; simpa using hm
  · have hm := unaryStateOp_sameState_accountMap_eq h; simpa using hm
  · have hm := executionEnvOp_accountMap_eq h; simpa using hm
  · have hm := ternaryCopyOp_accountMap_eq calldatacopy_accountMap_eq h; simpa using hm
  · have hm := executionEnvOp_accountMap_eq h; simpa using hm
  · have hm := executionEnvOp_accountMap_eq h; simpa using hm
  · have hm := ternaryCopyOp_accountMap_eq codeCopy_accountMap_eq h; simpa using hm
  · have hm := unaryStateOp_accountMap_eq
      (f := Ethereum.State.extCodeSize)
      (by intro s v; simp [Ethereum.State.extCodeSize, Ethereum.State.addAccessedAccount])
      h
    simpa using hm
  · have hm := quaternaryCopyOp_accountMap_eq extCodeCopy'_accountMap_eq h; simpa using hm
  · have hm := machineStateOp_accountMap_eq h; simpa using hm
  · split at h <;> try contradiction
    injection h with hstate
    rw [← hstate]
    simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC]
  · have hm := unaryStateOp_accountMap_eq
      (f := Ethereum.State.extCodeHash)
      (by
        intro s v
        simp [Ethereum.State.extCodeHash, Ethereum.State.addAccessedAccount,
          Ethereum.State.lookupAccount]
        split <;> simp)
      h
    simpa using hm

lemma step_push_accountMap_eq
    {op : Operation.POp} {gasCost : Nat} {arg : Option (UInt256 × Nat)}
    {state state' : State}
    (h : step fork gasCost (.Push op, arg) state = .ok state') :
    state'.accountMap = state.accountMap := by
  cases op with
  | PUSH0 =>
      simp [step, Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC] at h
      rw [← h]
  | PUSH1 | PUSH2 | PUSH3 | PUSH4 | PUSH5 | PUSH6 | PUSH7 | PUSH8 | PUSH9 | PUSH10
  | PUSH11 | PUSH12 | PUSH13 | PUSH14 | PUSH15 | PUSH16 | PUSH17 | PUSH18 | PUSH19 | PUSH20
  | PUSH21 | PUSH22 | PUSH23 | PUSH24 | PUSH25 | PUSH26 | PUSH27 | PUSH28 | PUSH29 | PUSH30
  | PUSH31 | PUSH32 =>
      simp [step, Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC] at h
      split at h <;> try contradiction
      injection h with hstate
      rw [← hstate]

lemma step_dup_accountMap_eq
    {op : Operation.DOp} {gasCost : Nat} {arg : Option (UInt256 × Nat)}
    {state state' : State}
    (h : step fork gasCost (.Dup op, arg) state = .ok state') :
    state'.accountMap = state.accountMap := by
  cases op <;> simp [step] at h
  · have hm := dup_accountMap_eq h; simpa using hm
  · have hm := dup_accountMap_eq h; simpa using hm
  · have hm := dup_accountMap_eq h; simpa using hm
  · have hm := dup_accountMap_eq h; simpa using hm
  · have hm := dup_accountMap_eq h; simpa using hm
  · have hm := dup_accountMap_eq h; simpa using hm
  · have hm := dup_accountMap_eq h; simpa using hm
  · have hm := dup_accountMap_eq h; simpa using hm
  · have hm := dup_accountMap_eq h; simpa using hm
  · have hm := dup_accountMap_eq h; simpa using hm
  · have hm := dup_accountMap_eq h; simpa using hm
  · have hm := dup_accountMap_eq h; simpa using hm
  · have hm := dup_accountMap_eq h; simpa using hm
  · have hm := dup_accountMap_eq h; simpa using hm
  · have hm := dup_accountMap_eq h; simpa using hm
  · have hm := dup_accountMap_eq h; simpa using hm

lemma step_exchange_accountMap_eq
    {op : Operation.ExOp} {gasCost : Nat} {arg : Option (UInt256 × Nat)}
    {state state' : State}
    (h : step fork gasCost (.Exchange op, arg) state = .ok state') :
    state'.accountMap = state.accountMap := by
  cases op <;> simp [step] at h
  · have hm := swap_accountMap_eq h; simpa using hm
  · have hm := swap_accountMap_eq h; simpa using hm
  · have hm := swap_accountMap_eq h; simpa using hm
  · have hm := swap_accountMap_eq h; simpa using hm
  · have hm := swap_accountMap_eq h; simpa using hm
  · have hm := swap_accountMap_eq h; simpa using hm
  · have hm := swap_accountMap_eq h; simpa using hm
  · have hm := swap_accountMap_eq h; simpa using hm
  · have hm := swap_accountMap_eq h; simpa using hm
  · have hm := swap_accountMap_eq h; simpa using hm
  · have hm := swap_accountMap_eq h; simpa using hm
  · have hm := swap_accountMap_eq h; simpa using hm
  · have hm := swap_accountMap_eq h; simpa using hm
  · have hm := swap_accountMap_eq h; simpa using hm
  · have hm := swap_accountMap_eq h; simpa using hm
  · have hm := swap_accountMap_eq h; simpa using hm

lemma step_block_accountMap_eq
    {op : Operation.BOp} {gasCost : Nat} {arg : Option (UInt256 × Nat)}
    {state state' : State}
    (h : step fork gasCost (.Block op, arg) state = .ok state') :
    state'.accountMap = state.accountMap := by
  cases op <;> simp [step] at h
  · have hm := unaryStateOp_sameState_accountMap_eq h; simpa using hm
  · have hm := stateOp_accountMap_eq h; simpa using hm
  · have hm := stateOp_accountMap_eq h; simpa using hm
  · have hm := stateOp_accountMap_eq h; simpa using hm
  · have hm := executionEnvOp_accountMap_eq h; simpa using hm
  · have hm := stateOp_accountMap_eq h; simpa using hm
  · have hm := stateOp_accountMap_eq h; simpa using hm
  · have hm := stateOp_accountMap_eq h; simpa using hm
  · have hm := executionEnvOp_accountMap_eq h; simpa using hm
  · have hm := unaryExecutionEnvOp_accountMap_eq h; simpa using hm
  · have hm := executionEnvOp_accountMap_eq h; simpa using hm

lemma step_log_accountMap_eq
    {op : Operation.LOp} {gasCost : Nat} {arg : Option (UInt256 × Nat)}
    {state state' : State}
    (h : step fork gasCost (.Log op, arg) state = .ok state') :
    state'.accountMap = state.accountMap := by
  cases op <;>
    simp [step, log0Op, log1Op, log2Op, log3Op, log4Op, evmLogOp,
      Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC] at h
  all_goals
    repeat split at h <;> try contradiction
    injection h with hstate
    rw [← hstate]
    simp [logOp]

lemma step_stackmemflow_consistent_except_owner
    {op : Operation.SMSFOp} {gasCost : Nat} {arg : Option (UInt256 × Nat)}
    {state state' : State} {acc : AccountAddress}
    (hacc : acc ≠ state.executionEnv.codeOwner)
    (h : step fork gasCost (.StackMemFlow op, arg) state = .ok state') :
    account_changes_consistent dmin acc state.accountMap state'.accountMap := by
  cases op <;> simp [step] at h
  · split at h <;> try contradiction
    injection h with hstate
    rw [← hstate]
    exact account_changes_consistent_rfl acc
  · split at h <;> try contradiction
    injection h with hstate
    rw [← hstate]
    exact account_changes_consistent_rfl acc
  · have hm := binaryMachineStateOp_accountMap_eq h
    exact account_changes_consistent_of_accountMap_eq acc (by simpa using hm)
  · have hm := unaryStateOp_accountMap_eq
      (f := Ethereum.State.sload)
      (by
        intro s v
        simp [Ethereum.State.sload, Ethereum.State.addAccessedStorageKey,
          Ethereum.State.lookupAccount])
      h
    exact account_changes_consistent_of_accountMap_eq acc (by simpa using hm)
  · have hloc := binaryStateOp_account_changes_consistent (dmin := dmin)
      (op := Ethereum.State.sstore) (acc := acc)
      (hop := fun a b => sstore_account_changes_consistent_ne a b (by simpa using hacc))
      h
    simpa using hloc
  · have hm := binaryMachineStateOp_accountMap_eq h
    exact account_changes_consistent_of_accountMap_eq acc (by simpa using hm)
  · split at h <;> try contradiction
    injection h with hstate
    rw [← hstate]
    exact account_changes_consistent_rfl acc
  · split at h <;> try contradiction
    injection h with hstate
    rw [← hstate]
    exact account_changes_consistent_rfl acc
  · rw [← h]
    simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC]
    exact account_changes_consistent_rfl acc
  · have hm := machineStateOp_accountMap_eq h
    exact account_changes_consistent_of_accountMap_eq acc (by simpa using hm)
  · have hm := machineStateOp_accountMap_eq h
    exact account_changes_consistent_of_accountMap_eq acc (by simpa using hm)
  · rw [← h]
    simp [Ethereum.State.incrPC]
    exact account_changes_consistent_rfl acc
  · have hm := unaryStateOp_accountMap_eq
      (f := Ethereum.State.tload)
      (by intro s v; simp [Ethereum.State.tload])
      h
    exact account_changes_consistent_of_accountMap_eq acc (by simpa using hm)
  · have hloc := binaryStateOp_account_changes_consistent (dmin := dmin)
      (op := Ethereum.State.tstore) (acc := acc)
      (hop := fun a b => tstore_account_changes_consistent_ne a b (by simpa using hacc))
      h
    simpa using hloc
  · have hm := ternaryMachineStateOp_accountMap_eq h
    exact account_changes_consistent_of_accountMap_eq acc (by simpa using hm)

lemma step_system_consistent_except_owner_max_depth
    {op : Operation.SOp} {gasCost : Nat} {arg : Option (UInt256 × Nat)}
    {state state' : State} {acc : AccountAddress}
    (hdepth : state.executionEnv.depth = 1024)
    (hacc : acc ≠ state.executionEnv.codeOwner)
    (h : step fork gasCost (.System op, arg) state = .ok state') :
    account_changes_consistent dmin acc state.accountMap state'.accountMap := by
  cases op
  · simp [step, bind, Except.bind] at h
    repeat (first | simp at h | split at h)
    rename_i _ _ _ _ vCreate hCreate
    rcases vCreate with ⟨_, createdState⟩
    have hm := create_accountMap_eq_at_max_depth (by simp [hdepth]) hCreate
    rw [← h]
    simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC]
    exact account_changes_consistent_of_accountMap_eq acc (by simpa using hm)
  · simp [step, call, hdepth, bind, Except.bind] at h
    repeat split at h <;> try contradiction
    injection h with hstate
    rw [← hstate]
    simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC]
    exact account_changes_consistent_rfl acc
  · simp [step, call, hdepth, bind, Except.bind] at h
    repeat split at h <;> try contradiction
    injection h with hstate
    rw [← hstate]
    simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC]
    exact account_changes_consistent_rfl acc
  · simp [step] at h
    have hm := binaryMachineStateOp_accountMap_eq h
    exact account_changes_consistent_of_accountMap_eq acc (by simpa using hm)
  · simp [step, call, hdepth, bind, Except.bind] at h
    repeat split at h <;> try contradiction
    injection h with hstate
    rw [← hstate]
    simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC]
    exact account_changes_consistent_rfl acc
  · simp [step, bind, Except.bind] at h
    repeat (first | simp at h | split at h)
    rename_i _ _ _ _ vCreate hCreate
    rcases vCreate with ⟨_, createdState⟩
    have hm := create_accountMap_eq_at_max_depth (by simp [hdepth]) hCreate
    rw [← h]
    simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC]
    exact account_changes_consistent_of_accountMap_eq acc (by simpa using hm)
  · simp [step, call, hdepth, bind, Except.bind] at h
    repeat split at h <;> try contradiction
    injection h with hstate
    rw [← hstate]
    simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC]
    exact account_changes_consistent_rfl acc
  · simp [step] at h
    have hm := binaryMachineStateOp_accountMap_eq h
    exact account_changes_consistent_of_accountMap_eq acc (by simpa using hm)
  · simp [step] at h
  · simp [step, Ethereum.State.lookupAccount] at h
    cases hpop : state.machineState.stack.pop with
    | none =>
        simp [hpop] at h
    | some popped =>
        rcases popped with ⟨stack, targetWord⟩
        let target : AccountAddress := AccountAddress.ofUInt256 targetWord
        by_cases hcreated : state.executionEnv.codeOwner ∈ state.substate.createdAccounts
        · cases howner : state.accountMap.get? state.executionEnv.codeOwner with
          | none =>
              simp [hpop, hcreated, howner] at h
              rw [← h]
              simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC]
              exact account_changes_consistent_rfl acc
          | some ownerAcc =>
              cases htarget : state.accountMap.get? target with
              | none =>
                  by_cases hzero : ownerAcc.balance = ({ val := 0 } : UInt256)
                  · simp [hpop, hcreated, howner, hzero] at h
                    rw [← h]
                    simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC,
                      target, htarget]
                    exact account_changes_consistent_rfl acc
                  · simp [hpop, hcreated, howner, hzero] at h
                    rw [← h]
                    simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC,
                      target, htarget]
                    exact account_changes_consistent_insert_fresh_then_insert_ne
                      acc target state.executionEnv.codeOwner state.accountMap
                      ({(default : Account) with balance := ownerAcc.balance})
                      ({ownerAcc with balance := { val := 0 }})
                      htarget hacc
              | some targetAcc =>
                  by_cases hsame : target = state.executionEnv.codeOwner
                  · simp [hpop, hcreated, howner] at h
                    rw [← h]
                    have htargetAcc : ownerAcc = targetAcc := by
                      simpa [hsame, howner] using htarget
                    subst targetAcc
                    simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC,
                      target, howner, hsame]
                    have h₁ := account_changes_consistent_insert_ne (dmin := dmin)
                      acc state.executionEnv.codeOwner state.accountMap
                      ({ownerAcc with balance := { val := 0 }}) hacc
                    have h₂ := account_changes_consistent_insert_ne (dmin := dmin)
                      acc state.executionEnv.codeOwner
                      (state.accountMap.insert state.executionEnv.codeOwner
                        {ownerAcc with balance := { val := 0 }})
                      ({ownerAcc with balance := { val := 0 }}) hacc
                    exact account_changes_consistent_trans h₁ h₂
                  · simp [hpop, hcreated, howner] at h
                    rw [← h]
                    simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC,
                      target, htarget, hsame]
                    have hpre := account_changes_consistent_sendEth_prelude (dmin := dmin)
                      acc target state.executionEnv.codeOwner ownerAcc.balance true state.accountMap
                    rw [sendEth_true_get?_some_get?_some_ne
                      target state.executionEnv.codeOwner ownerAcc.balance state.accountMap
                      targetAcc ownerAcc htarget howner hsame] at hpre
                    simpa using hpre
        · cases howner : state.accountMap.get? state.executionEnv.codeOwner with
          | none =>
              simp [hpop, hcreated, howner] at h
              rw [← h]
              simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC]
              exact account_changes_consistent_rfl acc
          | some ownerAcc =>
              cases htarget : state.accountMap.get? target with
              | none =>
                  by_cases hzero : ownerAcc.balance = ({ val := 0 } : UInt256)
                  · simp [hpop, hcreated, howner, hzero] at h
                    rw [← h]
                    simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC,
                      target, htarget]
                    exact account_changes_consistent_rfl acc
                  · simp [hpop, hcreated, howner, hzero] at h
                    rw [← h]
                    simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC,
                      target, htarget]
                    exact account_changes_consistent_insert_fresh_then_insert_ne
                      acc target state.executionEnv.codeOwner state.accountMap
                      ({(default : Account) with balance := ownerAcc.balance})
                      ({ownerAcc with balance := { val := 0 }})
                      htarget hacc
              | some targetAcc =>
                  by_cases hsame : target = state.executionEnv.codeOwner
                  · simp [hpop, hcreated, howner] at h
                    rw [← h]
                    simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC,
                      target, howner, hsame]
                    exact account_changes_consistent_rfl acc
                  · simp [hpop, hcreated, howner] at h
                    rw [← h]
                    simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC,
                      target, htarget, hsame]
                    have hpre := account_changes_consistent_sendEth_prelude (dmin := dmin)
                      acc target state.executionEnv.codeOwner ownerAcc.balance true state.accountMap
                    rw [sendEth_true_get?_some_get?_some_ne
                      target state.executionEnv.codeOwner ownerAcc.balance state.accountMap
                      targetAcc ownerAcc htarget howner hsame] at hpre
                    simpa using hpre

set_option maxHeartbeats 1000000 in
lemma step_system_consistent_except_owner_succ_depth
    [Fact (dmin + n ≤ 1024)]
    {op : Operation.SOp} {gasCost : Nat} {arg : Option (UInt256 × Nat)}
    {state state' : State} {acc : AccountAddress}
    (hdepth : 1024 - state.executionEnv.depth.val = n + 1)
    (ihTheta : ∀ fork σ σ₀ A s o r c g p v v' d (e : Fin 1025) H
        (blobVersionedHashesᵢ : List ByteArray) (blocksᵢ : ProcessedBlocks) w
        σ' g' A' z o',
        1024 - e.val = n →
          Θ fork σ σ₀ A s o r c g p v v' d e H blobVersionedHashesᵢ blocksᵢ w =
            (σ', g', A', z, o') →
          acc ≠ r →
          account_changes_consistent dmin acc σ σ')
    (ihLambda : ∀ fork σ σ₀ A s o g p v i (e : Fin 1025) ζ H
        (blobVersionedHashesᵢ : List ByteArray) (blocksᵢ : ProcessedBlocks) w
        a σ' g' A' z o',
        1024 - e.val = n →
          Lambda fork σ σ₀ A s o g p v i e ζ H blobVersionedHashesᵢ blocksᵢ w =
            (a, σ', g', A', z, o') →
          account_changes_consistent dmin acc σ σ')
    (hacc : acc ≠ state.executionEnv.codeOwner)
    (h : step fork gasCost (.System op, arg) state = .ok state') :
    account_changes_consistent dmin acc state.accountMap state'.accountMap := by
  cases op
  · simp [step, bind, Except.bind] at h
    repeat (first | simp at h | split at h)
    rename_i _ _ _ _ vCreate hCreate
    rcases vCreate with ⟨_, createdState⟩
    rw [← h]
    simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC]
    exact account_changes_consistent_of_create_except_owner_succ_depth
      (evmState := {state with machineState :=
        {state.machineState with
          execLength := state.machineState.execLength + 1,
          gasAvailable := state.machineState.gasAvailable.subNat gasCost}})
      hdepth ihLambda hacc hCreate
  · simp [step, bind, Except.bind] at h
    split at h <;> try contradiction
    rename_i popped hpop
    rcases popped with ⟨stack, μ₀, μ₁, μ₂, μ₃, μ₄, μ₅, μ₆⟩
    split at h <;> try contradiction
    rename_i callResult hcall
    rcases callResult with ⟨x, callState⟩
    injection h with hstate
    rw [← hstate]
    simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC]
    by_cases hrecipient : acc = AccountAddress.ofUInt256 μ₁
    · exact account_changes_consistent_of_call_recipient_own_code_succ_depth
        (recipient := μ₁)
        (t := μ₁)
        (evmState := {state with
          machineState := {state.machineState with execLength := state.machineState.execLength + 1}})
        hdepth rfl hrecipient hcall
    · exact account_changes_consistent_of_call_except_recipient_succ_depth
        (n := n)
        (recipient := μ₁)
        (evmState := {state with
          machineState := {state.machineState with execLength := state.machineState.execLength + 1}})
        hdepth ihTheta hrecipient hcall
  · simp [step, bind, Except.bind] at h
    split at h <;> try contradiction
    rename_i popped hpop
    rcases popped with ⟨stack, μ₀, μ₁, μ₂, μ₃, μ₄, μ₅, μ₆⟩
    split at h <;> try contradiction
    rename_i callResult hcall
    rcases callResult with ⟨x, callState⟩
    injection h with hstate
    rw [← hstate]
    simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC]
    exact account_changes_consistent_of_call_except_recipient_succ_depth
      (n := n)
      (recipient := UInt256.ofNat ↑state.executionEnv.codeOwner)
      (evmState := {state with
        machineState := {state.machineState with execLength := state.machineState.execLength + 1}})
      hdepth ihTheta
      (by simpa [AccountAddress.ofUInt256_ofNat] using hacc)
      hcall
  · simp [step] at h
    have hm := binaryMachineStateOp_accountMap_eq h
    exact account_changes_consistent_of_accountMap_eq acc (by simpa using hm)
  · simp [step, bind, Except.bind] at h
    split at h <;> try contradiction
    rename_i popped hpop
    rcases popped with ⟨stack, μ₀, μ₁, μ₃, μ₄, μ₅, μ₆⟩
    split at h <;> try contradiction
    rename_i callResult hcall
    rcases callResult with ⟨x, callState⟩
    injection h with hstate
    rw [← hstate]
    simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC]
    exact account_changes_consistent_of_call_except_recipient_succ_depth
      (n := n)
      (recipient := UInt256.ofNat ↑state.executionEnv.codeOwner)
      (evmState := {state with
        machineState := {state.machineState with execLength := state.machineState.execLength + 1}})
      hdepth ihTheta
      (by simpa [AccountAddress.ofUInt256_ofNat] using hacc)
      hcall
  · simp [step, bind, Except.bind] at h
    repeat (first | simp at h | split at h)
    rename_i _ _ _ _ vCreate hCreate
    rcases vCreate with ⟨_, createdState⟩
    rw [← h]
    simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC]
    exact account_changes_consistent_of_create_except_owner_succ_depth
      (evmState := {state with machineState :=
        {state.machineState with
          execLength := state.machineState.execLength + 1,
          gasAvailable := state.machineState.gasAvailable.subNat gasCost}})
      hdepth ihLambda hacc hCreate
  · simp [step, bind, Except.bind] at h
    split at h <;> try contradiction
    rename_i popped hpop
    rcases popped with ⟨stack, μ₀, μ₁, μ₃, μ₄, μ₅, μ₆⟩
    split at h <;> try contradiction
    rename_i callResult hcall
    rcases callResult with ⟨x, callState⟩
    injection h with hstate
    rw [← hstate]
    simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC]
    by_cases hrecipient : acc = AccountAddress.ofUInt256 μ₁
    · exact account_changes_consistent_of_call_recipient_own_code_succ_depth
        (recipient := μ₁)
        (t := μ₁)
        (evmState := {state with
          machineState := {state.machineState with execLength := state.machineState.execLength + 1}})
        hdepth rfl hrecipient hcall
    · exact account_changes_consistent_of_call_except_recipient_succ_depth
        (n := n)
        (recipient := μ₁)
        (evmState := {state with
          machineState := {state.machineState with execLength := state.machineState.execLength + 1}})
        hdepth ihTheta hrecipient hcall
  · simp [step] at h
    have hm := binaryMachineStateOp_accountMap_eq h
    exact account_changes_consistent_of_accountMap_eq acc (by simpa using hm)
  · simp [step] at h
  · simp [step, Ethereum.State.lookupAccount] at h
    cases hpop : state.machineState.stack.pop with
    | none =>
        simp [hpop] at h
    | some popped =>
        rcases popped with ⟨stack, targetWord⟩
        let target : AccountAddress := AccountAddress.ofUInt256 targetWord
        by_cases hcreated : state.executionEnv.codeOwner ∈ state.substate.createdAccounts
        · cases howner : state.accountMap.get? state.executionEnv.codeOwner with
          | none =>
              simp [hpop, hcreated, howner] at h
              rw [← h]
              simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC]
              exact account_changes_consistent_rfl acc
          | some ownerAcc =>
              cases htarget : state.accountMap.get? target with
              | none =>
                  by_cases hzero : ownerAcc.balance = ({ val := 0 } : UInt256)
                  · simp [hpop, hcreated, howner, hzero] at h
                    rw [← h]
                    simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC,
                      target, htarget]
                    exact account_changes_consistent_rfl acc
                  · simp [hpop, hcreated, howner, hzero] at h
                    rw [← h]
                    simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC,
                      target, htarget]
                    exact account_changes_consistent_insert_fresh_then_insert_ne
                      acc target state.executionEnv.codeOwner state.accountMap
                      ({(default : Account) with balance := ownerAcc.balance})
                      ({ownerAcc with balance := { val := 0 }})
                      htarget hacc
              | some targetAcc =>
                  by_cases hsame : target = state.executionEnv.codeOwner
                  · simp [hpop, hcreated, howner] at h
                    rw [← h]
                    have htargetAcc : ownerAcc = targetAcc := by
                      simpa [hsame, howner] using htarget
                    subst targetAcc
                    simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC,
                      target, howner, hsame]
                    have h₁ := account_changes_consistent_insert_ne (dmin := dmin)
                      acc state.executionEnv.codeOwner state.accountMap
                      ({ownerAcc with balance := { val := 0 }}) hacc
                    have h₂ := account_changes_consistent_insert_ne (dmin := dmin)
                      acc state.executionEnv.codeOwner
                      (state.accountMap.insert state.executionEnv.codeOwner
                        {ownerAcc with balance := { val := 0 }})
                      ({ownerAcc with balance := { val := 0 }}) hacc
                    exact account_changes_consistent_trans h₁ h₂
                  · simp [hpop, hcreated, howner] at h
                    rw [← h]
                    simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC,
                      target, htarget, hsame]
                    have hpre := account_changes_consistent_sendEth_prelude (dmin := dmin)
                      acc target state.executionEnv.codeOwner ownerAcc.balance true state.accountMap
                    rw [sendEth_true_get?_some_get?_some_ne
                      target state.executionEnv.codeOwner ownerAcc.balance state.accountMap
                      targetAcc ownerAcc htarget howner hsame] at hpre
                    simpa using hpre
        · cases howner : state.accountMap.get? state.executionEnv.codeOwner with
          | none =>
              simp [hpop, hcreated, howner] at h
              rw [← h]
              simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC]
              exact account_changes_consistent_rfl acc
          | some ownerAcc =>
              cases htarget : state.accountMap.get? target with
              | none =>
                  by_cases hzero : ownerAcc.balance = ({ val := 0 } : UInt256)
                  · simp [hpop, hcreated, howner, hzero] at h
                    rw [← h]
                    simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC,
                      target, htarget]
                    exact account_changes_consistent_rfl acc
                  · simp [hpop, hcreated, howner, hzero] at h
                    rw [← h]
                    simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC,
                      target, htarget]
                    exact account_changes_consistent_insert_fresh_then_insert_ne
                      acc target state.executionEnv.codeOwner state.accountMap
                      ({(default : Account) with balance := ownerAcc.balance})
                      ({ownerAcc with balance := { val := 0 }})
                      htarget hacc
              | some targetAcc =>
                  by_cases hsame : target = state.executionEnv.codeOwner
                  · simp [hpop, hcreated, howner] at h
                    rw [← h]
                    simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC,
                      target, howner, hsame]
                    exact account_changes_consistent_rfl acc
                  · simp [hpop, hcreated, howner] at h
                    rw [← h]
                    simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC,
                      target, htarget, hsame]
                    have hpre := account_changes_consistent_sendEth_prelude (dmin := dmin)
                      acc target state.executionEnv.codeOwner ownerAcc.balance true state.accountMap
                    rw [sendEth_true_get?_some_get?_some_ne
                      target state.executionEnv.codeOwner ownerAcc.balance state.accountMap
                      targetAcc ownerAcc htarget howner hsame] at hpre
                    simpa using hpre

theorem account_changes_consistent_of_Z
    {op : Operation}
    {stateZ : State} {cost : Nat}
    (hZ : Z fork validJumps op state = .ok (stateZ, cost)) :
    account_changes_consistent dmin acc state.accountMap stateZ.accountMap := by
  unfold Z at hZ
  by_cases hδ : δ op = none
  · rw [if_pos hδ] at hZ
    contradiction
  rw [if_neg hδ] at hZ
  by_cases hstack : state.machineState.stack.length < (δ op).getD 0
  · rw [if_pos hstack] at hZ
    contradiction
  rw [if_neg hstack] at hZ
  by_cases hcost₁ : state.machineState.gasAvailable.toNat < memoryExpansionCost state op
  · rw [if_pos hcost₁] at hZ
    contradiction
  rw [if_neg hcost₁] at hZ
  set state₁ : State :=
    { state with machineState.gasAvailable :=
        state.machineState.gasAvailable.subNat (memoryExpansionCost state op) } with hstate₁
  by_cases hcost₂ : state₁.machineState.gasAvailable.toNat < C' fork state₁ op
  · rw [if_pos (by simpa [state₁] using hcost₂)] at hZ
    contradiction
  rw [if_neg (by simpa [state₁] using hcost₂)] at hZ
  by_cases hjump :
      op = Operation.JUMP ∧
        Z.notIn state₁.machineState.stack[0]? validJumps = true
  · rw [if_pos (by simpa [state₁] using hjump)] at hZ
    contradiction
  rw [if_neg (by simpa [state₁] using hjump)] at hZ
  by_cases hjumpi :
      op = Operation.JUMPI ∧
        state₁.machineState.stack[1]? ≠ some (⟨0⟩ : UInt256) ∧
        Z.notIn state₁.machineState.stack[0]? validJumps = true
  · rw [if_pos (by simpa [state₁] using hjumpi)] at hZ
    contradiction
  rw [if_neg (by simpa [state₁] using hjumpi)] at hZ
  by_cases hreturndata :
      op = Operation.RETURNDATACOPY ∧
        (state₁.machineState.stack.getD 1 ⟨0⟩).toNat
          + (state₁.machineState.stack.getD 2 ⟨0⟩).toNat
            > state₁.machineState.returnData.size
  · rw [if_pos (by simpa [state₁] using hreturndata)] at hZ
    contradiction
  rw [if_neg (by simpa [state₁] using hreturndata)] at hZ
  by_cases hstackover :
      state₁.machineState.stack.length - (δ op).getD 0 + (α op).getD 0 > 1024
  · rw [if_pos (by simpa [state₁] using hstackover)] at hZ
    contradiction
  rw [if_neg (by simpa [state₁] using hstackover)] at hZ
  by_cases hstatic :
      (¬ state₁.executionEnv.perm) ∧
        (op ∈ [.CREATE, .CREATE2, .SSTORE, .SELFDESTRUCT, .LOG0, .LOG1, .LOG2, .LOG3, .LOG4, .TSTORE] ∨
          (op = .CALL ∧ state₁.machineState.stack[2]? ≠ some ⟨0⟩))
  · rw [if_pos (by simpa [state₁] using hstatic)] at hZ
    contradiction
  rw [if_neg (by simpa [state₁] using hstatic)] at hZ
  by_cases hsstore :
      (op = .SSTORE) ∧ state₁.machineState.gasAvailable.toNat ≤ GasConstants.Gcallstipend
  · rw [if_pos (by simpa [state₁] using hsstore)] at hZ
    contradiction
  rw [if_neg (by simpa [state₁] using hsstore)] at hZ
  by_cases hcreate :
      op.isCreate ∧ state₁.machineState.stack.getD 2 ⟨0⟩ > ⟨49152⟩
  · rw [if_pos (by simpa [state₁] using hcreate)] at hZ
    contradiction
  rw [if_neg (by simpa [state₁] using hcreate)] at hZ
  simp at hZ
  rcases hZ with ⟨hstate, _hcost⟩
  rw [← hstate]
  simp [state₁]
  exact account_changes_consistent_rfl acc

theorem Z_executionEnv_eq
    {op : Operation}
    {stateZ : State} {cost : Nat}
    (hZ : Z fork validJumps op state = .ok (stateZ, cost)) :
    stateZ.executionEnv = state.executionEnv := by
  unfold Z at hZ
  by_cases hδ : δ op = none
  · rw [if_pos hδ] at hZ
    contradiction
  rw [if_neg hδ] at hZ
  by_cases hstack : state.machineState.stack.length < (δ op).getD 0
  · rw [if_pos hstack] at hZ
    contradiction
  rw [if_neg hstack] at hZ
  by_cases hcost₁ : state.machineState.gasAvailable.toNat < memoryExpansionCost state op
  · rw [if_pos hcost₁] at hZ
    contradiction
  rw [if_neg hcost₁] at hZ
  set state₁ : State :=
    { state with machineState.gasAvailable :=
        state.machineState.gasAvailable.subNat (memoryExpansionCost state op) } with hstate₁
  by_cases hcost₂ : state₁.machineState.gasAvailable.toNat < C' fork state₁ op
  · rw [if_pos (by simpa [state₁] using hcost₂)] at hZ
    contradiction
  rw [if_neg (by simpa [state₁] using hcost₂)] at hZ
  by_cases hjump :
      op = Operation.JUMP ∧
        Z.notIn state₁.machineState.stack[0]? validJumps = true
  · rw [if_pos (by simpa [state₁] using hjump)] at hZ
    contradiction
  rw [if_neg (by simpa [state₁] using hjump)] at hZ
  by_cases hjumpi :
      op = Operation.JUMPI ∧
        state₁.machineState.stack[1]? ≠ some (⟨0⟩ : UInt256) ∧
        Z.notIn state₁.machineState.stack[0]? validJumps = true
  · rw [if_pos (by simpa [state₁] using hjumpi)] at hZ
    contradiction
  rw [if_neg (by simpa [state₁] using hjumpi)] at hZ
  by_cases hreturndata :
      op = Operation.RETURNDATACOPY ∧
        (state₁.machineState.stack.getD 1 ⟨0⟩).toNat
          + (state₁.machineState.stack.getD 2 ⟨0⟩).toNat
            > state₁.machineState.returnData.size
  · rw [if_pos (by simpa [state₁] using hreturndata)] at hZ
    contradiction
  rw [if_neg (by simpa [state₁] using hreturndata)] at hZ
  by_cases hstackover :
      state₁.machineState.stack.length - (δ op).getD 0 + (α op).getD 0 > 1024
  · rw [if_pos (by simpa [state₁] using hstackover)] at hZ
    contradiction
  rw [if_neg (by simpa [state₁] using hstackover)] at hZ
  by_cases hstatic :
      (¬ state₁.executionEnv.perm) ∧
        (op ∈ [.CREATE, .CREATE2, .SSTORE, .SELFDESTRUCT, .LOG0, .LOG1, .LOG2, .LOG3, .LOG4, .TSTORE] ∨
          (op = .CALL ∧ state₁.machineState.stack[2]? ≠ some ⟨0⟩))
  · rw [if_pos (by simpa [state₁] using hstatic)] at hZ
    contradiction
  rw [if_neg (by simpa [state₁] using hstatic)] at hZ
  by_cases hsstore :
      (op = .SSTORE) ∧ state₁.machineState.gasAvailable.toNat ≤ GasConstants.Gcallstipend
  · rw [if_pos (by simpa [state₁] using hsstore)] at hZ
    contradiction
  rw [if_neg (by simpa [state₁] using hsstore)] at hZ
  by_cases hcreate :
      op.isCreate ∧ state₁.machineState.stack.getD 2 ⟨0⟩ > ⟨49152⟩
  · rw [if_pos (by simpa [state₁] using hcreate)] at hZ
    contradiction
  rw [if_neg (by simpa [state₁] using hcreate)] at hZ
  simp at hZ
  rcases hZ with ⟨hstate, _hcost⟩
  rw [← hstate]

lemma Xstep_executionEnv_eq
    {state state' : State} {ret : Option (HaltCause × ByteArray)}
    (hstep : Xstep fork validJumps state = .ok (state', ret)) :
    state'.executionEnv = state.executionEnv := by
  have h := hstep
  simp [Xstep] at h
  split at h
  · contradiction
  · split at h
    · simp [bind, Except.bind] at h
      split at h
      · contradiction
      · split at h <;>
          (simp at h
           simpa using congrArg (fun st : State => st.executionEnv) (And.left h).symm)
    · simp [bind, Except.bind] at h
      split at h
      · contradiction
      · split at h
        · simp at h
          simpa using congrArg (fun st : State => st.executionEnv) (And.left h).symm
        · split at h <;>
            (simp at h
             simpa using congrArg (fun st : State => st.executionEnv) (And.left h).symm)

theorem account_changes_consistent_except_owner_of_step_max_depth :
    ∀ gasCost instr state state',
    state.executionEnv.depth = 1024 →
    step fork gasCost instr state = .ok state' →
    ∀ acc, acc ≠ state.executionEnv.codeOwner →
      account_changes_consistent dmin acc state.accountMap state'.accountMap
    := by
  intros gasCost instr state state' hdepth hstep acc hacc
  rcases instr with ⟨op, arg⟩
  cases op with
  | StopArith op =>
      exact account_changes_consistent_of_accountMap_eq acc
        (step_stoparith_accountMap_eq (op := op) (gasCost := gasCost) (arg := arg) hstep)
  | CompBit op =>
      exact account_changes_consistent_of_accountMap_eq acc
        (step_compbit_accountMap_eq (op := op) (gasCost := gasCost) (arg := arg) hstep)
  | Keccak op =>
      exact account_changes_consistent_of_accountMap_eq acc
        (step_keccak_accountMap_eq (op := op) (gasCost := gasCost) (arg := arg) hstep)
  | Env op =>
      exact account_changes_consistent_of_accountMap_eq acc
        (step_env_accountMap_eq (op := op) (gasCost := gasCost) (arg := arg) hstep)
  | Block op =>
      exact account_changes_consistent_of_accountMap_eq acc
        (step_block_accountMap_eq (op := op) (gasCost := gasCost) (arg := arg) hstep)
  | StackMemFlow op =>
      exact step_stackmemflow_consistent_except_owner
        (op := op) (gasCost := gasCost) (arg := arg) hacc hstep
  | Push op =>
      exact account_changes_consistent_of_accountMap_eq acc
        (step_push_accountMap_eq (op := op) (gasCost := gasCost) (arg := arg) hstep)
  | Dup op =>
      exact account_changes_consistent_of_accountMap_eq acc
        (step_dup_accountMap_eq (op := op) (gasCost := gasCost) (arg := arg) hstep)
  | Exchange op =>
      exact account_changes_consistent_of_accountMap_eq acc
        (step_exchange_accountMap_eq (op := op) (gasCost := gasCost) (arg := arg) hstep)
  | Log op =>
      exact account_changes_consistent_of_accountMap_eq acc
        (step_log_accountMap_eq (op := op) (gasCost := gasCost) (arg := arg) hstep)
  | System op =>
      exact step_system_consistent_except_owner_max_depth
        (op := op) (gasCost := gasCost) (arg := arg) hdepth hacc hstep

theorem account_changes_consistent_except_owner_of_step_succ_depth
    [Fact (dmin + n ≤ 1024)] :
    ∀ gasCost instr state state' acc,
    (1024 - state.executionEnv.depth.val) = n + 1 →
    (ihTheta : ∀ fork σ σ₀ A s o r c g p v v' d (e : Fin 1025) H
        (blobVersionedHashesᵢ : List ByteArray) (blocksᵢ : ProcessedBlocks) w
        σ' g' A' z o',
        1024 - e.val = n →
          Θ fork σ σ₀ A s o r c g p v v' d e H blobVersionedHashesᵢ blocksᵢ w =
            (σ', g', A', z, o') →
          acc ≠ r →
          account_changes_consistent dmin acc σ σ') →
    (ihLambda : ∀ fork σ σ₀ A s o g p v i (e : Fin 1025) ζ H
        (blobVersionedHashesᵢ : List ByteArray) (blocksᵢ : ProcessedBlocks) w
        a σ' g' A' z o',
        1024 - e.val = n →
          Lambda fork σ σ₀ A s o g p v i e ζ H blobVersionedHashesᵢ blocksᵢ w =
            (a, σ', g', A', z, o') →
          account_changes_consistent dmin acc σ σ') →
    step fork gasCost instr state = .ok state' →
    acc ≠ state.executionEnv.codeOwner →
    account_changes_consistent dmin acc state.accountMap state'.accountMap
    := by
  intros gasCost instr state state' acc hdepth ihTheta ihLambda hstep hacc
  rcases instr with ⟨op, arg⟩
  cases op with
  | StopArith op =>
      exact account_changes_consistent_of_accountMap_eq acc
        (step_stoparith_accountMap_eq (op := op) (gasCost := gasCost) (arg := arg) hstep)
  | CompBit op =>
      exact account_changes_consistent_of_accountMap_eq acc
        (step_compbit_accountMap_eq (op := op) (gasCost := gasCost) (arg := arg) hstep)
  | Keccak op =>
      exact account_changes_consistent_of_accountMap_eq acc
        (step_keccak_accountMap_eq (op := op) (gasCost := gasCost) (arg := arg) hstep)
  | Env op =>
      exact account_changes_consistent_of_accountMap_eq acc
        (step_env_accountMap_eq (op := op) (gasCost := gasCost) (arg := arg) hstep)
  | Block op =>
      exact account_changes_consistent_of_accountMap_eq acc
        (step_block_accountMap_eq (op := op) (gasCost := gasCost) (arg := arg) hstep)
  | StackMemFlow op =>
      exact step_stackmemflow_consistent_except_owner
        (op := op) (gasCost := gasCost) (arg := arg) hacc hstep
  | Push op =>
      exact account_changes_consistent_of_accountMap_eq acc
        (step_push_accountMap_eq (op := op) (gasCost := gasCost) (arg := arg) hstep)
  | Dup op =>
      exact account_changes_consistent_of_accountMap_eq acc
        (step_dup_accountMap_eq (op := op) (gasCost := gasCost) (arg := arg) hstep)
  | Exchange op =>
      exact account_changes_consistent_of_accountMap_eq acc
        (step_exchange_accountMap_eq (op := op) (gasCost := gasCost) (arg := arg) hstep)
  | Log op =>
      exact account_changes_consistent_of_accountMap_eq acc
        (step_log_accountMap_eq (op := op) (gasCost := gasCost) (arg := arg) hstep)
  | System op =>
      exact step_system_consistent_except_owner_succ_depth
        (op := op) (gasCost := gasCost) (arg := arg)
        hdepth ihTheta ihLambda hacc hstep

theorem account_changes_consistent_except_owner_of_Xstep_max_depth :
    ∀ state state' ret,
    state.executionEnv.depth = 1024 →
    Xstep fork validJumps state = .ok (state', ret) →
    ∀ acc, acc ≠ state.executionEnv.codeOwner →
      account_changes_consistent dmin acc state.accountMap state'.accountMap
    := by
  intros state state' ret hdepth hXstep acc hacc
  set instr : Operation × Option (UInt256 × Nat) :=
    decode state.executionEnv.code state.machineState.pc |>.getD (.STOP, .none) with hinstr
  rcases instr with ⟨op, arg⟩
  simp [Xstep, ← hinstr] at hXstep
  split at hXstep
  · contradiction
  · rename_i stateZ cost hZ
    simp [bind, Except.bind] at hXstep
    split at hXstep
    · contradiction
    · rename_i stepped hStep
      have hZ' : Z fork validJumps op state = .ok (stateZ, cost) := by
        simpa [← hinstr] using hZ
      have hStep' :
          step fork cost (op, arg)
            { stateZ with executionEnv.depth := state.executionEnv.depth } = .ok stepped := by
        simpa [← hinstr] using hStep
      have hZLoc :
          account_changes_consistent dmin acc state.accountMap stateZ.accountMap :=
        account_changes_consistent_of_Z (validJumps := validJumps)
          (state := state) (op := op) hZ'
      have hZEnv : stateZ.executionEnv = state.executionEnv :=
        Z_executionEnv_eq (validJumps := validJumps) (state := state) (op := op) hZ'
      have hStepLoc :
          account_changes_consistent dmin acc
            ({ stateZ with executionEnv.depth := state.executionEnv.depth }).accountMap
            stepped.accountMap :=
        account_changes_consistent_except_owner_of_step_max_depth
          cost (op, arg) { stateZ with executionEnv.depth := state.executionEnv.depth } stepped
          (by simp [hdepth])
          hStep' acc
          (by simpa [hZEnv] using hacc)
      have hprefix :
          account_changes_consistent dmin acc state.accountMap stepped.accountMap := by
        exact account_changes_consistent_trans hZLoc (by simpa using hStepLoc)
      repeat split at hXstep
      all_goals
        try contradiction
        try
          injection hXstep with hpair
          have hstateEq : { stepped with executionEnv := state.executionEnv } = state' :=
            congrArg Prod.fst hpair
          rw [← hstateEq]
          simpa using hprefix
        try
          split at hXstep
          · injection hXstep with hpair
            have hstateEq : { stepped with executionEnv := state.executionEnv } = state' :=
              congrArg Prod.fst hpair
            rw [← hstateEq]
            simpa using hprefix
          · injection hXstep with hpair
            have hstateEq : { stepped with executionEnv := state.executionEnv } = state' :=
              congrArg Prod.fst hpair
            rw [← hstateEq]
            simpa using hprefix

theorem account_changes_consistent_except_owner_of_Xstep_succ_depth
    [Fact (dmin + n ≤ 1024)] :
    ∀ state state' ret acc,
    (1024 - state.executionEnv.depth.val) = n + 1 →
    (ihTheta : ∀ fork σ σ₀ A s o r c g p v v' d (e : Fin 1025) H
        (blobVersionedHashesᵢ : List ByteArray) (blocksᵢ : ProcessedBlocks) w
        σ' g' A' z o',
        1024 - e.val = n →
          Θ fork σ σ₀ A s o r c g p v v' d e H blobVersionedHashesᵢ blocksᵢ w =
            (σ', g', A', z, o') →
          acc ≠ r →
          account_changes_consistent dmin acc σ σ') →
    (ihLambda : ∀ fork σ σ₀ A s o g p v i (e : Fin 1025) ζ H
        (blobVersionedHashesᵢ : List ByteArray) (blocksᵢ : ProcessedBlocks) w
        a σ' g' A' z o',
        1024 - e.val = n →
          Lambda fork σ σ₀ A s o g p v i e ζ H blobVersionedHashesᵢ blocksᵢ w =
            (a, σ', g', A', z, o') →
          account_changes_consistent dmin acc σ σ') →
    Xstep fork validJumps state = .ok (state', ret) →
    acc ≠ state.executionEnv.codeOwner →
    account_changes_consistent dmin acc state.accountMap state'.accountMap
    := by
  intros state state' ret acc hdepth ihTheta ihLambda hXstep hacc
  set instr : Operation × Option (UInt256 × Nat) :=
    decode state.executionEnv.code state.machineState.pc |>.getD (.STOP, .none) with hinstr
  rcases instr with ⟨op, arg⟩
  simp [Xstep, ← hinstr] at hXstep
  split at hXstep
  · contradiction
  · rename_i stateZ cost hZ
    simp [bind, Except.bind] at hXstep
    split at hXstep
    · contradiction
    · rename_i stepped hStep
      have hZ' : Z fork validJumps op state = .ok (stateZ, cost) := by
        simpa [← hinstr] using hZ
      have hStep' :
          step fork cost (op, arg)
            { stateZ with executionEnv.depth := state.executionEnv.depth } = .ok stepped := by
        simpa [← hinstr] using hStep
      have hZLoc :
          account_changes_consistent dmin acc state.accountMap stateZ.accountMap :=
        account_changes_consistent_of_Z (validJumps := validJumps)
          (state := state) (op := op) hZ'
      have hZEnv : stateZ.executionEnv = state.executionEnv :=
        Z_executionEnv_eq (validJumps := validJumps) (state := state) (op := op) hZ'
      have hStepLoc :
          account_changes_consistent dmin acc
            ({ stateZ with executionEnv.depth := state.executionEnv.depth }).accountMap
            stepped.accountMap :=
        account_changes_consistent_except_owner_of_step_succ_depth
          (n := n)
          cost (op, arg) { stateZ with executionEnv.depth := state.executionEnv.depth } stepped acc
          (by simp [hdepth])
          ihTheta
          ihLambda
          hStep'
          (by simpa [hZEnv] using hacc)
      have hprefix :
          account_changes_consistent dmin acc state.accountMap stepped.accountMap := by
        exact account_changes_consistent_trans hZLoc (by simpa using hStepLoc)
      repeat split at hXstep
      all_goals
        try contradiction
        try
          injection hXstep with hpair
          have hstateEq : { stepped with executionEnv := state.executionEnv } = state' :=
            congrArg Prod.fst hpair
          rw [← hstateEq]
          simpa using hprefix
        try
          split at hXstep
          · injection hXstep with hpair
            have hstateEq : { stepped with executionEnv := state.executionEnv } = state' :=
              congrArg Prod.fst hpair
            rw [← hstateEq]
            simpa using hprefix
          · injection hXstep with hpair
            have hstateEq : { stepped with executionEnv := state.executionEnv } = state' :=
              congrArg Prod.fst hpair
            rw [← hstateEq]
            simpa using hprefix

theorem account_changes_consistent_except_owner_of_X_max_depth :
    ∀ state state' o,
    state.executionEnv.depth = 1024 →
    X fork f validJumps state = .ok (.success state' o) →
    ∀ acc, acc ≠ state.executionEnv.codeOwner →
      account_changes_consistent dmin acc state.accountMap state'.accountMap
    := by
  intros state state' o hdepth hX acc hacc
  induction f generalizing state state' o acc with
  | zero =>
      simp [X] at hX
  | succ f ih =>
      simp [X] at hX
      cases hstep : Xstep fork validJumps state with
      | error err =>
          rw [hstep] at hX
          change Except.error err = Except.ok (ExecutionResult.success state' o) at hX
          contradiction
      | ok stepRes =>
          rcases stepRes with ⟨state₁, ret⟩
          have hstepLoc := account_changes_consistent_except_owner_of_Xstep_max_depth
            (dmin := dmin) (validJumps := validJumps) state state₁ ret hdepth hstep acc hacc
          rw [hstep] at hX
          cases ret with
          | none =>
              change
                X fork f validJumps
                    { state₁ with executionEnv.depth := state.executionEnv.depth } =
                  Except.ok (ExecutionResult.success state' o) at hX
              have henv := Xstep_executionEnv_eq (validJumps := validJumps) hstep
              have hdepth₁ :
                  ({ state₁ with executionEnv.depth := state.executionEnv.depth }).executionEnv.depth = 1024 := by
                simp [hdepth]
              have hacc₁ :
                  acc ≠ ({ state₁ with executionEnv.depth := state.executionEnv.depth }).executionEnv.codeOwner := by
                simpa [henv] using hacc
              have htail := ih
                ({ state₁ with executionEnv.depth := state.executionEnv.depth })
                state' o hdepth₁ hX acc hacc₁
              exact account_changes_consistent_trans hstepLoc (by simpa using htail)
          | some retVal =>
              rcases retVal with ⟨cause, out⟩
              cases cause with
              | success =>
                change
                  Except.ok (ExecutionResult.success state₁ out) =
                    Except.ok (ExecutionResult.success state' o) at hX
                injection hX with hres
                injection hres with hstate _hout
                simpa [hstate] using hstepLoc
              | revert =>
                change
                  Except.ok (ExecutionResult.revert state₁.machineState.gasAvailable.toUInt256 out) =
                    Except.ok (ExecutionResult.success state' o) at hX
                injection hX with hres
                cases hres

theorem account_changes_consistent_except_owner_of_X_succ_depth
    [Fact (dmin + n ≤ 1024)] :
    ∀ state state' o acc,
    (1024 - state.executionEnv.depth.val) = n + 1 →
    (ihTheta : ∀ fork σ σ₀ A s o r c g p v v' d (e : Fin 1025) H
        (blobVersionedHashesᵢ : List ByteArray) (blocksᵢ : ProcessedBlocks) w
        σ' g' A' z o',
        1024 - e.val = n →
          Θ fork σ σ₀ A s o r c g p v v' d e H blobVersionedHashesᵢ blocksᵢ w =
            (σ', g', A', z, o') →
          acc ≠ r →
          account_changes_consistent dmin acc σ σ') →
    (ihLambda : ∀ fork σ σ₀ A s o g p v i (e : Fin 1025) ζ H
        (blobVersionedHashesᵢ : List ByteArray) (blocksᵢ : ProcessedBlocks) w
        a σ' g' A' z o',
        1024 - e.val = n →
          Lambda fork σ σ₀ A s o g p v i e ζ H blobVersionedHashesᵢ blocksᵢ w =
            (a, σ', g', A', z, o') →
          account_changes_consistent dmin acc σ σ') →
    X fork f validJumps state = .ok (.success state' o) →
    acc ≠ state.executionEnv.codeOwner →
    account_changes_consistent dmin acc state.accountMap state'.accountMap
    := by
  intros state state' o acc hdepth ihTheta ihLambda hX hacc
  induction f generalizing state state' o acc with
  | zero =>
      simp [X] at hX
  | succ f ih =>
      simp [X] at hX
      cases hstep : Xstep fork validJumps state with
      | error err =>
          rw [hstep] at hX
          change Except.error err = Except.ok (ExecutionResult.success state' o) at hX
          contradiction
      | ok stepRes =>
          rcases stepRes with ⟨state₁, ret⟩
          have hstepLoc := account_changes_consistent_except_owner_of_Xstep_succ_depth (dmin := dmin)
            (n := n)
            (validJumps := validJumps) state state₁ ret acc hdepth ihTheta ihLambda hstep hacc
          rw [hstep] at hX
          cases ret with
          | none =>
              change
                X fork f validJumps
                    { state₁ with executionEnv.depth := state.executionEnv.depth } =
                  Except.ok (ExecutionResult.success state' o) at hX
              have henv := Xstep_executionEnv_eq (validJumps := validJumps) hstep
              have hdepth₁ :
                  1024 - ({ state₁ with executionEnv.depth := state.executionEnv.depth }).executionEnv.depth.val =
                    n + 1 := by
                simp [hdepth]
              have hacc₁ :
                  acc ≠ ({ state₁ with executionEnv.depth := state.executionEnv.depth }).executionEnv.codeOwner := by
                simpa [henv] using hacc
              have htail := ih
                ({ state₁ with executionEnv.depth := state.executionEnv.depth })
                state' o acc hdepth₁
                ihTheta
                ihLambda
                hX hacc₁
              exact account_changes_consistent_trans hstepLoc (by simpa using htail)
          | some retVal =>
              rcases retVal with ⟨cause, out⟩
              cases cause with
              | success =>
                change
                  Except.ok (ExecutionResult.success state₁ out) =
                    Except.ok (ExecutionResult.success state' o) at hX
                injection hX with hres
                injection hres with hstate _hout
                simpa [hstate] using hstepLoc
              | revert =>
                change
                  Except.ok (ExecutionResult.revert state₁.machineState.gasAvailable.toUInt256 out) =
                    Except.ok (ExecutionResult.success state' o) at hX
                injection hX with hres
                cases hres

theorem account_changes_consistent_except_owner_of_Xi_max_depth :
    ∀ σ' g' A' o,
    I.depth = 1024 →
    Ξ fork σ σ₀ g A I = .ok (.success (σ', g', A') o) →
    ∀ acc, acc ≠ I.codeOwner →
      account_changes_consistent dmin acc σ σ'
    := by
  intros σ' g' A' o hdepth hXi acc hacc
  simp [Ξ] at hXi
  set freshState : State :=
    { (default : State) with
      accountMap := σ,
      σ₀ := σ₀,
      executionEnv := I,
      substate := A,
      machineState := { (default : State).machineState with gasAvailable := Sat256.ofUInt256 g } } with hfresh
  change Except.bind (X fork (g.toNat + 1) (D_J I.code 0) freshState)
      (fun result =>
        match result with
        | ExecutionResult.success evmState' o =>
            Except.ok (ExecutionResult.success
              (evmState'.accountMap,
                evmState'.machineState.gasAvailable.toUInt256, evmState'.substate) o)
        | ExecutionResult.revert g' o => Except.ok (ExecutionResult.revert g' o)) =
        Except.ok (ExecutionResult.success (σ', g', A') o) at hXi
  cases hX : X fork (g.toNat + 1) (D_J I.code 0) freshState with
  | error err =>
      simp [hX, Except.bind] at hXi
  | ok res =>
      cases res with
      | revert gas out =>
          simp [hX, Except.bind] at hXi
      | success evmState' out =>
          simp [hX, Except.bind] at hXi
          rcases hXi with ⟨⟨hσ, hg, hA⟩, ho⟩
          rw [← hσ]
          have hloc := account_changes_consistent_except_owner_of_X_max_depth
            (dmin := dmin) (f := g.toNat + 1) (validJumps := D_J I.code 0)
            freshState evmState' out (by simpa [hfresh] using hdepth) hX acc
            (by simpa [hfresh] using hacc)
          simpa [hfresh] using hloc

theorem account_changes_consistent_except_owner_of_Xi_succ_depth
    [Fact (dmin + n ≤ 1024)] :
    ∀ σ' g' A' o acc,
    (1024 - I.depth.val) = n + 1 →
    (ihTheta : ∀ fork σ σ₀ A s o r c g p v v' d (e : Fin 1025) H
        (blobVersionedHashesᵢ : List ByteArray) (blocksᵢ : ProcessedBlocks) w
        σ' g' A' z o',
        1024 - e.val = n →
          Θ fork σ σ₀ A s o r c g p v v' d e H blobVersionedHashesᵢ blocksᵢ w =
            (σ', g', A', z, o') →
          acc ≠ r →
          account_changes_consistent dmin acc σ σ') →
    (ihLambda : ∀ fork σ σ₀ A s o g p v i (e : Fin 1025) ζ H
        (blobVersionedHashesᵢ : List ByteArray) (blocksᵢ : ProcessedBlocks) w
        a σ' g' A' z o',
        1024 - e.val = n →
          Lambda fork σ σ₀ A s o g p v i e ζ H blobVersionedHashesᵢ blocksᵢ w =
            (a, σ', g', A', z, o') →
          account_changes_consistent dmin acc σ σ') →
    Ξ fork σ σ₀ g A I = .ok (.success (σ', g', A') o) →
    acc ≠ I.codeOwner →
      account_changes_consistent dmin acc σ σ'
    := by
  intros σ' g' A' o acc hdepth ihTheta ihLambda hXi hacc
  simp [Ξ] at hXi
  set freshState : State :=
    { (default : State) with
      accountMap := σ,
      σ₀ := σ₀,
      executionEnv := I,
      substate := A,
      machineState := { (default : State).machineState with gasAvailable := Sat256.ofUInt256 g } } with hfresh
  change Except.bind (X fork (g.toNat + 1) (D_J I.code 0) freshState)
      (fun result =>
        match result with
        | ExecutionResult.success evmState' o =>
            Except.ok (ExecutionResult.success
              (evmState'.accountMap,
                evmState'.machineState.gasAvailable.toUInt256, evmState'.substate) o)
        | ExecutionResult.revert g' o => Except.ok (ExecutionResult.revert g' o)) =
        Except.ok (ExecutionResult.success (σ', g', A') o) at hXi
  cases hX : X fork (g.toNat + 1) (D_J I.code 0) freshState with
  | error err =>
      simp [hX, Except.bind] at hXi
  | ok res =>
      cases res with
      | revert gas out =>
          simp [hX, Except.bind] at hXi
      | success evmState' out =>
          simp [hX, Except.bind] at hXi
          rcases hXi with ⟨⟨hσ, hg, hA⟩, ho⟩
          rw [← hσ]
          have hloc := account_changes_consistent_except_owner_of_X_succ_depth (dmin := dmin)
            (f := g.toNat + 1) (n := n) (validJumps := D_J I.code 0)
            (state := freshState) evmState' out acc
            (by simpa [hfresh] using hdepth)
            (by simpa [hfresh] using ihTheta)
            (by simpa [hfresh] using ihLambda)
            hX
            (by simpa [hfresh] using hacc)
          simpa [hfresh] using hloc

lemma account_changes_consistent_if_empty_or_sendEth_prelude
    (acc r s : AccountAddress) (v : UInt256) (σ τ : AccountMap)
    (hτ : τ = ∅ ∨ τ = sendEth r s v true σ) :
    account_changes_consistent dmin acc σ (if τ == ∅ then σ else τ) := by
  rcases hτ with hτ | hτ
  · subst τ
    simpa [show ((∅ : AccountMap) == ∅) = true from rfl] using
      (account_changes_consistent_rfl (σ := σ) acc)
  · subst τ
    by_cases hEmpty : (sendEth r s v true σ == (∅ : AccountMap)) = true
    · simp [hEmpty, account_changes_consistent_rfl]
    · simp [hEmpty]
      exact account_changes_consistent_sendEth_prelude acc r s v true σ

lemma account_changes_consistent_nonempty_or_sendEth_prelude
    (acc r s : AccountAddress) (v : UInt256) (σ τ : AccountMap)
    (hnot_empty : ¬(τ == ∅) = true)
    (hτ : τ = ∅ ∨ τ = sendEth r s v true σ) :
    account_changes_consistent dmin acc σ τ := by
  rcases hτ with hτ | hτ
  · subst τ
    exact False.elim (hnot_empty (show ((∅ : AccountMap) == ∅) = true from rfl))
  · subst τ
    exact account_changes_consistent_sendEth_prelude acc r s v true σ

lemma precompiled_Theta_accountMap_eq
    (σ σ₀ : AccountMap)
    (A : Substate)
    (s o r pc : AccountAddress)
    (g p v v' : UInt256)
    (d : ByteArray)
    (e : Fin 1025)
    (H : BlockHeader)
    (blobVersionedHashes : List ByteArray)
    (blocks : ProcessedBlocks)
    (w : Bool) :
    (Θ fork σ σ₀ A s o r
        (.Precompiled pc) g p v v' d e H blobVersionedHashes blocks w).1 =
      (let σ₁ := sendEth r s v true σ
       let I : ExecutionEnv :=
        { codeOwner := r, sender := o, source := s, weiValue := v', calldata := d,
          code := default, gasPrice := p.toNat, header := H, depth := e, perm := w,
          blobVersionedHashes := blobVersionedHashes, blocks := blocks }
       let result : AccountMap × UInt256 × Substate × ByteArray :=
        Ξ_PRECOMPILE fork pc σ₁ g A I
       if result.1 == ∅ then σ else result.1) := by
  unfold Θ sendEth
  simp
  rfl

lemma Xstep_invalid : ∀ (s : State),
    let I_b := s.executionEnv.code
    decode I_b s.machineState.pc = some (.INVALID, .none) →
    Xstep fork (D_J I_b 0) s = .error .InvalidInstruction := by
  intros s I_b hinvalid
  simp [Xstep, Z, δ, I_b, hinvalid]

lemma Xi_invalid_singleton_ne_success

    (σ σ₀ : AccountMap)
    (g : UInt256)
    (A : Substate)
    (I : ExecutionEnv)
    (result : AccountMap × UInt256 × Substate)
    (out : ByteArray) :
    Ξ fork σ σ₀ g A { I with code := ⟨#[0xfe]⟩ } ≠
      Except.ok (ExecutionResult.success result out) := by
  intro hXi
  let freshEvmState : State :=
    { (default : State) with
      accountMap := σ
      σ₀ := σ₀
      executionEnv := { I with code := ⟨#[0xfe]⟩ }
      substate := A
      machineState.gasAvailable := .ofUInt256 g
 }
  have hstep :
      Xstep fork (D_J freshEvmState.executionEnv.code 0) freshEvmState =
        .error .InvalidInstruction := by
    apply Xstep_invalid
    change decode ({ data := #[0xfe] } : ByteArray) ({ val := 0 } : UInt256) = some (.INVALID, .none)
    decide
  simp [Ξ, X, freshEvmState, hstep] at hXi
  cases hXi

theorem account_changes_consistent_of_precompiled_Theta :
    ∀ σ' g' A' z o',
    Θ fork σ σ₀ A s o r
        (toExecute fork σ r) g p v v' d e H blobVersionedHashes blocks w =
      (σ', g', A', z, o') →
    toExecute fork σ r = .Precompiled pc →
    ∀ acc, account_changes_consistent dmin acc σ σ'
    := by
  intros σ' g' A' z o' hTheta hPrecomp acc
  rw [hPrecomp] at hTheta
  have hσ_proj := congrArg (fun x => x.1) hTheta
  have hσ : (Θ fork σ σ₀ A s o r
      (.Precompiled pc) g p v v' d e H blobVersionedHashes blocks w).1 = σ' := by
    simpa using hσ_proj
  rw [← hσ]
  rw [precompiled_Theta_accountMap_eq]
  exact account_changes_consistent_if_empty_or_sendEth_prelude acc r s v σ _
    (by
      let σ₁ := sendEth r s v true σ
      let I : ExecutionEnv :=
        { codeOwner := r, sender := o, source := s, weiValue := v', calldata := d,
          code := default, gasPrice := p.toNat, header := H, depth := e, perm := w,
          blobVersionedHashes := blobVersionedHashes, blocks := blocks }
      simpa [σ₁, I] using precompiled_result_accountMap_empty_or_self pc σ₁ g A I)

theorem account_changes_consistent_except_owner_of_precompiled_Theta :
    ∀ σ' g' A' z o',
    Θ fork σ σ₀ A s o r
        (.Precompiled pc) g p v v' d e H blobVersionedHashes blocks w =
      (σ', g', A', z, o') →
    ∀ acc, acc ≠ r → account_changes_consistent dmin acc σ σ'
    := by
  intros σ' g' A' z o' hTheta acc hacc_ne_r
  have hσ_proj := congrArg (fun x => x.1) hTheta
  have hσ : (Θ fork σ σ₀ A s o r
      (.Precompiled pc) g p v v' d e H blobVersionedHashes blocks w).1 = σ' := by
    simpa using hσ_proj
  rw [← hσ]
  rw [precompiled_Theta_accountMap_eq]
  exact account_changes_consistent_if_empty_or_sendEth_prelude acc r s v σ _
    (by
      let σ₁ := sendEth r s v true σ
      let I : ExecutionEnv :=
        { codeOwner := r, sender := o, source := s, weiValue := v', calldata := d,
          code := default, gasPrice := p.toNat, header := H, depth := e, perm := w,
          blobVersionedHashes := blobVersionedHashes, blocks := blocks }
      simpa [σ₁, I] using precompiled_result_accountMap_empty_or_self pc σ₁ g A I)


theorem account_changes_consistent_except_owner_of_Theta_and_Lambda :
    ∀ a c σ' g' A' z o' e,
    (Θ fork σ σ₀ A s o r c
        g p v v' d e H blobVersionedHashes blocks w =
      (σ', g', A', z, o') →
      ∀ acc, acc ≠ r →
        account_changes_consistent (e.val + 1) acc σ σ') ∧
    (Lambda fork σ σ₀ A s o g p v i e ζ H blobVersionedHashes blocks w =
      (a, σ', g', A', z, o') →
      ∀ acc, account_changes_consistent (e.val + 1) acc σ σ')
    := by
  intros a c σ' g' A' z o' e
  generalize hn : 1024 - e.val = n
  induction n generalizing fork blobVersionedHashes blocks
      e σ σ₀ A s o r c g p v v' d i ζ H w
      σ' A' g' z o' a with
  | zero =>
      constructor
      · intro hTheta acc hacc_ne_r
        have he_eq : e = 1024 := by omega
        subst e
        cases hc : c with
        | Precompiled pc =>
            exact account_changes_consistent_except_owner_of_precompiled_Theta
              (blobVersionedHashes := blobVersionedHashes) (blocks := blocks)
              (σ := σ) (σ₀ := σ₀) (A := A) (s := s) (o := o) (r := r)
              (g := g) (p := p) (v := v) (v' := v') (d := d) (e := 1024) (H := H) (w := w)
              σ' g' A' z o' (by simpa [hc] using hTheta) acc hacc_ne_r
        | Code code =>
            unfold Θ at hTheta
            simp [hc] at hTheta
            split at hTheta <;> rename_i hXi
            · simp at hTheta
              rcases hTheta with ⟨hσ, hg, hA, hz, ho⟩
              rw [← hσ]
              exact account_changes_consistent_rfl acc
            · simp at hTheta
              rcases hTheta with ⟨hσ, hg, hA, hz, ho⟩
              rw [← hσ]
              exact account_changes_consistent_rfl acc
            · rename_i σStarStar gStarStar AStarStar returnedData
              simp at hTheta
              rcases hTheta with ⟨hσ, hg, hA, hz, ho⟩
              split_ifs at hσ with hempty
              · rw [← hσ]
                exact account_changes_consistent_rfl acc
              · rw [← hσ]
                have hXiAcc := by
                  apply (account_changes_consistent_except_owner_of_Xi_max_depth (dmin := 1025)) at hXi
                  · exact hXi acc (by simpa using hacc_ne_r)
                  · simp
                apply account_changes_consistent_trans
                · exact account_changes_consistent_sendEth_prelude acc r s v true σ
                · simpa [sendEth] using hXiAcc
      · intro hLambda acc
        by_cases hacc_ne_a : acc ≠ a
        ·
          have he_eq : e = 1024 := by omega
          subst e
          unfold Lambda at hLambda
          simp at hLambda
          split at hLambda <;> rename_i hXi
          · simp at hLambda
            rcases hLambda with ⟨ha, hσ, hg, hA, hz, ho⟩
            rw [← hσ]
            exact account_changes_consistent_rfl acc
          · simp at hLambda
            rcases hLambda with ⟨ha, hσ, hg, hA, hz, ho⟩
            rw [← hσ]
            exact account_changes_consistent_rfl acc
          · rename_i σStarStar gStarStar AStarStar returnedData
            simp at hLambda
            rcases hLambda with ⟨ha, hσ, hg, hA, hz, ho⟩
            split_ifs at hσ with hfinal
            · rw [← hσ]
              exact account_changes_consistent_rfl acc
            · rw [← hσ]
              have hXiAcc := by
                apply (account_changes_consistent_except_owner_of_Xi_max_depth (dmin := 1025)) at hXi
                · exact hXi acc (by simpa [← ha] using hacc_ne_a)
                · simp
              apply account_changes_consistent_trans
              · exact account_changes_consistent_sendEthCreate_prelude acc a s v true σ
              · simp [sendEthCreate]
                split <;> rename_i hs
                · apply account_changes_consistent_trans
                  · simpa [hs, ← ha] using hXiAcc
                  · exact account_changes_consistent_insert_ne acc _ σStarStar _ (by simpa [← ha] using hacc_ne_a)
                · apply account_changes_consistent_trans
                  · simpa [hs, ← ha] using hXiAcc
                  · exact account_changes_consistent_insert_ne acc _ σStarStar _ (by simpa [← ha] using hacc_ne_a)
        · have hacc_eq_a : acc = a := by
            by_contra h
            exact hacc_ne_a h
          subst a
          by_cases hdead : account_dead σ acc
          · exact account_changes_consistent_init_dead hdead
          ·
            have he_eq : e = 1024 := by omega
            subst e
            unfold Lambda at hLambda
            simp [account_dead] at hLambda hdead
            repeat split at hLambda <;> try contradiction
            all_goals
                simp at hLambda
                rcases hLambda with ⟨ha, hσ, hg, hA, hz, ho⟩
                rw [← hσ]
                first
                | exact account_changes_consistent_rfl acc
                | split_ifs with hfinal
                  · exact account_changes_consistent_rfl acc
                  · simp [ha] at hdead hfinal
                    rename_i xResult σStarStar gStarStar AStarStar returnedData hXi
                    cases hfind : Std.ExtTreeMap.get? σ acc with
                    | none =>
                        simp [hfind] at hdead
                    | some ac =>
                        simp [hfind] at hdead hfinal
                        have hstorage_ne_default : ac.storage ≠ (default : Storage) :=
                          hdead hfinal.1.2 hfinal.1.1
                        have hstorage_bne : (ac.storage != ∅) = true := by
                          simpa [bne, show (default : Storage) = ∅ from rfl] using
                            hstorage_ne_default
                        let σStarCollision : AccountMap :=
                          match Std.ExtTreeMap.get? σ s with
                          | none => σ
                          | some senderAcc =>
                            (Std.ExtTreeMap.insert σ s
                                  { nonce := senderAcc.nonce, balance := senderAcc.balance - v,
                                    storage := senderAcc.storage, code := senderAcc.code,
                                    tstorage := senderAcc.tstorage }).insert
                              acc
                              { nonce := ac.nonce + { val := 1 },
                                balance := v + ac.balance,
                                storage := ac.storage, code := ac.code, tstorage := ac.tstorage }
                        exact False.elim
                          (Xi_invalid_singleton_ne_success


                            (σ := σStarCollision)
                            (σ₀ := σ₀)
                            (g := g)
                            (A := A.addAccessedAccount acc)
                            (I :=
                              { codeOwner := acc, sender := o, source := s, weiValue := v,
                                calldata := default, code := { data := #[254] }, gasPrice := p.toNat,
                                header := H, depth := 1024, perm := w,
                                blobVersionedHashes := blobVersionedHashes, blocks := blocks })
                            (result := (σStarStar, gStarStar, AStarStar))
                            (out := returnedData)
                            (by
                              dsimp [σStarCollision]
                              simpa [Std.ExtTreeMap.getD_eq_getD_getElem?,
                                ← Std.ExtTreeMap.get?_eq_getElem?, ha, hfind, hfinal.1.1, hfinal.1.2,
                                hstorage_bne, hstorage_ne_default] using hXi))
  | succ n' ih =>
      haveI : Fact (e.val + 1 + n' ≤ 1024) := ⟨by omega⟩
      constructor
      · intro hTheta acc hacc_ne_r
        cases hc : c with
        | Precompiled pc =>
            exact account_changes_consistent_except_owner_of_precompiled_Theta
              (blobVersionedHashes := blobVersionedHashes) (blocks := blocks)
              (σ := σ) (σ₀ := σ₀) (A := A) (s := s) (o := o) (r := r)
              (g := g) (p := p) (v := v) (v' := v') (d := d) (e := e) (H := H) (w := w)
              σ' g' A' z o' (by simpa [hc] using hTheta) acc hacc_ne_r
        | Code code =>
            unfold Θ at hTheta
            simp [hc] at hTheta
            split at hTheta <;> rename_i hXi
            · simp at hTheta
              rcases hTheta with ⟨hσ, hg, hA, hz, ho⟩
              rw [← hσ]
              exact account_changes_consistent_rfl acc
            · simp at hTheta
              rcases hTheta with ⟨hσ, hg, hA, hz, ho⟩
              rw [← hσ]
              exact account_changes_consistent_rfl acc
            · rename_i σStarStar gStarStar AStarStar returnedData
              simp at hTheta
              rcases hTheta with ⟨hσ, hg, hA, hz, ho⟩
              split_ifs at hσ with hempty
              · rw [← hσ]
                exact account_changes_consistent_rfl acc
              · rw [← hσ]
                have hXiAcc := by
                  apply (account_changes_consistent_except_owner_of_Xi_succ_depth
                      (dmin := e.val + 1) (n := n') (acc := acc)) at hXi
                  · exact hXi (by simpa using hacc_ne_r)
                  · simpa using hn
                  · intro forkᵢ σᵢ σ₀ᵢ Aᵢ sᵢ oᵢ rᵢ cᵢ gᵢ pᵢ vᵢ v'ᵢ dᵢ eᵢ Hᵢ
                      blobVersionedHashesᵢ blocksᵢ wᵢ
                      σ'ᵢ g'ᵢ A'ᵢ zᵢ o'ᵢ heᵢ hThetaᵢ hacc_ne_rᵢ
                    exact account_changes_consistent_mono (by omega) ((ih (fork := forkᵢ) (blobVersionedHashes := blobVersionedHashesᵢ) (blocks := blocksᵢ)
                      (σ := σᵢ) (σ₀ := σ₀ᵢ)
                      (A := Aᵢ) (s := sᵢ) (o := oᵢ) (r := rᵢ) (g := gᵢ) (p := pᵢ)
                      (v := vᵢ) (v' := v'ᵢ) (d := dᵢ) (i := default) (ζ := none)
                      (H := Hᵢ) (w := wᵢ)
                      default cᵢ σ'ᵢ g'ᵢ A'ᵢ zᵢ o'ᵢ eᵢ heᵢ).1
                      hThetaᵢ acc hacc_ne_rᵢ)
                  · intro forkᵢ σᵢ σ₀ᵢ Aᵢ sᵢ oᵢ gᵢ pᵢ vᵢ iᵢ eᵢ ζᵢ Hᵢ
                      blobVersionedHashesᵢ blocksᵢ wᵢ
                      aᵢ σ'ᵢ g'ᵢ A'ᵢ zᵢ o'ᵢ heᵢ hLambdaᵢ
                    exact account_changes_consistent_mono (by omega) ((ih (fork := forkᵢ) (blobVersionedHashes := blobVersionedHashesᵢ) (blocks := blocksᵢ)
                      (σ := σᵢ) (σ₀ := σ₀ᵢ)
                      (A := Aᵢ) (s := sᵢ) (o := oᵢ) (r := default) (g := gᵢ) (p := pᵢ)
                      (v := vᵢ) (v' := default) (d := default) (i := iᵢ) (ζ := ζᵢ)
                      (H := Hᵢ) (w := wᵢ)
                      aᵢ (toExecute forkᵢ σᵢ default) σ'ᵢ g'ᵢ A'ᵢ zᵢ o'ᵢ eᵢ heᵢ).2
                      hLambdaᵢ acc)
                apply account_changes_consistent_trans
                · exact account_changes_consistent_sendEth_prelude acc r s v true σ
                · simpa [sendEth] using hXiAcc
      · intro hLambda acc
        by_cases hacc_ne_a : acc ≠ a
        · unfold Lambda at hLambda
          simp at hLambda
          split at hLambda <;> rename_i hXi
          · simp at hLambda
            rcases hLambda with ⟨ha, hσ, hg, hA, hz, ho⟩
            rw [← hσ]
            exact account_changes_consistent_rfl acc
          · simp at hLambda
            rcases hLambda with ⟨ha, hσ, hg, hA, hz, ho⟩
            rw [← hσ]
            exact account_changes_consistent_rfl acc
          · rename_i σStarStar gStarStar AStarStar returnedData
            simp at hLambda
            rcases hLambda with ⟨ha, hσ, hg, hA, hz, ho⟩
            split_ifs at hσ with hfinal
            · rw [← hσ]
              exact account_changes_consistent_rfl acc
            · rw [← hσ]
              have hXiAcc := by
                apply (account_changes_consistent_except_owner_of_Xi_succ_depth
                    (dmin := e.val + 1) (n := n') (acc := acc)) at hXi
                · exact hXi (by simpa [← ha] using hacc_ne_a)
                · simpa using hn
                · intro forkᵢ σᵢ σ₀ᵢ Aᵢ sᵢ oᵢ rᵢ cᵢ gᵢ pᵢ vᵢ v'ᵢ dᵢ eᵢ Hᵢ
                    blobVersionedHashesᵢ blocksᵢ wᵢ
                    σ'ᵢ g'ᵢ A'ᵢ zᵢ o'ᵢ heᵢ hThetaᵢ hacc_ne_r
                  exact account_changes_consistent_mono (by omega) ((ih (fork := forkᵢ) (blobVersionedHashes := blobVersionedHashesᵢ) (blocks := blocksᵢ)
                    (σ := σᵢ) (σ₀ := σ₀ᵢ)
                    (A := Aᵢ) (s := sᵢ) (o := oᵢ) (r := rᵢ) (g := gᵢ) (p := pᵢ)
                    (v := vᵢ) (v' := v'ᵢ) (d := dᵢ) (i := default) (ζ := none)
                    (H := Hᵢ) (w := wᵢ)
                    default cᵢ σ'ᵢ g'ᵢ A'ᵢ zᵢ o'ᵢ eᵢ heᵢ).1
                    hThetaᵢ acc hacc_ne_r)
                · intro forkᵢ σᵢ σ₀ᵢ Aᵢ sᵢ oᵢ gᵢ pᵢ vᵢ iᵢ eᵢ ζᵢ Hᵢ
                    blobVersionedHashesᵢ blocksᵢ wᵢ
                    aᵢ σ'ᵢ g'ᵢ A'ᵢ zᵢ o'ᵢ heᵢ hLambdaᵢ
                  exact account_changes_consistent_mono (by omega) ((ih (fork := forkᵢ) (blobVersionedHashes := blobVersionedHashesᵢ) (blocks := blocksᵢ)
                    (σ := σᵢ) (σ₀ := σ₀ᵢ)
                    (A := Aᵢ) (s := sᵢ) (o := oᵢ) (r := default) (g := gᵢ) (p := pᵢ)
                    (v := vᵢ) (v' := default) (d := default) (i := iᵢ) (ζ := ζᵢ)
                    (H := Hᵢ) (w := wᵢ)
                    aᵢ (toExecute forkᵢ σᵢ default) σ'ᵢ g'ᵢ A'ᵢ zᵢ o'ᵢ eᵢ heᵢ).2
                    hLambdaᵢ acc)
              apply account_changes_consistent_trans
              · exact account_changes_consistent_sendEthCreate_prelude acc a s v true σ
              · simp [sendEthCreate]
                split <;> rename_i hs
                · apply account_changes_consistent_trans
                  · simpa [hs, ← ha] using hXiAcc
                  · exact account_changes_consistent_insert_ne acc _ σStarStar _ (by simpa [← ha] using hacc_ne_a)
                · apply account_changes_consistent_trans
                  · simpa [hs, ← ha] using hXiAcc
                  · exact account_changes_consistent_insert_ne acc _ σStarStar _ (by simpa [← ha] using hacc_ne_a)
        · have hacc_eq_a : acc = a := by
            by_contra h
            exact hacc_ne_a h
          subst a
          by_cases hdead : account_dead σ acc
          · exact account_changes_consistent_init_dead hdead
          ·
            unfold Lambda at hLambda
            simp [account_dead] at hLambda hdead
            repeat split at hLambda <;> try contradiction
            all_goals
                simp at hLambda
                rcases hLambda with ⟨ha, hσ, hg, hA, hz, ho⟩
                rw [← hσ]
                first
                | exact account_changes_consistent_rfl acc
                | split_ifs with hfinal
                  · exact account_changes_consistent_rfl acc
                  · simp [ha] at hdead hfinal
                    rename_i xResult σStarStar gStarStar AStarStar returnedData hXi
                    cases hfind : Std.ExtTreeMap.get? σ acc with
                    | none =>
                        simp [hfind] at hdead
                    | some ac =>
                        simp [hfind] at hdead hfinal
                        have hstorage_ne_default : ac.storage ≠ (default : Storage) :=
                          hdead hfinal.1.2 hfinal.1.1
                        have hstorage_bne : (ac.storage != ∅) = true := by
                          simpa [bne, show (default : Storage) = ∅ from rfl] using
                            hstorage_ne_default
                        let σStarCollision : AccountMap :=
                          match Std.ExtTreeMap.get? σ s with
                          | none => σ
                          | some senderAcc =>
                            (Std.ExtTreeMap.insert σ s
                                  { nonce := senderAcc.nonce, balance := senderAcc.balance - v,
                                    storage := senderAcc.storage, code := senderAcc.code,
                                    tstorage := senderAcc.tstorage }).insert
                              acc
                              { nonce := ac.nonce + { val := 1 },
                                balance := v + ac.balance,
                                storage := ac.storage, code := ac.code, tstorage := ac.tstorage }
                        exact False.elim
                          (Xi_invalid_singleton_ne_success


                            (σ := σStarCollision)
                            (σ₀ := σ₀)
                            (g := g)
                            (A := A.addAccessedAccount acc)
                            (I :=
                              { codeOwner := acc, sender := o, source := s, weiValue := v,
                                calldata := default, code := { data := #[254] }, gasPrice := p.toNat,
                                header := H, depth := e, perm := w,
                                blobVersionedHashes := blobVersionedHashes, blocks := blocks })
                            (result := (σStarStar, gStarStar, AStarStar))
                            (out := returnedData)
                            (by
                              dsimp [σStarCollision]
                              simpa [Std.ExtTreeMap.getD_eq_getD_getElem?,
                                ← Std.ExtTreeMap.get?_eq_getElem?, ha, hfind, hfinal.1.1, hfinal.1.2,
                                hstorage_bne, hstorage_ne_default] using hXi))

/-- A call that runs the code of its recipient, at depth `e`: every account changes only through
own-code runs at depth `e` or deeper. -/
theorem account_changes_consistent_of_Theta :
    ∀ σ' g' A' z o' e,
    d.size < UInt256.size →
    Θ fork σ σ₀ A s o r
        (toExecute fork σ r) g p v v' d e H blobVersionedHashes blocks w =
      (σ', g', A', z, o') →
    ∀ acc, account_changes_consistent e.val acc σ σ'
    := by
  intros σ' g' A' z o' e hsize hTheta acc
  by_cases hacc : acc = r
  · subst acc
    simp [account_changes_consistent]
    apply Relation.ReflTransGen.single
    exact account_change_consistent.by_own_code_from_start (Nat.le_refl _) hsize hTheta
  · exact account_changes_consistent_mono (Nat.le_succ _) <|
      (account_changes_consistent_except_owner_of_Theta_and_Lambda
      (blobVersionedHashes := blobVersionedHashes) (blocks := blocks)
      (σ := σ) (σ₀ := σ₀) (A := A) (s := s) (o := o) (r := r)
      (g := g) (p := p) (v := v) (v' := v') (d := d) (i := default) (ζ := none)
      (H := H) (w := w)
      default (toExecute fork σ r) σ' g' A' z o' e).1 hTheta acc hacc

/-- A call at depth `e` changes an account other than its recipient only through own-code runs
at depth `e + 1` or deeper. -/
theorem account_changes_consistent_weak_of_Theta :
    ∀ c σ' g' A' z o' e,
    Θ fork σ σ₀ A s o r c
        g p v v' d e H blobVersionedHashes blocks w =
      (σ', g', A', z, o') →
    ∀ acc, acc ≠ r →
      account_changes_consistent (e.val + 1) acc σ σ'
    := by
  intros c σ' g' A' z o' e hTheta acc hacc_ne_r
  exact (account_changes_consistent_except_owner_of_Theta_and_Lambda
    (blobVersionedHashes := blobVersionedHashes) (blocks := blocks)
    (σ := σ) (σ₀ := σ₀) (A := A) (s := s) (o := o) (r := r)
    (g := g) (p := p) (v := v) (v' := v') (d := d) (i := default) (ζ := none)
    (H := H) (w := w)
    default c σ' g' A' z o' e).1 hTheta acc hacc_ne_r

/-- A contract creation at depth `e` changes an account only through own-code runs at depth
`e + 1` or deeper. -/
theorem account_changes_consistent_weak_of_Lambda :
    ∀ a σ' g' A' z o' e,
    Lambda fork σ σ₀ A s o g p v i e ζ H blobVersionedHashes blocks w =
      (a, σ', g', A', z, o') →
    ∀ acc, account_changes_consistent (e.val + 1) acc σ σ'
    := by
  intros a σ' g' A' z o' e hLambda acc
  exact (account_changes_consistent_except_owner_of_Theta_and_Lambda
    (blobVersionedHashes := blobVersionedHashes) (blocks := blocks)
    (σ := σ) (σ₀ := σ₀) (A := A) (s := s) (o := o) (r := default)
    (g := g) (p := p) (v := v) (v' := default) (d := default) (i := i) (ζ := ζ)
    (H := H) (w := w)
    a (toExecute fork σ default) σ' g' A' z o' e).2 hLambda acc

theorem account_changes_consistent_weak_of_Theta_and_Lambda :
    ∀ a c σ' g' A' z o' e,
    (Θ fork σ σ₀ A s o r c
        g p v v' d e H blobVersionedHashes blocks w =
      (σ', g', A', z, o') →
      ∀ acc, acc ≠ r →
        account_changes_consistent (e.val + 1) acc σ σ') ∧
    (Lambda fork σ σ₀ A s o g p v i e ζ H blobVersionedHashes blocks w =
      (a, σ', g', A', z, o') →
      ∀ acc, account_changes_consistent (e.val + 1) acc σ σ')
    := by
  intros a c σ' g' A' z o' e
  constructor
  · intro hTheta acc hacc_ne_r
    exact account_changes_consistent_weak_of_Theta c σ' g' A' z o' e
      hTheta acc hacc_ne_r
  · intro hLambda acc
    exact account_changes_consistent_weak_of_Lambda a σ' g' A' z o' e
      hLambda acc

end DepthLocality
end EVM

end Ethereum
