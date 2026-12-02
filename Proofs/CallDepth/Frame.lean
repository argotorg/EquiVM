import Proofs.CallDepth.Balance

/-!
# What one run of code does to the account map

A run of code in the account `c` changes the account map only through the following steps
(`Act`):

* a write to the account `c` itself that does not raise its balance (`SSTORE`, `TSTORE`, the burn
  of `SELFDESTRUCT`);
* a transfer of value from `c` that `c` can afford (`SELFDESTRUCT`);
* a message call one level deeper, in the same block, whose sender can afford the value
  (`CALL`, `CALLCODE`, `DELEGATECALL`, `STATICCALL`);
* a contract creation one level deeper, in the same block, by `c`, after its nonce has been
  raised (`CREATE`, `CREATE2`).

`acts_of_Xi` proves this for `Ξ`.  It does not look inside the nested message calls and contract
creations: it records them, with the facts that the interpreter checks before it makes them.
Statements about whole message calls then follow by induction on the call depth, with one case
for each kind of step: `Proofs.CallDepth.Supply` (ether is not created) and
`Proofs.CallDepth.BalanceLocality` (locality with balances).
-/

namespace CallDepth

open Ethereum Ethereum.EVM Ethereum.EVM.DepthLocality

attribute [-simp] Std.ExtTreeMap.get?_eq_getElem?

variable {fork : Fork}

/-- One step of a run of code in the account `c`, at call depth `e`, in the block `H`. -/
inductive Act (fork : Fork) (c : AccountAddress) (e : ℕ) (H : BlockHeader) :
    AccountMap → AccountMap → Prop where
  /-- A write to the account `c` that does not raise its balance. -/
  | store {σ : AccountMap} {new : Account} :
      new.balance.toNat ≤ balOf σ c → Act fork c e H σ (σ.insert c new)
  /-- A transfer from `c` that `c` can afford. -/
  | transfer {σ : AccountMap} {r : AccountAddress} {v : UInt256} :
      v.toNat ≤ balOf σ c → Act fork c e H σ (sendEth r c v true σ)
  /-- The whole balance of `c` moves to an account that did not exist. -/
  | fresh {σ : AccountMap} {r : AccountAddress} {old new new' : Account} :
      σ.get? r = none → σ.get? c = some old → new.balance = old.balance →
      new'.balance = ⟨0⟩ → Act fork c e H σ ((σ.insert r new).insert c new')
  /-- A message call at depth `e + 1`.  Either `c` sends it and the recipient runs its own code
  with the value it receives (`CALL`, `STATICCALL`), or `c` is the recipient and the sender is
  `c` or the value is zero (`CALLCODE`, `DELEGATECALL`). -/
  | call {σ σ₀ σ' : AccountMap} {A A' : Substate} {s o r t : AccountAddress}
      {g g' p v v' : UInt256} {d out : ByteArray} {e' : Fin 1025}
      {blobVersionedHashes : List ByteArray} {blocks : ProcessedBlocks} {w z : Bool} :
      e'.val = e + 1 → d.size < UInt256.size → v.toNat ≤ balOf σ s →
      ((s = c ∧ r = t ∧ v' = v) ∨ (r = c ∧ (s = c ∨ v = ⟨0⟩))) →
      Θ fork σ σ₀ A s o r (toExecute fork σ t) g p v v' d e' H blobVersionedHashes blocks w =
        (σ', g', A', z, out) →
      Act fork c e H σ σ'
  /-- A contract creation by `c` at depth `e + 1`, after the nonce of `c` has been raised. -/
  | create {σ σ₀ σ' : AccountMap} {A A' : Substate} {o a : AccountAddress}
      {g g' p v : UInt256} {i out : ByteArray} {e' : Fin 1025} {ζ : Option ByteArray}
      {blobVersionedHashes : List ByteArray} {blocks : ProcessedBlocks} {w z : Bool} :
      e'.val = e + 1 → v.toNat ≤ balOf σ c →
      ((σ.get? c).getD default).nonce.toNat < 2 ^ 64 - 1 →
      Lambda fork
          (σ.insert c { (σ.get? c).getD default with
            nonce := ((σ.get? c).getD default).nonce + ⟨1⟩ })
          σ₀ A c o g p v i e' ζ H blobVersionedHashes blocks w = (a, σ', g', A', z, out) →
      Act fork c e H σ σ'

/-- A sequence of `Act` steps. -/
def Acts (fork : Fork) (c : AccountAddress) (e : ℕ) (H : BlockHeader) :
    AccountMap → AccountMap → Prop :=
  Relation.ReflTransGen (Act fork c e H)

theorem Acts.rfl {c : AccountAddress} {e : ℕ} {H : BlockHeader} {σ : AccountMap} :
    Acts fork c e H σ σ :=
  Relation.ReflTransGen.refl

theorem Acts.of_eq {c : AccountAddress} {e : ℕ} {H : BlockHeader} {σ σ' : AccountMap}
    (h : σ' = σ) : Acts fork c e H σ σ' := by
  subst h
  exact Acts.rfl

theorem Acts.trans {c : AccountAddress} {e : ℕ} {H : BlockHeader} {σ₁ σ₂ σ₃ : AccountMap}
    (h₁ : Acts fork c e H σ₁ σ₂) (h₂ : Acts fork c e H σ₂ σ₃) : Acts fork c e H σ₁ σ₃ :=
  Relation.ReflTransGen.trans h₁ h₂

theorem Acts.single {c : AccountAddress} {e : ℕ} {H : BlockHeader} {σ σ' : AccountMap}
    (h : Act fork c e H σ σ') : Acts fork c e H σ σ' :=
  Relation.ReflTransGen.single h

/-! ## Balances -/

/-- The balance check the interpreter makes before a call or a creation, on `balOf`. -/
theorem toNat_le_balOf_of_option {σ : AccountMap} {x : AccountAddress} {v : UInt256}
    (h : v ≤ (σ.get? x |>.option ⟨0⟩ (·.balance))) : v.toNat ≤ balOf σ x := by
  unfold balOf
  cases hget : σ.get? x with
  | none =>
    rw [hget] at h
    rw [getD_eq_of_get?_none hget]
    exact h
  | some acc =>
    rw [hget] at h
    rw [getD_eq_of_get?_some hget]
    exact h

/-- The balance of an account that is present. -/
theorem balOf_of_get?_some {σ : AccountMap} {x : AccountAddress} {acc : Account}
    (h : σ.get? x = some acc) : balOf σ x = acc.balance.toNat := by
  unfold balOf
  rw [getD_eq_of_get?_some h]

theorem updateStorage_balance (acc : Account) (k v : UInt256) :
    (acc.updateStorage k v).balance = acc.balance := by
  unfold Account.updateStorage
  split <;> rfl

theorem updateTransientStorage_balance (acc : Account) (k v : UInt256) :
    (acc.updateTransientStorage k v).balance = acc.balance := by
  unfold Account.updateTransientStorage
  split <;> rfl

/-! ## Calls and creations -/

/-- A `CALL`-family instruction: at most one message call one level deeper. -/
theorem acts_of_call {gasCost : Nat}
    {gas source recipient t value value' inOffset inSize outOffset outSize x : UInt256}
    {permission : Bool} {evmState state' : State}
    (hkind :
      (AccountAddress.ofUInt256 source = evmState.executionEnv.codeOwner ∧
        AccountAddress.ofUInt256 recipient = AccountAddress.ofUInt256 t ∧ value' = value) ∨
      (AccountAddress.ofUInt256 recipient = evmState.executionEnv.codeOwner ∧
        (AccountAddress.ofUInt256 source = evmState.executionEnv.codeOwner ∨ value = ⟨0⟩)))
    (h : call fork gasCost gas source recipient t value value'
        inOffset inSize outOffset outSize permission evmState = .ok (x, state')) :
    Acts fork evmState.executionEnv.codeOwner evmState.executionEnv.depth.val
      evmState.executionEnv.header evmState.accountMap state'.accountMap := by
  unfold call at h
  simp at h
  split at h
  · rename_i hcall
    rcases h with ⟨_, hstate⟩
    rw [← hstate]
    simp
    let θ := Θ (fork := fork) (blobVersionedHashes := evmState.executionEnv.blobVersionedHashes)
      (blocks := evmState.executionEnv.blocks)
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
    have hdepth : (evmState.executionEnv.depth + 1).val = evmState.executionEnv.depth.val + 1 := by
      have hlt : evmState.executionEnv.depth.val < 1024 := by simpa using hcall.2
      rw [Fin.val_add_eq_of_add_lt]
      · simp
      · simp
        omega
    have hv : value.toNat ≤ balOf evmState.accountMap (AccountAddress.ofUInt256 source) := by
      rcases hkind with ⟨hs, -, -⟩ | ⟨-, hs | hzero⟩
      · rw [hs]
        exact toNat_le_balOf_of_option hcall.1
      · rw [hs]
        exact toNat_le_balOf_of_option hcall.1
      · subst hzero
        exact Nat.zero_le _
    exact Acts.single (Act.call (σ' := θ.1) (g' := θ.2.1) (A' := θ.2.2.1) (z := θ.2.2.2.1)
      (out := θ.2.2.2.2) hdepth
      (Nat.lt_of_le_of_lt (ByteArray.readWithPadding_size_le _ _ _) inSize.val.isLt) hv
      hkind rfl)
  · rcases h with ⟨_, hstate⟩
    rw [← hstate]
    simp
    exact Acts.rfl

/-- A `CREATE`-family instruction: at most one contract creation one level deeper. -/
theorem acts_of_create {value offset size x : UInt256} {salt : Option ByteArray}
    {evmState state' : State}
    (h : create fork value offset size salt evmState = .ok (x, state')) :
    Acts fork evmState.executionEnv.codeOwner evmState.executionEnv.depth.val
      evmState.executionEnv.header evmState.accountMap state'.accountMap := by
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
        exact Acts.rfl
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
      have hstep : Acts fork evmState.executionEnv.codeOwner evmState.executionEnv.depth.val
          evmState.executionEnv.header evmState.accountMap lambdaRes.2.1 :=
        Acts.single (Act.create
          (e' := ⟨evmState.executionEnv.depth.val + 1, Nat.succ_lt_succ hCreate.2.1⟩)
          (a := lambdaRes.1) (g' := lambdaRes.2.2.1) (A' := lambdaRes.2.2.2.1)
          (z := lambdaRes.2.2.2.2.1) (out := lambdaRes.2.2.2.2.2)
          rfl (toNat_le_balOf_of_option hCreate.1) (Nat.lt_of_not_ge hnonce) rfl)
      simp [hCreate, bind, Except.bind, pure, Except.pure] at h
      repeat' (split at h <;> try simp at h)
      all_goals
        first
        | contradiction
        | rcases h with ⟨_, hstate⟩
          rw [← hstate]
          simpa [lambdaRes, σStar, owner] using hstep
    · simp [hCreate, bind, Except.bind, pure, Except.pure] at h
      repeat' (split at h <;> try simp at h)
      all_goals
        first
        | contradiction
        | rcases h with ⟨_, hstate⟩
          rw [← hstate]
          simp
          exact Acts.rfl

/-! ## Storage writes -/

theorem sstore_acts {state : State} (key value : UInt256) :
    Acts fork state.executionEnv.codeOwner state.executionEnv.depth.val
      state.executionEnv.header state.accountMap
      (Ethereum.State.sstore state key value).accountMap := by
  cases hfind : state.accountMap.get? state.executionEnv.codeOwner with
  | none =>
      simp [Ethereum.State.sstore, Ethereum.State.lookupAccount, hfind]
      exact Acts.rfl
  | some owner =>
      have hb : (owner.updateStorage key value).balance.toNat ≤
          balOf state.accountMap state.executionEnv.codeOwner := by
        rw [updateStorage_balance, balOf_of_get?_some hfind]
      simp [Ethereum.State.sstore, Ethereum.State.lookupAccount,
        Ethereum.State.setAccount, Ethereum.State.addAccessedStorageKey, hfind]
      split
      · exact Acts.single (Act.store hb)
      · exact Acts.single (Act.store hb)

theorem tstore_acts {state : State} (key value : UInt256) :
    Acts fork state.executionEnv.codeOwner state.executionEnv.depth.val
      state.executionEnv.header state.accountMap
      (Ethereum.State.tstore state key value).accountMap := by
  cases hfind : state.accountMap.get? state.executionEnv.codeOwner with
  | none =>
      simp [Ethereum.State.tstore, Ethereum.State.lookupAccount, hfind]
      exact Acts.rfl
  | some owner =>
      have hb : (owner.updateTransientStorage key value).balance.toNat ≤
          balOf state.accountMap state.executionEnv.codeOwner := by
        rw [updateTransientStorage_balance, balOf_of_get?_some hfind]
      simp [Ethereum.State.tstore, Ethereum.State.lookupAccount,
        Ethereum.State.updateAccount, hfind]
      exact Acts.single (Act.store hb)

theorem binaryStateOp_acts {c : AccountAddress} {e : ℕ} {H : BlockHeader}
    {op : State → UInt256 → UInt256 → State} {state state' : State}
    (hop : ∀ a b, Acts fork c e H state.accountMap (op state a b).accountMap)
    (h : binaryStateOp op state = .ok state') :
    Acts fork c e H state.accountMap state'.accountMap := by
  unfold binaryStateOp at h
  split at h <;> try contradiction
  injection h with hstate
  rw [← hstate]
  exact hop _ _

/-! ## One instruction -/

theorem step_stackmemflow_acts
    {op : Operation.SMSFOp} {gasCost : Nat} {arg : Option (UInt256 × Nat)}
    {state state' : State}
    (h : step fork gasCost (.StackMemFlow op, arg) state = .ok state') :
    Acts fork state.executionEnv.codeOwner state.executionEnv.depth.val
      state.executionEnv.header state.accountMap state'.accountMap := by
  cases op <;> simp [step] at h
  · split at h <;> try contradiction
    injection h with hstate
    rw [← hstate]
    exact Acts.rfl
  · split at h <;> try contradiction
    injection h with hstate
    rw [← hstate]
    exact Acts.rfl
  · have hm := binaryMachineStateOp_accountMap_eq h
    exact Acts.of_eq (by simpa using hm)
  · have hm := unaryStateOp_accountMap_eq
      (f := Ethereum.State.sload)
      (by
        intro s v
        simp [Ethereum.State.sload, Ethereum.State.addAccessedStorageKey,
          Ethereum.State.lookupAccount])
      h
    exact Acts.of_eq (by simpa using hm)
  · have hloc := binaryStateOp_acts (fork := fork)
      (op := Ethereum.State.sstore) (fun a b => sstore_acts a b) h
    simpa using hloc
  · have hm := binaryMachineStateOp_accountMap_eq h
    exact Acts.of_eq (by simpa using hm)
  · split at h <;> try contradiction
    injection h with hstate
    rw [← hstate]
    exact Acts.rfl
  · split at h <;> try contradiction
    injection h with hstate
    rw [← hstate]
    exact Acts.rfl
  · rw [← h]
    simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC]
    exact Acts.rfl
  · have hm := machineStateOp_accountMap_eq h
    exact Acts.of_eq (by simpa using hm)
  · have hm := machineStateOp_accountMap_eq h
    exact Acts.of_eq (by simpa using hm)
  · rw [← h]
    simp [Ethereum.State.incrPC]
    exact Acts.rfl
  · have hm := unaryStateOp_accountMap_eq
      (f := Ethereum.State.tload)
      (by intro s v; simp [Ethereum.State.tload])
      h
    exact Acts.of_eq (by simpa using hm)
  · have hloc := binaryStateOp_acts (fork := fork)
      (op := Ethereum.State.tstore) (fun a b => tstore_acts a b) h
    simpa using hloc
  · have hm := ternaryMachineStateOp_accountMap_eq h
    exact Acts.of_eq (by simpa using hm)

/-- The map after a transfer to an account that exists, from another account that exists. -/
theorem sendEth_present (r s : AccountAddress) (v : UInt256) (σ : AccountMap)
    (racc sacc : Account) (hr : σ.get? r = some racc) (hs : σ.get? s = some sacc)
    (hne : r ≠ s) :
    sendEth r s v true σ =
      (σ.insert r
          { nonce := racc.nonce, balance := racc.balance + v, storage := racc.storage,
            code := racc.code, tstorage := racc.tstorage }).insert s
        { nonce := sacc.nonce, balance := sacc.balance - v, storage := sacc.storage,
          code := sacc.code, tstorage := sacc.tstorage } :=
  sendEth_true_get?_some_get?_some_ne r s v σ racc sacc hr hs hne

/-- `SELFDESTRUCT`. -/
theorem selfdestruct_acts {gasCost : Nat} {arg : Option (UInt256 × Nat)}
    {state state' : State}
    (h : step fork gasCost (.System .SELFDESTRUCT, arg) state = .ok state') :
    Acts fork state.executionEnv.codeOwner state.executionEnv.depth.val
      state.executionEnv.header state.accountMap state'.accountMap := by
  simp [step, Ethereum.State.lookupAccount] at h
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
            exact Acts.rfl
        | some ownerAcc =>
            cases htarget : state.accountMap.get? target with
            | none =>
                by_cases hzero : ownerAcc.balance = ({ val := 0 } : UInt256)
                · simp [hpop, hcreated, howner, hzero] at h
                  rw [← h]
                  simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC,
                    target, htarget]
                  exact Acts.rfl
                · simp [hpop, hcreated, howner, hzero] at h
                  rw [← h]
                  simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC,
                    target, htarget]
                  exact Acts.single (Act.fresh htarget howner rfl rfl)
            | some targetAcc =>
                by_cases hsame : target = state.executionEnv.codeOwner
                · simp [hpop, hcreated, howner] at h
                  rw [← h]
                  have htargetAcc : ownerAcc = targetAcc := by
                    simpa [hsame, howner] using htarget
                  subst targetAcc
                  simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC,
                    target, howner, hsame]
                  exact Acts.trans
                    (Acts.single (Act.store (new := {ownerAcc with balance := { val := 0 }})
                      (Nat.zero_le _)))
                    (Acts.single (Act.store (new := {ownerAcc with balance := { val := 0 }})
                      (Nat.zero_le _)))
                · simp [hpop, hcreated, howner] at h
                  rw [← h]
                  simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC,
                    target, htarget, hsame]
                  have hpre : Acts fork state.executionEnv.codeOwner
                      state.executionEnv.depth.val state.executionEnv.header state.accountMap
                      (sendEth target state.executionEnv.codeOwner ownerAcc.balance true
                        state.accountMap) :=
                    Acts.single (Act.transfer (by rw [balOf_of_get?_some howner]))
                  rw [sendEth_present
                    target state.executionEnv.codeOwner ownerAcc.balance state.accountMap
                    targetAcc ownerAcc htarget howner hsame] at hpre
                  simpa using hpre
      · cases howner : state.accountMap.get? state.executionEnv.codeOwner with
        | none =>
            simp [hpop, hcreated, howner] at h
            rw [← h]
            simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC]
            exact Acts.rfl
        | some ownerAcc =>
            cases htarget : state.accountMap.get? target with
            | none =>
                by_cases hzero : ownerAcc.balance = ({ val := 0 } : UInt256)
                · simp [hpop, hcreated, howner, hzero] at h
                  rw [← h]
                  simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC,
                    target, htarget]
                  exact Acts.rfl
                · simp [hpop, hcreated, howner, hzero] at h
                  rw [← h]
                  simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC,
                    target, htarget]
                  exact Acts.single (Act.fresh htarget howner rfl rfl)
            | some targetAcc =>
                by_cases hsame : target = state.executionEnv.codeOwner
                · simp [hpop, hcreated, howner] at h
                  rw [← h]
                  simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC,
                    target, howner, hsame]
                  exact Acts.rfl
                · simp [hpop, hcreated, howner] at h
                  rw [← h]
                  simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC,
                    target, htarget, hsame]
                  have hpre : Acts fork state.executionEnv.codeOwner
                      state.executionEnv.depth.val state.executionEnv.header state.accountMap
                      (sendEth target state.executionEnv.codeOwner ownerAcc.balance true
                        state.accountMap) :=
                    Acts.single (Act.transfer (by rw [balOf_of_get?_some howner]))
                  rw [sendEth_present
                    target state.executionEnv.codeOwner ownerAcc.balance state.accountMap
                    targetAcc ownerAcc htarget howner hsame] at hpre
                  simpa using hpre

set_option maxHeartbeats 1000000 in
theorem step_system_acts
    {op : Operation.SOp} {gasCost : Nat} {arg : Option (UInt256 × Nat)}
    {state state' : State}
    (h : step fork gasCost (.System op, arg) state = .ok state') :
    Acts fork state.executionEnv.codeOwner state.executionEnv.depth.val
      state.executionEnv.header state.accountMap state'.accountMap := by
  cases op
  · simp [step, bind, Except.bind] at h
    repeat (first | simp at h | split at h)
    rename_i _ _ _ _ vCreate hCreate
    rcases vCreate with ⟨_, createdState⟩
    rw [← h]
    simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC]
    exact acts_of_create
      (evmState := {state with machineState :=
        {state.machineState with
          execLength := state.machineState.execLength + 1,
          gasAvailable := state.machineState.gasAvailable.subNat gasCost}})
      hCreate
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
    exact acts_of_call
      (recipient := μ₁) (t := μ₁)
      (evmState := {state with
        machineState := {state.machineState with execLength := state.machineState.execLength + 1}})
      (Or.inl ⟨AccountAddress.ofUInt256_ofNat _, rfl, rfl⟩) hcall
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
    exact acts_of_call
      (recipient := UInt256.ofNat ↑state.executionEnv.codeOwner)
      (evmState := {state with
        machineState := {state.machineState with execLength := state.machineState.execLength + 1}})
      (Or.inr ⟨AccountAddress.ofUInt256_ofNat _, Or.inl (AccountAddress.ofUInt256_ofNat _)⟩)
      hcall
  · simp [step] at h
    have hm := binaryMachineStateOp_accountMap_eq h
    exact Acts.of_eq (by simpa using hm)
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
    exact acts_of_call
      (recipient := UInt256.ofNat ↑state.executionEnv.codeOwner)
      (evmState := {state with
        machineState := {state.machineState with execLength := state.machineState.execLength + 1}})
      (Or.inr ⟨AccountAddress.ofUInt256_ofNat _, Or.inr rfl⟩)
      hcall
  · simp [step, bind, Except.bind] at h
    repeat (first | simp at h | split at h)
    rename_i _ _ _ _ vCreate hCreate
    rcases vCreate with ⟨_, createdState⟩
    rw [← h]
    simp [Ethereum.State.replaceStackAndIncrPC, Ethereum.State.incrPC]
    exact acts_of_create
      (evmState := {state with machineState :=
        {state.machineState with
          execLength := state.machineState.execLength + 1,
          gasAvailable := state.machineState.gasAvailable.subNat gasCost}})
      hCreate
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
    exact acts_of_call
      (recipient := μ₁) (t := μ₁)
      (evmState := {state with
        machineState := {state.machineState with execLength := state.machineState.execLength + 1}})
      (Or.inl ⟨AccountAddress.ofUInt256_ofNat _, rfl, rfl⟩) hcall
  · simp [step] at h
    have hm := binaryMachineStateOp_accountMap_eq h
    exact Acts.of_eq (by simpa using hm)
  · simp [step] at h
  · exact selfdestruct_acts h

/-- **One instruction.** -/
theorem acts_of_step (gasCost : ℕ) (instr : Operation × Option (UInt256 × Nat))
    (state state' : State) (hstep : step fork gasCost instr state = .ok state') :
    Acts fork state.executionEnv.codeOwner state.executionEnv.depth.val
      state.executionEnv.header state.accountMap state'.accountMap := by
  rcases instr with ⟨op, arg⟩
  cases op with
  | StopArith op =>
      exact Acts.of_eq
        (step_stoparith_accountMap_eq (op := op) (gasCost := gasCost) (arg := arg) hstep)
  | CompBit op =>
      exact Acts.of_eq
        (step_compbit_accountMap_eq (op := op) (gasCost := gasCost) (arg := arg) hstep)
  | Keccak op =>
      exact Acts.of_eq
        (step_keccak_accountMap_eq (op := op) (gasCost := gasCost) (arg := arg) hstep)
  | Env op =>
      exact Acts.of_eq
        (step_env_accountMap_eq (op := op) (gasCost := gasCost) (arg := arg) hstep)
  | Block op =>
      exact Acts.of_eq
        (step_block_accountMap_eq (op := op) (gasCost := gasCost) (arg := arg) hstep)
  | StackMemFlow op =>
      exact step_stackmemflow_acts (op := op) (gasCost := gasCost) (arg := arg) hstep
  | Push op =>
      exact Acts.of_eq
        (step_push_accountMap_eq (op := op) (gasCost := gasCost) (arg := arg) hstep)
  | Dup op =>
      exact Acts.of_eq
        (step_dup_accountMap_eq (op := op) (gasCost := gasCost) (arg := arg) hstep)
  | Exchange op =>
      exact Acts.of_eq
        (step_exchange_accountMap_eq (op := op) (gasCost := gasCost) (arg := arg) hstep)
  | Log op =>
      exact Acts.of_eq
        (step_log_accountMap_eq (op := op) (gasCost := gasCost) (arg := arg) hstep)
  | System op =>
      exact step_system_acts (op := op) (gasCost := gasCost) (arg := arg) hstep

/-! ## The interpreter loop -/

/-- The check before an instruction does not change the account map. -/
theorem Z_accountMap_eq {validJumps : Array UInt256} {op : Operation} {state stateZ : State}
    {cost : Nat} (hZ : Z fork validJumps op state = .ok (stateZ, cost)) :
    stateZ.accountMap = state.accountMap := by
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

/-- **One step of the interpreter loop.** -/
theorem acts_of_Xstep {validJumps : Array UInt256} (state state' : State)
    (ret : Option (HaltCause × ByteArray))
    (hXstep : Xstep fork validJumps state = .ok (state', ret)) :
    Acts fork state.executionEnv.codeOwner state.executionEnv.depth.val
      state.executionEnv.header state.accountMap state'.accountMap := by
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
      have hZMap : stateZ.accountMap = state.accountMap := Z_accountMap_eq hZ'
      have hZEnv : stateZ.executionEnv = state.executionEnv :=
        DepthLocality.Z_executionEnv_eq (validJumps := validJumps) (state := state) (op := op) hZ'
      have hStepLoc := acts_of_step cost (op, arg)
        { stateZ with executionEnv.depth := state.executionEnv.depth } stepped hStep'
      have hprefix :
          Acts fork state.executionEnv.codeOwner state.executionEnv.depth.val
            state.executionEnv.header state.accountMap stepped.accountMap := by
        simpa [hZEnv, hZMap] using hStepLoc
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

/-- **The interpreter loop.** -/
theorem acts_of_X {f : ℕ} {validJumps : Array UInt256} (state state' : State) (o : ByteArray)
    (hX : X fork f validJumps state = .ok (.success state' o)) :
    Acts fork state.executionEnv.codeOwner state.executionEnv.depth.val
      state.executionEnv.header state.accountMap state'.accountMap := by
  induction f generalizing state state' o with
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
          have hstepLoc := acts_of_Xstep (validJumps := validJumps) state state₁ ret hstep
          rw [hstep] at hX
          cases ret with
          | none =>
              change
                X fork f validJumps
                    { state₁ with executionEnv.depth := state.executionEnv.depth } =
                  Except.ok (ExecutionResult.success state' o) at hX
              have henv := Xstep_executionEnv_eq (validJumps := validJumps) hstep
              have htail := ih
                ({ state₁ with executionEnv.depth := state.executionEnv.depth })
                state' o hX
              exact Acts.trans hstepLoc (by simpa [henv] using htail)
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

/-- **A run of code.**  A successful run of the code of the execution environment `I` changes
the account map only through `Act` steps of the account `I.codeOwner`, at the depth and in the
block of `I`. -/
theorem acts_of_Xi {σ σ₀ σ' : AccountMap} {g g' : UInt256} {A A' : Substate}
    {I : ExecutionEnv} {o : ByteArray}
    (hXi : Ξ fork σ σ₀ g A I = .ok (.success (σ', g', A') o)) :
    Acts fork I.codeOwner I.depth.val I.header σ σ' := by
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
          have hloc := acts_of_X (f := g.toNat + 1) (validJumps := D_J I.code 0)
            freshState evmState' out hX
          simpa [hfresh] using hloc

end CallDepth
