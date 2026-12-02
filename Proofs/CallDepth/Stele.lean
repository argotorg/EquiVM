import Proofs.CallDepth.Invariant
import Proofs.CallDepth.Effects
import Reasoning.SteleBody
import Reasoning.Storage

/-!
# Stele-side lemmas for contract invariants

What a proof that a specification preserves a contract invariant (`CallDepth.SpecPreserves`) needs
about the two ways a Stele execution changes the account map:

* a storage assignment to an elementary location writes one slot of the executing account
  (`assignStorageRef_storage_scalar_inv`), which updates the slot values (`slotsOf_storageStore`)
  and leaves all code alone (`code_storageStore`);
* an external call is a message call one level deeper, so it preserves the invariant if those calls
  do (`callViaEVM_preserves`, `typedCallViaEVM_preserves`).

It also has two facts about the ABI: the calldata of a call with elementary arguments has a fixed
size (`encodeCallWithSelector?_size`), and the decoded arguments of a transition are bound to its
parameter names only (`decodeCalldata_get?_none`).
-/

namespace CallDepth

open Ethereum Ethereum.EVM Stele

variable {fork : Fork}

attribute [-simp] Std.ExtTreeMap.get?_eq_getElem?

/-! ## Storage slots -/

/-- The values of the storage slots of the account `a` in `σ`. -/
def slotsOf (σ : AccountMap) (a : AccountAddress) : UInt256 → UInt256 :=
  fun k => (σ.getD a default).storage.getD k ⟨0⟩

private theorem getD_none {σ : AccountMap} {a : AccountAddress} (h : σ.get? a = none) :
    σ.getD a default = default := by
  simp [Std.ExtTreeMap.getD_eq_getD_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?, h]

private theorem getD_some {σ : AccountMap} {a : AccountAddress} {acc : Account}
    (h : σ.get? a = some acc) : σ.getD a default = acc := by
  simp [Std.ExtTreeMap.getD_eq_getD_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?, h]

/-- An account that holds code exists. -/
theorem exists_account_of_holds {a : AccountAddress} {code : ByteArray} {P : Storage → Prop}
    (hcode0 : code.size ≠ 0) {σ : AccountMap} (hσ : Holds a code P σ) :
    ∃ acc, σ.get? a = some acc := by
  cases hget : σ.get? a with
  | some acc => exact ⟨acc, rfl⟩
  | none =>
    exfalso; apply hcode0
    rw [← hσ.1, getD_none hget]; rfl

/-- A Stele storage read is a read of `slotsOf`. -/
theorem storageLoad_eq_slotsOf (evm : EVM.State) (a : AccountAddress) (k : UInt256) :
    Stele.EVM.storageLoad evm a k = slotsOf evm.accountMap a k := by
  unfold Stele.EVM.storageLoad State.lookupAccount slotsOf
  cases hget : evm.accountMap.get? a with
  | none => rw [getD_none hget]; rfl
  | some acc => rw [getD_some hget]; rfl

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
    rw [getD_some hget]
    unfold Account.updateStorage
    split <;> rfl

/-- `Holds` for a property stated on the slot values, after a storage write to `a`. -/
theorem holds_storageStore {a : AccountAddress} {code : ByteArray} {S : (UInt256 → UInt256) → Prop}
    (hcode0 : code.size ≠ 0) {evm : EVM.State} (k w : UInt256)
    (hσ : Holds a code (fun st => S (fun k => st.getD k ⟨0⟩)) evm.accountMap)
    (hS : S (Function.update (slotsOf evm.accountMap a) k w)) :
    Holds a code (fun st => S (fun k => st.getD k ⟨0⟩))
      (Stele.EVM.storageStore evm a k w).accountMap := by
  obtain ⟨acc, hacc⟩ := exists_account_of_holds hcode0 hσ
  refine ⟨(code_storageStore evm a k w a).trans hσ.1, ?_⟩
  have h := slotsOf_storageStore hacc k w
  unfold slotsOf at h
  show S (fun k' => ((Stele.EVM.storageStore evm a k w).accountMap.getD a default).storage.getD k' ⟨0⟩)
  rw [h]
  exact hS

/-- The state a result carries is related to the initial one. -/
theorem Post.of_resultState {contract : ContractDecl} {B : List Ident}
    {R : EVM.State → EVM.State → Prop} {evm evm' : EVM.State} {r : ExecResult}
    (h : Post contract B R evm r) (hr : Reasoning.Theory.resultState? r = some evm') :
    R evm evm' := by
  cases r <;> simp only [Reasoning.Theory.resultState?, Option.some.injEq, reduceCtorEq] at hr <;>
    first | (subst hr; exact h.2.2)

/-! ## Storage assignments -/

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

/-! ## External calls -/

section Calls

variable {a : AccountAddress} {code : ByteArray} {P : Storage → Prop}

/-- An external call preserves `Holds`, if the message calls one level deeper do.  When the call is
sent to `a` itself, its calldata is shorter than `2^256` bytes. -/
theorem callViaEVM_preserves {evm evm' : EVM.State} {target : EVM.Address} {value : ℤ}
    {calldata : EVM.Bytes} {z : Bool} {out : EVM.Bytes} {perm : Bool}
    (hrely : CallsPreserve a code P (evm.executionEnv.depth.val + 1))
    (hsize : target = a → calldata.size < UInt256.size)
    (hσ : Holds a code P evm.accountMap)
    (h : callViaEVM fork evm target value calldata (z, evm', out) perm) :
    Holds a code P evm'.accountMap ∧ evm'.executionEnv = evm.executionEnv := by
  cases h with
  | callMade hword hΘ hevm hbal hdepth =>
    obtain ⟨callGas, A_in, hΘ⟩ := hΘ
    subst hevm
    refine ⟨?_, rfl⟩
    have hd : evm.executionEnv.depth.val + 1 ≤ (evm.executionEnv.depth + 1).val := by
      have hlt : evm.executionEnv.depth.val < 1024 := by
        have := evm.executionEnv.depth.isLt
        have hne : evm.executionEnv.depth.val ≠ 1024 := fun h => hdepth (Fin.ext h)
        omega
      rw [Fin.val_add_eq_of_add_lt (by simpa using (by omega : evm.executionEnv.depth.val + 1 < 1025))]
      simp
    exact hrely fork _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hsize hσ hΘ.symm
  | callNotMade hA hevm _ =>
    subst hevm
    exact ⟨hσ, rfl⟩

/-- A typed external call preserves `Holds`, if the message calls one level deeper do and the
encoded calldata is shorter than `2^256` bytes. -/
theorem typedCallViaEVM_preserves {cfg : Config} {evm evm' : EVM.State} {target : EVM.Address}
    {name : Ident} {value : ℤ} {args : List Value} {z : Bool} {out : EVM.Bytes} {perm : Bool}
    (hrely : CallsPreserve a code P (evm.executionEnv.depth.val + 1))
    (hsize : ∀ calldata, cfg.externalABI.encode? name args = some calldata →
      calldata.size < UInt256.size)
    (hσ : Holds a code P evm.accountMap)
    (h : typedCallViaEVM fork cfg evm target name value args (z, evm', out) perm) :
    Holds a code P evm'.accountMap ∧ evm'.executionEnv = evm.executionEnv := by
  obtain ⟨calldata, henc, hcall⟩ := h
  exact callViaEVM_preserves hrely (fun _ => hsize calldata henc) hσ hcall

end Calls

/-! ## ABI -/

section ABIFacts

open ABI

/-- The encoding of an elementary value is one word. -/
theorem encodeABIValue?_elem_length {t : ElemType} {v : Value} {bs : List UInt8}
    (h : encodeABIValue? (.elem t) v = some bs) : bs.length = 32 := by
  unfold encodeABIValue? at h
  simp only at h
  split at h
  · rename_i n m bytes
    split at h
    · rename_i hsize
      simp only [Option.some.injEq] at h
      subst h
      have := n.isLt
      simp [zeroBytes, hsize.2]
      omega
    · cases h
  · rename_i values
    cases hb : valuesToBytes? values with
    | none => simp [hb] at h
    | some bytes =>
      simp only [hb, Option.bind_eq_bind, Option.bind_some] at h
      split at h
      · rename_i hlen
        simp only [Option.some.injEq] at h
        subst h
        simp [zeroBytes, hlen]
      · cases h
  · cases hw : encodeABIWord? (.elem t) v with
    | none => simp [hw] at h
    | some word =>
      simp only [hw, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
      subst h
      exact Reasoning.Theory.word_toBytesBE_length_32 word

/-- The encoding of elementary values is one word each. -/
theorem encodeABIValuesFrom?_elems_length {tys : List ABIType}
    (helems : ∀ ty ∈ tys, ∃ t, ty = .elem t) {args : List Value} {headSize : Nat}
    {head tail out : List UInt8}
    (h : encodeABIValuesFrom? tys args headSize head tail = some out) :
    out.length = head.length + 32 * tys.length + tail.length := by
  induction tys generalizing args head tail with
  | nil =>
    cases args with
    | nil =>
      unfold encodeABIValuesFrom? at h
      simp only [Option.some.injEq] at h
      subst h
      simp
    | cons _ _ => unfold encodeABIValuesFrom? at h; simp at h
  | cons ty rest ih =>
    cases args with
    | nil => unfold encodeABIValuesFrom? at h; simp at h
    | cons v vs =>
      obtain ⟨t, rfl⟩ := helems ty List.mem_cons_self
      unfold encodeABIValuesFrom? at h
      simp only at h
      cases henc : encodeABIValue? (.elem t) v with
      | none => simp [henc] at h
      | some encoded =>
        simp only [henc, Option.bind_eq_bind, Option.bind_some, isDynamicABIType,
          Bool.false_eq_true, if_false] at h
        have hrest := ih (fun ty hty => helems ty (List.mem_cons_of_mem _ hty)) h
        rw [hrest, List.length_append, encodeABIValue?_elem_length henc, List.length_cons]
        omega

/-- The calldata of a call whose arguments are all elementary: the selector and one word for each
argument. -/
theorem encodeCallWithSelector?_size {sel : ByteArray} {tys : List ABIType}
    (helems : ∀ ty ∈ tys, ∃ t, ty = .elem t) {args : List Value} {calldata : EVM.Bytes}
    (h : encodeCallWithSelector? sel tys args = some calldata) :
    calldata.size = sel.size + 32 * tys.length := by
  unfold encodeCallWithSelector? at h
  cases hp : encodeABIValues? tys args with
  | none => simp [hp] at h
  | some payload =>
    simp only [hp, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
    subst h
    unfold encodeABIValues? at hp
    cases hh : abiTupleHeadSize? tys with
    | none => simp [hh] at hp
    | some headSize =>
      simp only [hh, Option.bind_eq_bind, Option.bind_some] at hp
      have hlen := encodeABIValuesFrom?_elems_length helems hp
      simp only [ByteArray.size_append, List.size_toByteArray, hlen, List.length_nil]
      omega

/-- Decoded arguments are bound to the parameter names only. -/
theorem insertValues_get?_none {names : List Ident} {values : List Value} {store store' : Store}
    {k : Ident} (h : decodeCalldata.insertValues names values store = some store')
    (hk : k ∉ names) (hs : store.get? k = none) : store'.get? k = none := by
  induction names generalizing values store with
  | nil =>
    cases values with
    | nil =>
      simp only [decodeCalldata.insertValues, Option.some.injEq] at h
      subst h; exact hs
    | cons _ _ => simp [decodeCalldata.insertValues] at h
  | cons name names ih =>
    cases values with
    | nil => simp [decodeCalldata.insertValues] at h
    | cons value values =>
      simp only [decodeCalldata.insertValues] at h
      refine ih h (fun hmem => hk (List.mem_cons_of_mem _ hmem)) ?_
      have hne : name ≠ k := fun heq => hk (heq ▸ List.mem_cons_self)
      have hs' : k ∉ store := by simpa using hs
      simp [hne, hs']

theorem decodeArgs_get?_none {mode : DecodeMode} {names : List Ident} {types : List ABIType}
    {bytes : List UInt8} {store store' : Store} {n : Nat} {k : Ident}
    (h : decodeCalldata.decodeArgs mode names types bytes store = some (store', n))
    (hk : k ∉ names) (hs : store.get? k = none) : store'.get? k = none := by
  unfold decodeCalldata.decodeArgs at h
  split at h
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact hs
    · cases h
  · cases hhead : abiTupleHeadSize? types with
    | none => simp [hhead] at h
    | some headSize =>
      simp only [hhead, Option.bind_eq_bind, Option.bind_some] at h
      split at h
      · cases h
      · split at h
        · rename_i values endOffset _
          cases hins : decodeCalldata.insertValues names values store with
          | none => simp [hins] at h
          | some store'' =>
            simp only [hins, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            exact insertValues_get?_none hins hk hs
        · cases h

/-- **The locals of a transition are its parameters**: a name that is not a parameter is not
bound by the calldata decoder. -/
theorem decodeCalldata_get?_none {names : List Ident} {types : List ABIType}
    {calldata : ByteArray} {mode : DecodeMode} {store : Store} {k : Ident}
    (h : decodeCalldata names types calldata mode = some store) (hk : k ∉ names) :
    store.get? k = none := by
  have hempty : (∅ : Store).get? k = none := by simp
  unfold decodeCalldata at h
  simp only at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (simp only [Option.some.injEq] at h
       subst h
       exact decodeArgs_get?_none (by assumption) hk hempty)
    | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
       obtain ⟨values, -, hins⟩ := h
       exact insertValues_get?_none hins hk hempty)

end ABIFacts

end CallDepth
