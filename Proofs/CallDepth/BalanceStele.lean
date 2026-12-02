import Proofs.CallDepth.Balance
import Proofs.CallDepth.Stele

/-!
# Stele-side lemmas for invariants that read the balance

The counterpart of `Proofs.CallDepth.Stele` for `HoldsB`:

* a storage write changes no balance (`balOf_storageStore`, `totalEth_storageStore`);
* an external call made by the specification from the account `a` keeps `Q i`, if `Q i` holds of
  the balance without the value sent and the calls one level deeper keep it
  (`callViaEVM_keeps`, `typedCallViaEVM_keeps`).  A call that fails changes no account;
* the code keeps what the specification it refines keeps (`calls_keep_of_refinement`).
-/

namespace CallDepth

open Ethereum Ethereum.EVM Stele

variable {fork : Fork}

attribute [-simp] Std.ExtTreeMap.get?_eq_getElem?

/-! ## Storage writes -/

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

/-! ## External calls -/

section Calls

variable {ι : Type} {a : AccountAddress} {code : ByteArray} {H : BlockHeader} {T : ℕ}
  {Q : ι → Storage → ℕ → Prop}

/-- The balance check of a call, on `balOf`. -/
theorem toNat_le_balOf_of_le {σ : AccountMap} {x : AccountAddress} {v : UInt256}
    (h : v ≤ (σ.get? x |>.elim ⟨0⟩ (·.balance))) : v.toNat ≤ balOf σ x := by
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

/-- **An external call made from the account `a`.**  The environment is unchanged, the total
balance is still at most `T`, a call that fails changes no account, and `Q i` holds afterwards if
it held of the balance of `a` without the value sent. -/
theorem callViaEVM_keeps (hcons : EthConserved) (hT : T < UInt256.size)
    (hmono : ∀ i, BalMono (Q i)) {evm evm' : EVM.State} {target : EVM.Address} {value : ℤ}
    {calldata : EVM.Bytes} {z : Bool} {out : EVM.Bytes} {perm : Bool}
    (hrely : CallsKeep a code H T Q (evm.executionEnv.depth.val + 1))
    (hco : evm.executionEnv.codeOwner = a) (hH : evm.executionEnv.header = H)
    (hsize : target = a → calldata.size < UInt256.size)
    (htot : totalEth evm.accountMap ≤ T)
    (hcode : (evm.accountMap.getD a default).code = code)
    (h : callViaEVM fork evm target value calldata (z, evm', out) perm) :
    evm'.executionEnv = evm.executionEnv ∧ totalEth evm'.accountMap ≤ T ∧
      (z = false → evm'.accountMap = evm.accountMap) ∧
      ∀ i, Q i (evm.accountMap.getD a default).storage
          (balOf evm.accountMap a - (EVM.wordOfInt value).toNat) →
        HoldsB a code (Q i) evm'.accountMap := by
  cases h with
  | callMade hword hΘ hevm hbal hdepth =>
    obtain ⟨callGas, A_in, hΘ⟩ := hΘ
    subst hevm hword
    have hv : (EVM.wordOfInt value).toNat ≤ balOf evm.accountMap a := by
      rw [← hco]
      exact toNat_le_balOf_of_le hbal
    have hd : evm.executionEnv.depth.val + 1 ≤ (evm.executionEnv.depth + 1).val := by
      have hlt : evm.executionEnv.depth.val < 1024 := by
        have := evm.executionEnv.depth.isLt
        have hne : evm.executionEnv.depth.val ≠ 1024 := fun h => hdepth (Fin.ext h)
        omega
      rw [Fin.val_add_eq_of_add_lt (by simpa using (by omega : evm.executionEnv.depth.val + 1 < 1025))]
      simp
    rw [hco, hH] at hΘ
    refine ⟨rfl, ?_, ?_, ?_⟩
    · exact le_trans
        (hcons _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv (lt_of_le_of_lt htot hT) hΘ.symm)
        htot
    · intro hz
      subst hz
      exact Theta_accountMap_of_false hΘ.symm
    · intro i hQ
      refine hrely i fork _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hsize htot hv hcode ?_ hΘ.symm
      unfold debitedBal
      rw [if_pos rfl]
      exact hQ
  | callNotMade hA hevm _ =>
    subst hevm
    exact ⟨rfl, htot, fun _ => rfl, fun i hQ => ⟨hcode, hmono i _ _ _ (Nat.sub_le _ _) hQ⟩⟩

/-- `callViaEVM_keeps` for a typed external call. -/
theorem typedCallViaEVM_keeps (hcons : EthConserved) (hT : T < UInt256.size)
    (hmono : ∀ i, BalMono (Q i)) {cfg : Config} {evm evm' : EVM.State} {target : EVM.Address}
    {name : Ident} {value : ℤ} {args : List Value} {z : Bool} {out : EVM.Bytes} {perm : Bool}
    (hrely : CallsKeep a code H T Q (evm.executionEnv.depth.val + 1))
    (hco : evm.executionEnv.codeOwner = a) (hH : evm.executionEnv.header = H)
    (hsize : ∀ calldata, cfg.externalABI.encode? name args = some calldata →
      calldata.size < UInt256.size)
    (htot : totalEth evm.accountMap ≤ T)
    (hcode : (evm.accountMap.getD a default).code = code)
    (h : typedCallViaEVM fork cfg evm target name value args (z, evm', out) perm) :
    evm'.executionEnv = evm.executionEnv ∧ totalEth evm'.accountMap ≤ T ∧
      (z = false → evm'.accountMap = evm.accountMap) ∧
      ∀ i, Q i (evm.accountMap.getD a default).storage
          (balOf evm.accountMap a - (EVM.wordOfInt value).toNat) →
        HoldsB a code (Q i) evm'.accountMap := by
  obtain ⟨calldata, henc, hcall⟩ := h
  exact callViaEVM_keeps hcons hT hmono hrely hco hH (fun _ => hsize calldata henc) htot hcode
    hcall

end Calls

/-! ## Refinement -/

section Refinement

variable {ι : Type} {a : AccountAddress} {code : ByteArray} {H : BlockHeader} {T : ℕ}
  {Q : ι → Storage → ℕ → Prop}

/-- A run of the specification in the account `a`, in the block `H`, keeps each `Q i`, provided
the calls one level deeper keep every `Q j`.  As in `OwnRunsKeep`, the run starts after the value
of the call has been credited. -/
def SpecKeeps (cfg : Config) (contract : ContractDecl) (immutables : Store)
    (a : AccountAddress) (code : ByteArray) (H : BlockHeader) (T : ℕ)
    (Q : ι → Storage → ℕ → Prop) : Prop :=
  ∀ (i : ι) (fork : Fork) (σ σ₀ : AccountMap) (g : UInt256) (A : Substate) (I : ExecutionEnv)
    (b₀ : ℕ) (frame : Frame) (final : EVM.State) (ret : Option (List Value))
    (rc : ReturnConvention),
    I.codeOwner = a →
    I.header = H →
    totalEth σ ≤ T →
    (σ.getD a default).code = code →
    balOf σ a = b₀ + I.weiValue.toNat →
    Q i (σ.getD a default).storage b₀ →
    CallsKeep a code H T Q (I.depth.val + 1) →
    steleExec fork cfg contract immutables σ σ₀ g A I (.returned frame final ret) rc →
    HoldsB a code (Q i) final.accountMap

/-- The code keeps what the specification it refines keeps. -/
theorem ownRunsKeep_of_refinement {cfg : Config} {contract : ContractDecl} {immutables : Store}
    (hrefines : runtimeRefinement cfg code contract immutables)
    (hspec : SpecKeeps cfg contract immutables a code H T Q) : OwnRunsKeep a code H T Q := by
  intro i fork σ σ₀ g A I b₀ σ' g' A' out hcode howner hsize hH htot hc hbal hQ hrely hΞ
  obtain ⟨hrun⟩ := hrefines
  cases hrun fork (supportedForks_mem fork) σ σ₀ g A I hcode hsize with
  | execution hΞ' hstele hequiv =>
    obtain rfl := hΞ'.symm.trans hΞ
    cases hequiv with
    | success h1 h2 h3 _ =>
      cases h1
      subst h2 h3
      exact hspec i fork σ σ₀ g A I b₀ _ _ _ _ howner hH htot hc hbal hQ hrely hstele
    | revert h1 _ => cases h1
    | noMatch h1 _ => cases h1
    | decodingFailed h1 _ => cases h1
    | invalidHalt h1 _ => cases h1
    | staticHalt h1 _ => cases h1
  | outOfGas hΞ' => cases hΞ'.symm.trans hΞ

/-- **Every message call keeps each `Q i`**, if every run of the specification does whenever the
calls it makes keep every `Q j`. -/
theorem calls_keep_of_refinement {cfg : Config} {contract : ContractDecl} {immutables : Store}
    (hloc : BalanceLocality) (hcode0 : code.size ≠ 0) (hcode23 : code.size ≠ 23)
    (hT : T < UInt256.size) (hmono : ∀ i, BalMono (Q i))
    (hrefines : runtimeRefinement cfg code contract immutables)
    (hspec : SpecKeeps cfg contract immutables a code H T Q) : CallsKeep a code H T Q 0 :=
  calls_keep hloc hcode0 hcode23 hT hmono (ownRunsKeep_of_refinement hrefines hspec)

end Refinement

end CallDepth
