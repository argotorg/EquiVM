import Proofs.CallDepth.Invariant
import Reasoning.SteleEffects
import Reasoning.SteleBody
import Reasoning.Storage

/-!
# Stele-side lemmas for contract invariants

What a proof that a specification preserves a contract invariant (`CallDepth.SpecPreserves`) needs
about the two ways a Stele execution changes the account map:

* a storage assignment to an elementary location writes one slot of the executing account, which
  updates the slot values and leaves all code alone (`Reasoning.SteleEffects`).  It keeps `Holds`
  for a property of the slot values that holds of the updated values (`holds_storageStore`);
* an external call is a message call one level deeper, so it preserves the invariant if those calls
  do (`callViaEVM_preserves`, `typedCallViaEVM_preserves`).
-/

namespace CallDepth

open Ethereum Ethereum.EVM Stele

variable {fork : Fork}

attribute [-simp] Std.ExtTreeMap.get?_eq_getElem?

/-! ## Storage slots -/

/-- An account that holds code exists. -/
theorem exists_account_of_holds {a : AccountAddress} {code : ByteArray} {P : Storage → Prop}
    (hcode0 : code.size ≠ 0) {σ : AccountMap} (hσ : Holds a code P σ) :
    ∃ acc, σ.get? a = some acc := by
  cases hget : σ.get? a with
  | some acc => exact ⟨acc, rfl⟩
  | none =>
    exfalso; apply hcode0
    rw [← hσ.1, getD_eq_of_get?_none hget]; rfl

/-- `Holds` for a property stated on the slot values, after a storage write to `a`. -/
theorem holds_storageStore {a : AccountAddress} {code : ByteArray} {S : (UInt256 → UInt256) → Prop}
    (hcode0 : code.size ≠ 0) {evm : EVM.State} (k w : UInt256)
    (hσ : Holds a code (fun st => S (fun k => st.getD k ⟨0⟩)) evm.accountMap)
    (hS : S (Function.update (slotsOf evm.accountMap a) k w)) :
    Holds a code (fun st => S (fun k => st.getD k ⟨0⟩))
      (Stele.EVM.storageStore evm a k w).accountMap := by
  obtain ⟨acc, hacc⟩ := exists_account_of_holds hcode0 hσ
  refine ⟨(Reasoning.Theory.code_storageStore evm a k w a).trans hσ.1, ?_⟩
  have h := Reasoning.Theory.slotsOf_storageStore hacc k w
  unfold slotsOf at h
  show S (fun k' => ((Stele.EVM.storageStore evm a k w).accountMap.getD a default).storage.getD k' ⟨0⟩)
  rw [h]
  exact hS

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
    obtain ⟨callGas, A_in, hΘ, -⟩ := hΘ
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

end CallDepth
