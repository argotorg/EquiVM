import Reasoning.PackedStorage

/-!
# EVM-level wrappers for slot-map storage lemmas

`Reasoning.PackedStorage` states its packed-field lemmas over a `SlotMap`. These restate them at
the `Stele.EVM.storage evm` / `Stele.EVM.setStorage evm` lift, in terms of
`Stele.EVM.storageLoad` / `Stele.EVM.storageStore`, matching the `_own` lemmas at the end of
`Reasoning.Storage`.
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory

set_option autoImplicit false

namespace Benchmarks.Dss

theorem storageLocLoad_uint48_offset0_own (evm : EVM.State) (slot : UInt256) :
    storageLocLoad (Stele.EVM.storage evm) (packedUInt48Loc slot ⟨0, by decide⟩ (by decide)) =
      .int (Int.ofNat (UInt256.land
        (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner slot)
        uint48Mask).toNat) := by
  rw [storageLocLoad_uint48_offset0 (Stele.EVM.storage evm) slot]
  simp only [Stele.EVM.storage_load]

theorem storageLocLoad_uint48_offset6_own (evm : EVM.State) (slot : UInt256) :
    storageLocLoad (Stele.EVM.storage evm) (packedUInt48Loc slot ⟨6, by decide⟩ (by decide)) =
      .int (Int.ofNat (UInt256.land
        (UInt256.div (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner slot)
          (UInt256.ofNat (256 ^ 6)))
        uint48Mask).toNat) := by
  rw [storageLocLoad_uint48_offset6 (Stele.EVM.storage evm) slot]
  simp only [Stele.EVM.storage_load]

theorem storageLocLoad_uint48_offset20_own (evm : EVM.State) (slot : UInt256) :
    storageLocLoad (Stele.EVM.storage evm) (packedUInt48Loc slot ⟨20, by decide⟩ (by decide)) =
      .int (Int.ofNat (UInt256.land
        (UInt256.div (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner slot)
          (UInt256.ofNat (256 ^ 20)))
        uint48Mask).toNat) := by
  rw [storageLocLoad_uint48_offset20 (Stele.EVM.storage evm) slot]
  simp only [Stele.EVM.storage_load]

theorem storageLocLoad_uint48_offset26_own (evm : EVM.State) (slot : UInt256) :
    storageLocLoad (Stele.EVM.storage evm) (packedUInt48Loc slot ⟨26, by decide⟩ (by decide)) =
      .int (Int.ofNat (UInt256.land
        (UInt256.div (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner slot)
          (UInt256.ofNat (256 ^ 26)))
        uint48Mask).toNat) := by
  rw [storageLocLoad_uint48_offset26 (Stele.EVM.storage evm) slot]
  simp only [Stele.EVM.storage_load]

theorem storageLocStore_uint48_offset0_word_own (evm : EVM.State) (slot data : UInt256) :
    (storageLocStore (Stele.EVM.storage evm) (packedUInt48Loc slot ⟨0, by decide⟩ (by decide))
        (.int (Int.ofNat data.toNat % packedUInt48Modulus))).map (Stele.EVM.setStorage evm) =
      some (Stele.EVM.storageStore evm evm.executionEnv.codeOwner slot
        (setUint48Offset0Word (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner slot) data)) := by
  rw [storageLocStore_uint48_offset0_word (Stele.EVM.storage evm) slot data]
  simp

theorem storageLocStore_uint48_offset6_word_own (evm : EVM.State) (slot data : UInt256) :
    (storageLocStore (Stele.EVM.storage evm) (packedUInt48Loc slot ⟨6, by decide⟩ (by decide))
        (.int (Int.ofNat data.toNat % packedUInt48Modulus))).map (Stele.EVM.setStorage evm) =
      some (Stele.EVM.storageStore evm evm.executionEnv.codeOwner slot
        (setUint48Offset6Word (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner slot) data)) := by
  rw [storageLocStore_uint48_offset6_word (Stele.EVM.storage evm) slot data]
  simp

theorem storageLocStore_uint48_offset20_word_own (evm : EVM.State) (slot data : UInt256) :
    (storageLocStore (Stele.EVM.storage evm) (packedUInt48Loc slot ⟨20, by decide⟩ (by decide))
        (.int (Int.ofNat data.toNat % packedUInt48Modulus))).map (Stele.EVM.setStorage evm) =
      some (Stele.EVM.storageStore evm evm.executionEnv.codeOwner slot
        (setUint48Offset20Word (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner slot) data)) := by
  rw [storageLocStore_uint48_offset20_word (Stele.EVM.storage evm) slot data]
  simp

theorem storageLocStore_uint48_offset26_word_own (evm : EVM.State) (slot data : UInt256) :
    (storageLocStore (Stele.EVM.storage evm) (packedUInt48Loc slot ⟨26, by decide⟩ (by decide))
        (.int (Int.ofNat data.toNat % packedUInt48Modulus))).map (Stele.EVM.setStorage evm) =
      some (Stele.EVM.storageStore evm evm.executionEnv.codeOwner slot
        (setUint48Offset26Word (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner slot) data)) := by
  rw [storageLocStore_uint48_offset26_word (Stele.EVM.storage evm) slot data]
  simp

theorem storageLocStore_uint48_offset20_zero_own (evm : EVM.State) (slot : UInt256) :
    (storageLocStore (Stele.EVM.storage evm) (packedUInt48Loc slot ⟨20, by decide⟩ (by decide))
        (.int 0)).map (Stele.EVM.setStorage evm) =
      some (Stele.EVM.storageStore evm evm.executionEnv.codeOwner slot
        (clearUint48Offset20Word (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner slot))) := by
  rw [storageLocStore_uint48_offset20_zero (Stele.EVM.storage evm) slot]
  simp

theorem storageLocStore_uint48_offset26_zero_own (evm : EVM.State) (slot : UInt256) :
    (storageLocStore (Stele.EVM.storage evm) (packedUInt48Loc slot ⟨26, by decide⟩ (by decide))
        (.int 0)).map (Stele.EVM.setStorage evm) =
      some (Stele.EVM.storageStore evm evm.executionEnv.codeOwner slot
        (clearUint48Offset26Word (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner slot))) := by
  rw [storageLocStore_uint48_offset26_zero (Stele.EVM.storage evm) slot]
  simp

theorem storageLocStore_addr_zero_own (evm : EVM.State) (slot : UInt256) :
    (storageLocStore (Stele.EVM.storage evm) (addressOffset0Loc slot) (.int 0)).map
        (Stele.EVM.setStorage evm) =
      some (Stele.EVM.storageStore evm evm.executionEnv.codeOwner slot
        (setAddressOffset0Word (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner slot) ⟨0⟩)) := by
  rw [storageLocStore_addr_zero (Stele.EVM.storage evm) slot]
  simp

theorem storageLocStore_bool_offset1_own (evm : EVM.State) (slot : UInt256) (value : Bool) :
    (storageLocStore (Stele.EVM.storage evm) (packedBoolLocAt slot 1) (.bool value)).map
        (Stele.EVM.setStorage evm) =
      some (Stele.EVM.storageStore evm evm.executionEnv.codeOwner slot
        (setBoolOffset1Word (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner slot) value)) := by
  rw [storageLocStore_bool_offset1 (Stele.EVM.storage evm) slot value]
  simp

theorem storageLocStore_bool_true_offset20_own (evm : EVM.State) (slot : UInt256) :
    (storageLocStore (Stele.EVM.storage evm) (packedBoolLocAt slot 20) (.bool true)).map
        (Stele.EVM.setStorage evm) =
      some (Stele.EVM.storageStore evm evm.executionEnv.codeOwner slot
        (setBoolTrueOffset20Word (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner slot))) := by
  rw [storageLocStore_bool_true_offset20 (Stele.EVM.storage evm) slot]
  simp

/-- Two successive slot writes on the executing account's storage, where the second write's value
may depend on the slot map after the first write, are two successive `storageStore`s. -/
theorem setStorage_store_store (evm : EVM.State) (k₁ v₁ k₂ : UInt256)
    (f : UInt256 → UInt256) :
    Stele.EVM.setStorage evm
        (((Stele.EVM.storage evm).store k₁ v₁).store k₂
          (f (((Stele.EVM.storage evm).store k₁ v₁).load k₂))) =
      Stele.EVM.storageStore
        (Stele.EVM.storageStore evm evm.executionEnv.codeOwner k₁ v₁)
        evm.executionEnv.codeOwner k₂
        (f (Stele.EVM.storageLoad
          (Stele.EVM.storageStore evm evm.executionEnv.codeOwner k₁ v₁)
          evm.executionEnv.codeOwner k₂)) := by
  cases hacc : evm.accountMap.get? evm.executionEnv.codeOwner with
  | none =>
      rw [setStorage_of_get?_none hacc, storageStore_absent evm _ hacc,
        storageStore_absent evm _ hacc]
  | some acc =>
      have hne : evm.accountMap.get? evm.executionEnv.codeOwner ≠ none := by
        rw [hacc]; exact Option.some_ne_none _
      have h1 : Stele.EVM.storageStore evm evm.executionEnv.codeOwner k₁ v₁ =
          Stele.EVM.setStorage evm ((Stele.EVM.storage evm).store k₁ v₁) :=
        (Stele.EVM.setStorage_store evm k₁ v₁).symm
      have hown := storage_setStorage hne ((Stele.EVM.storage evm).store k₁ v₁)
      rw [h1]
      have henv := setStorage_executionEnv evm ((Stele.EVM.storage evm).store k₁ v₁)
      rw [← henv, ← Stele.EVM.storage_load, hown, ← Stele.EVM.setStorage_store, hown,
        setStorage_setStorage]

/-- A storage write to the executing account keeps that account present. -/
theorem storageStore_own_get?_ne_none {evm : EVM.State}
    (hex : evm.accountMap.get? evm.executionEnv.codeOwner ≠ none) (k v : UInt256) :
    (Stele.EVM.storageStore evm evm.executionEnv.codeOwner k v).accountMap.get?
        evm.executionEnv.codeOwner ≠ none := by
  obtain ⟨acc, hacc⟩ := Option.ne_none_iff_exists'.1 hex
  rw [← Stele.EVM.setStorage_store, setStorage_of_get? hacc]
  simp [State.setAccount]

/-- When the executing account exists, its storage after a `storageStore` is the slot-map store. -/
theorem storage_storageStore {evm : EVM.State}
    (hex : evm.accountMap.get? evm.executionEnv.codeOwner ≠ none) (k v : UInt256) :
    Stele.EVM.storage (Stele.EVM.storageStore evm evm.executionEnv.codeOwner k v) =
      (Stele.EVM.storage evm).store k v := by
  rw [← Stele.EVM.setStorage_store, storage_setStorage hex]

/-- Writing back the executing account's storage of a later state obtained by a `storageStore`. -/
theorem setStorage_storage_storageStore (evm E : EVM.State)
    (henv : E.executionEnv = evm.executionEnv)
    (hex : E.accountMap.get? E.executionEnv.codeOwner ≠ none) (k v : UInt256) :
    Stele.EVM.setStorage evm
        (Stele.EVM.storage (Stele.EVM.storageStore E E.executionEnv.codeOwner k v)) =
      Stele.EVM.storageStore (Stele.EVM.setStorage evm (Stele.EVM.storage E))
        E.executionEnv.codeOwner k v := by
  rw [storage_storageStore hex, setStorage_slotStore, henv]

/-- `s` is the executing account's storage map of `E`, where `E` is `evm` with its own storage
replaced by `s` (when the account is absent, `E = evm` and `s` is irrelevant). Used to carry a
chain of slot-map writes from a storage backend over to a chain of `storageStore`s. -/
def StorageRel (evm : EVM.State) (s : SlotMap) (E : EVM.State) : Prop :=
  Stele.EVM.setStorage evm s = E ∧ E.executionEnv = evm.executionEnv ∧
    (evm.accountMap.get? evm.executionEnv.codeOwner ≠ none → Stele.EVM.storage E = s)

theorem StorageRel.refl (evm : EVM.State) :
    StorageRel evm (Stele.EVM.storage evm) evm :=
  ⟨setStorage_storage evm, rfl, fun _ => rfl⟩

theorem StorageRel.store {evm : EVM.State} {s : SlotMap} {E : EVM.State}
    (h : StorageRel evm s E) (k : UInt256) (f : UInt256 → UInt256) :
    StorageRel evm (s.store k (f (s.load k)))
      (Stele.EVM.storageStore E E.executionEnv.codeOwner k
        (f (Stele.EVM.storageLoad E E.executionEnv.codeOwner k))) := by
  obtain ⟨hE, henv, hown⟩ := h
  cases hacc : evm.accountMap.get? evm.executionEnv.codeOwner with
  | none =>
      have hEeq : E = evm := by rw [← hE, setStorage_of_get?_none hacc]
      subst hEeq
      refine ⟨?_, ?_, ?_⟩
      · rw [setStorage_of_get?_none hacc, storageStore_absent _ _ hacc]
      · rw [storageStore_absent _ _ hacc]
      · intro hne; exact absurd hacc hne
  | some acc =>
      have hex : evm.accountMap.get? evm.executionEnv.codeOwner ≠ none := by
        rw [hacc]; exact Option.some_ne_none _
      have hs := hown hex
      subst hE
      rw [← Stele.EVM.storage_load, hs, ← Stele.EVM.setStorage_store, hs,
        setStorage_setStorage]
      exact ⟨rfl, setStorage_executionEnv _ _, fun _ => storage_setStorage hex _⟩

end Benchmarks.Dss
