import Benchmarks.EAS.EAS.PackedSlice
import Reasoning.ExternalCall
open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
namespace Benchmarks.EAS.EAS

-- LIBRARY CANDIDATE: an ordered scalar prefix of a Solidity struct write.
structure ScalarFieldWrite where
  name : Ident
  loc : StorageLoc
  value : Value
  word : UInt256
  valueWord : valueToWord value = some word
  byteAligned : loc.bitOffset = none

def ScalarFieldWrite.apply (f : ScalarFieldWrite) (evm : EVM.State) : EVM.State :=
  EVM.storageStore evm evm.executionEnv.codeOwner f.loc.slot
    (packedSliceWord (EVM.storageLoad evm evm.executionEnv.codeOwner f.loc.slot) f.word
      (8*f.loc.offset.val) (8*f.loc.size.val))

def ScalarFieldWrite.applySlot (f : ScalarFieldWrite) (s : SlotMap) : SlotMap :=
  s.store f.loc.slot (packedSliceWord (s.load f.loc.slot) f.word (8*f.loc.offset.val) (8*f.loc.size.val))

-- LIBRARY CANDIDATE: reading the executing account's storage after replacing it.
theorem storageLoad_setStorage_present {evm : EVM.State}
    (hex : evm.accountMap.get? evm.executionEnv.codeOwner ≠ none) (s : SlotMap) (key : UInt256) :
    EVM.storageLoad (Stele.EVM.setStorage evm s) evm.executionEnv.codeOwner key = s.load key := by
  have h := Stele.EVM.storage_load (Stele.EVM.setStorage evm s) key
  rw [setStorage_executionEnv, storage_setStorage hex s] at h
  exact h.symm

theorem setStorage_applySlot (f : ScalarFieldWrite) (evm : EVM.State) (s : SlotMap) :
    Stele.EVM.setStorage evm (f.applySlot s) = f.apply (Stele.EVM.setStorage evm s) := by
  cases hacc : evm.accountMap.get? evm.executionEnv.codeOwner with
  | none =>
      rw [setStorage_of_get?_none hacc, setStorage_of_get?_none hacc, ScalarFieldWrite.apply,
        storageStore_absent evm _ hacc]
  | some acc =>
      have hex : evm.accountMap.get? evm.executionEnv.codeOwner ≠ none := by
        rw [hacc]; exact Option.some_ne_none _
      rw [ScalarFieldWrite.applySlot, setStorage_slotStore, ScalarFieldWrite.apply,
        setStorage_executionEnv, storageLoad_setStorage_present hex]

def ScalarFieldWrite.accounts (f : ScalarFieldWrite) (σ : AccountMap) (ee : ExecutionEnv) : AccountMap :=
  sstoreAccountMap ee.codeOwner σ f.loc.slot
    (packedSliceWord (solcSlotWord σ ee f.loc.slot) f.word (8*f.loc.offset.val) (8*f.loc.size.val))

def scalarFieldTypes (fs : List ScalarFieldWrite) : List (Ident × StorageType) :=
  fs.map fun f => (f.name,.elem f.loc.type)
def scalarFieldValues (fs : List ScalarFieldWrite) : List (Ident × Value) :=
  fs.map fun f => (f.name,f.value)
def writeScalarFields : List ScalarFieldWrite → EVM.State → EVM.State
  | [],evm => evm
  | f::fs,evm => writeScalarFields fs (f.apply evm)
def writeScalarSlots : List ScalarFieldWrite → SlotMap → SlotMap
  | [],s => s
  | f::fs,s => writeScalarSlots fs (f.applySlot s)

theorem setStorage_writeScalarSlots (fs : List ScalarFieldWrite) (evm : EVM.State) (s : SlotMap) :
    Stele.EVM.setStorage evm (writeScalarSlots fs s) =
      writeScalarFields fs (Stele.EVM.setStorage evm s) := by
  induction fs generalizing s with
  | nil => rfl
  | cons f fs ih =>
    simp only [writeScalarSlots, writeScalarFields]
    rw [ih, setStorage_applySlot]

def writeScalarAccounts : List ScalarFieldWrite → AccountMap → ExecutionEnv → AccountMap
  | [],σ,_ => σ
  | f::fs,σ,ee => writeScalarAccounts fs (f.accounts σ ee) ee

theorem writeScalarFields_sourceState {s0 ee σ evm} (hs : SourceState s0 ee σ evm) (fs : List ScalarFieldWrite) :
    SourceState s0 ee (writeScalarAccounts fs σ ee) (writeScalarFields fs evm) := by
  induction fs generalizing evm σ with
  | nil => exact hs
  | cons f fs ih => exact ih (hs.readModifyWrite f.loc.slot
      (fun old => packedSliceWord old f.word (8*f.loc.offset.val) (8*f.loc.size.val)))

theorem solidityWriteFields_scalarPrefix (layout : StorageLayout) (er : EvaledStorageRef)
    (fs : List ScalarFieldWrite) (s : SlotMap) (tailTypes : List (Ident × StorageType)) (tailValues : List (Ident × Value))
    (hloc : ∀ f ∈ fs, layout {er with steps := er.steps ++ [.field f.name]} = some (.leaf f.loc)) :
    solidityWriteFields? layout s er (scalarFieldTypes fs ++ tailTypes) (scalarFieldValues fs ++ tailValues) =
      solidityWriteFields? layout (writeScalarSlots fs s) er tailTypes tailValues := by
  induction fs generalizing s with
  | nil => rfl
  | cons f fs ih =>
    simp only [scalarFieldTypes,scalarFieldValues,List.map_cons,List.cons_append]
    rw [solidityWriteFields?,if_pos rfl,solidityWriteStorage?]
    simp only [solidityLeafLoc?_of_leaf (hloc f (List.mem_cons_self)),EvalResult.ofOption,EvalResult.bind,bind,
      storageLocStore_packedSlice_slot s f.loc f.value f.word f.byteAligned f.valueWord]
    exact ih (f.applySlot s) (fun x hx => hloc x (List.mem_cons_of_mem f hx))

end Benchmarks.EAS.EAS
