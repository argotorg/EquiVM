import Benchmarks.Safe.V2_0e91d99.ModuleStorage

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace Benchmarks.Safe.V2_0e91d99

def ownerLink (s : SlotMap) (key : UInt256) : UInt256 :=
  UInt256.land (s.load (mapSlot key ⟨2⟩)) solcAddrMask

def ownerLinkAt (σ : AccountMap) (I : ExecutionEnv) (key : UInt256) : UInt256 :=
  UInt256.land (solcSlotWordAt (mapSlot key ⟨2⟩) σ I) solcAddrMask

theorem ownerLink_eq_at (evm : EVM.State) (key : UInt256) :
    ownerLink evm.storage key = ownerLinkAt evm.accountMap evm.executionEnv key := by
  simp only [ownerLink, ownerLinkAt, solcSlotWordAt, storage_load_eq_solcSlotWord]

theorem ownerLinkAt_of_get? {σ : AccountMap} {I : ExecutionEnv} {acc : Account}
    (hacc : σ.get? I.codeOwner = some acc) (key : UInt256) :
    ownerLinkAt σ I key = ownerLink acc.storage key := by
  simp only [ownerLink, ownerLinkAt, solcSlotWordAt, solcSlotWord_of_get? hacc]

theorem ownerLinkAt_insert_storage (σ : AccountMap) (I : ExecutionEnv) (acc : Account)
    (s : SlotMap) (key : UInt256) :
    ownerLinkAt (σ.insert I.codeOwner { acc with storage := s }) I key = ownerLink s key := by
  simp [ownerLinkAt, ownerLink, solcSlotWordAt]

theorem safeOwnerSentinelSlot : mapSlot ⟨1⟩ ⟨2⟩ =
    UInt256.ofNat 105409183525425523237923285454331214386340807945685310246717412709691342439136
      := by
  native_decide

def writeOwnerLink (s : SlotMap) (key value : UInt256) : SlotMap :=
  s.store (mapSlot key ⟨2⟩)
    (setAddressOffset0Word (s.load (mapSlot key ⟨2⟩)) value)

theorem safeEvalOwnerLink (evm : EVM.State) {s : SlotMap} (hs : evm.storage = s)
    (locals : Store) (expr : Expr) (key : UInt256)
    (hbase : locals["owners"]? = none)
    (hcanon : key.toNat < EVM.addressModulus)
    (heval : evalExpr? config { contract := contract, locals := locals } evm expr =
      .ok (.address (AccountAddress.ofNat key.toNat))) :
    evalExpr? config { contract := contract, locals := locals } evm
      (.storage (ownersRef expr)) = .ok (.address (AccountAddress.ofNat (ownerLink s
        key).toNat)) := by
  apply evalExpr_storage_scalar_value (er := { base := "owners", steps :=
      [.mindex (.address (AccountAddress.ofNat key.toNat))] })
    (loc := addressOffset0Loc (mapSlot key ⟨2⟩))
  · exact hbase
  · simp [evalStorageRef, evalStorageRefSteps, evalStorageRefStep, ownersRef,
      heval, valueToKey?, EvalResult.bind, EvalResult.ofOption, bind, pure]
  · rfl
  · rfl
  · change some (StorageAddr.leaf (addrLoc (mapSlot
      (keyValueToWord (.address (AccountAddress.ofNat key.toNat))) ⟨2⟩))) = _
    rw [keyValueToWord_address_of_canonical key hcanon]
    rfl
  · rw [hs]
    exact storageLocLoad_address_offset0 s (mapSlot key ⟨2⟩)

theorem safeAssignOwnerLink {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (locals : Store)
    (expr : Expr) (key value : UInt256)
    (hbase : locals["owners"]? = none)
    (hkey : key.toNat < EVM.addressModulus) (hvalue : value.toNat < EVM.addressModulus)
    (heval : evalExpr? config { contract := contract, locals := locals }
      (evm₀.setStorage s) expr = .ok (.address (AccountAddress.ofNat key.toNat))) :
    assignStorageRef? config { contract := contract, locals := locals }
      (evm₀.setStorage s) .storage
      (ownersRef expr) (.address (AccountAddress.ofNat value.toNat)) =
      .ok ({ contract := contract, locals := locals }, evm₀.setStorage (writeOwnerLink s key value)) := by
  apply assignStorageRef_storage_scalar_value (er := { base := "owners", steps :=
      [.mindex (.address (AccountAddress.ofNat key.toNat))] })
    (loc := addressOffset0Loc (mapSlot key ⟨2⟩))
  · exact hbase
  · simp [evalStorageRef, evalStorageRefSteps, evalStorageRefStep, ownersRef,
      heval, valueToKey?, EvalResult.bind, EvalResult.ofOption, bind, pure]
  · rfl
  · rfl
  · change some (StorageAddr.leaf (addrLoc (mapSlot
      (keyValueToWord (.address (AccountAddress.ofNat key.toNat))) ⟨2⟩))) = _
    rw [keyValueToWord_address_of_canonical key hkey]
    rfl
  · exact .inl ⟨_, rfl⟩
  · exact storageLocStore_threaded hex
      (storageLocStore_address_offset0 s (mapSlot key ⟨2⟩) value hvalue)


/-- `writeOwnerLink` applied to the executing account of an arbitrary state. -/
def writeOwnerLinkOn (evm : EVM.State) (key value : UInt256) : EVM.State :=
  evm.setStorage (writeOwnerLink evm.storage key value)

theorem writeOwnerLinkOn_accountMap (evm : EVM.State) (key value : UInt256) :
    (writeOwnerLinkOn evm key value).accountMap =
      sstoreAccountMap evm.executionEnv.codeOwner evm.accountMap (mapSlot key ⟨2⟩)
        (setAddressOffset0Word (solcSlotWordAt (mapSlot key ⟨2⟩)
          evm.accountMap evm.executionEnv) value) := by
  simp only [writeOwnerLinkOn, writeOwnerLink, solcSlotWordAt, ← storage_load_eq_solcSlotWord]
  exact setStorage_storage_store_accountMap evm _ _

@[simp] theorem writeOwnerLinkOn_executionEnv (evm : EVM.State) (key value : UInt256) :
    (writeOwnerLinkOn evm key value).executionEnv = evm.executionEnv :=
  setStorage_executionEnv _ _

theorem writeOwnerLinkOn_σ₀ (evm : EVM.State) (key value : UInt256) :
    (writeOwnerLinkOn evm key value).σ₀ = evm.σ₀ :=
  setStorage_σ₀ _ _

theorem safeAssignOwnerLinkOn (evm : EVM.State) (locals : Store)
    (expr : Expr) (key value : UInt256)
    (hbase : locals["owners"]? = none)
    (hkey : key.toNat < EVM.addressModulus) (hvalue : value.toNat < EVM.addressModulus)
    (heval : evalExpr? config { contract := contract, locals := locals } evm expr =
      .ok (.address (AccountAddress.ofNat key.toNat))) :
    assignStorageRef? config { contract := contract, locals := locals } evm .storage
      (ownersRef expr) (.address (AccountAddress.ofNat value.toNat)) =
      .ok ({ contract := contract, locals := locals }, writeOwnerLinkOn evm key value) := by
  apply assignStorageRef_storage_scalar_value (er := { base := "owners", steps :=
      [.mindex (.address (AccountAddress.ofNat key.toNat))] })
    (loc := addressOffset0Loc (mapSlot key ⟨2⟩))
  · exact hbase
  · simp [evalStorageRef, evalStorageRefSteps, evalStorageRefStep, ownersRef,
      heval, valueToKey?, EvalResult.bind, EvalResult.ofOption, bind, pure]
  · rfl
  · rfl
  · change some (StorageAddr.leaf (addrLoc (mapSlot
      (keyValueToWord (.address (AccountAddress.ofNat key.toNat))) ⟨2⟩))) = _
    rw [keyValueToWord_address_of_canonical key hkey]
    rfl
  · exact .inl ⟨_, rfl⟩
  · exact storageLocStore_plain
      (storageLocStore_address_offset0 evm.storage (mapSlot key ⟨2⟩) value hvalue)

end Benchmarks.Safe.V2_0e91d99
