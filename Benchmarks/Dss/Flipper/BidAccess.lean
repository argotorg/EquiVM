import Reasoning.WordArithmetic
import Benchmarks.Dss.Flipper.BidStorage

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Benchmarks.Dss.Flipper

/-! ## Generic accessors for `bids[id]` fields -/


abbrev bidEvaledRefOfWord (id : UInt256) (field : Ident) : EvaledStorageRef :=
  { base := "bids", steps := [.mindex (.int (Int.ofNat id.toNat)), .field field] }

abbrev bidSlotOfWord (id : UInt256) (offset : UInt256) : UInt256 :=
  bidBaseOfWord id + offset

abbrev bidBidWord (id : UInt256) (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  solcSlotWordAt (bidBaseOfWord id) σ I

abbrev bidLotWord (id : UInt256) (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  solcSlotWordAt (bidSlotOfWord id ⟨1⟩) σ I

abbrev bidPackedWord (id : UInt256) (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  solcSlotWordAt (bidPackedSlotOfWord id) σ I

abbrev bidGuyWord (id : UInt256) (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  solcAddressSlotWord (bidPackedSlotOfWord id) σ I

abbrev bidTicWord (id : UInt256) (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  flipperUint48Offset20Word (bidPackedSlotOfWord id) σ I

abbrev bidEndWord (id : UInt256) (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  flipperUint48Offset26Word (bidPackedSlotOfWord id) σ I

abbrev bidUsrWord (id : UInt256) (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  solcAddressSlotWord (bidSlotOfWord id ⟨3⟩) σ I

abbrev bidGalWord (id : UInt256) (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  solcAddressSlotWord (bidSlotOfWord id ⟨4⟩) σ I

abbrev bidTabWord (id : UInt256) (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  solcSlotWordAt (bidSlotOfWord id ⟨5⟩) σ I

theorem bidBase_eq_bidsBase (id : UInt256) :
    bidsBase (.int (Int.ofNat id.toNat)) = bidBaseOfWord id := by
  simpa [bidBaseOfWord] using bidsBase_intOfNatWord id

theorem evalStorageRef_bidField_of_get_id {evm : EVM.State} {locals : Store}
    {id : UInt256} {field : Ident}
    (hid : locals.get? "id" = some (.int (Int.ofNat id.toNat))) :
    evalStorageRef config { contract := contract, locals := locals } evm
      (bidsF (.var "id") field) = .ok (bidEvaledRefOfWord id field) := by
  rw [evalStorageRef, bidsF]
  simp only [evalStorageRefSteps, evalStorageRefStep, evalExpr?, EvalResult.bind, bind,
    pure, EvalResult.ofOption]
  rw [hid]
  simp [bidEvaledRefOfWord, valueToKey?]

theorem evalExpr_bidBid_of_get_id_evm {evm : EVM.State} {locals : Store}
    {id : UInt256}
    (hid : locals.get? "id" = some (.int (Int.ofNat id.toNat)))
    (hbids : locals.get? "bids" = none) :
    evalExpr? config { contract := contract, locals := locals } evm
      (.storage (bidsF (.var "id") "bid")) =
        .ok (.int (Int.ofNat (evm.storage.load (bidBaseOfWord id)).toNat)) := by
  rw [evalExpr_storage_scalar (hbackend := rfl)
    (t := .int uint256Int)
    (loc := wordLoc (bidBaseOfWord id))
    (hbase := hbids)
    (her := evalStorageRef_bidField_of_get_id (evm := evm) (locals := locals)
      (id := id) (field := "bid") hid)
    (hty := by
      simp [storageTypeAt?, storageTypeStep?, bidEvaledRefOfWord, contract, storageDecls,
        BidStructTy, uint256St])
    (hloc := by
      simp [config, storageLayout, solidityStorageBackend, storageLayoutRaw,
        bidEvaledRefOfWord, bidBaseOfWord]
      unfold bidsBase mapSlot solcMappingSlot
      rw [keyValueToWord_uint256_natCast])]
  exact congrArg EvalResult.ok
    (storageLocLoad_uint256 evm.storage (bidBaseOfWord id))

theorem evalExpr_bidBid_of_get_id {σ σ₀ A I} {g : Sat256} {locals : Store}
    {id : UInt256}
    (hid : locals.get? "id" = some (.int (Int.ofNat id.toNat)))
    (hbids : locals.get? "bids" = none) :
    evalExpr? config { contract := contract, locals := locals }
      (initState σ σ₀ g A I) (.storage (bidsF (.var "id") "bid")) =
        .ok (.int (Int.ofNat (bidBidWord id σ I).toNat)) := by
  rw [evalExpr_bidBid_of_get_id_evm hid hbids, storage_initState_load]
  rfl

theorem evalExpr_bidLot_of_get_id_evm {evm : EVM.State} {locals : Store}
    {id : UInt256}
    (hid : locals.get? "id" = some (.int (Int.ofNat id.toNat)))
    (hbids : locals.get? "bids" = none) :
    evalExpr? config { contract := contract, locals := locals } evm
      (.storage (bidsF (.var "id") "lot")) =
        .ok (.int (Int.ofNat (evm.storage.load (bidSlotOfWord id ⟨1⟩)).toNat)) := by
  rw [evalExpr_storage_scalar (hbackend := rfl)
    (t := .int uint256Int)
    (loc := wordLoc (bidSlotOfWord id ⟨1⟩))
    (hbase := hbids)
    (her := evalStorageRef_bidField_of_get_id (evm := evm) (locals := locals)
      (id := id) (field := "lot") hid)
    (hty := by
      simp [storageTypeAt?, storageTypeStep?, bidEvaledRefOfWord, contract, storageDecls,
        BidStructTy, uint256St])
    (hloc := by
      simp [config, storageLayout, solidityStorageBackend, storageLayoutRaw,
        bidEvaledRefOfWord, bidSlotOfWord, bidBaseOfWord]
      unfold bidsBase mapSlot solcMappingSlot
      rw [keyValueToWord_uint256_natCast])]
  exact congrArg EvalResult.ok
    (storageLocLoad_uint256 evm.storage (bidSlotOfWord id ⟨1⟩))

theorem evalExpr_bidLot_of_get_id {σ σ₀ A I} {g : Sat256} {locals : Store}
    {id : UInt256}
    (hid : locals.get? "id" = some (.int (Int.ofNat id.toNat)))
    (hbids : locals.get? "bids" = none) :
    evalExpr? config { contract := contract, locals := locals }
      (initState σ σ₀ g A I) (.storage (bidsF (.var "id") "lot")) =
        .ok (.int (Int.ofNat (bidLotWord id σ I).toNat)) := by
  rw [evalExpr_bidLot_of_get_id_evm hid hbids, storage_initState_load]
  rfl

theorem evalExpr_bidGuy_of_get_id_evm {evm : EVM.State} {locals : Store}
    {id : UInt256}
    (hid : locals.get? "id" = some (.int (Int.ofNat id.toNat)))
    (hbids : locals.get? "bids" = none) :
    evalExpr? config { contract := contract, locals := locals } evm
      (.storage (bidsF (.var "id") "guy")) =
        .ok (.address (AccountAddress.ofNat
          (UInt256.land (evm.storage.load (bidPackedSlotOfWord id))
            solcAddrMask).toNat)) := by
  rw [evalExpr_storage_scalar (hbackend := rfl)
    (t := .address)
    (loc := addrLoc (bidPackedSlotOfWord id))
    (hbase := hbids)
    (her := evalStorageRef_bidField_of_get_id (evm := evm) (locals := locals)
      (id := id) (field := "guy") hid)
    (hty := by
      simp [storageTypeAt?, storageTypeStep?, bidEvaledRefOfWord, contract, storageDecls,
        BidStructTy, addrSt])
    (hloc := by
      simp [config, storageLayout, solidityStorageBackend, storageLayoutRaw,
        bidEvaledRefOfWord, bidPackedSlotOfWord, bidBaseOfWord]
      unfold bidsBase mapSlot solcMappingSlot
      rw [keyValueToWord_uint256_natCast])]
  exact congrArg EvalResult.ok
    (storageLocLoad_address_offset0 evm.storage (bidPackedSlotOfWord id))

theorem evalExpr_bidGuy_of_get_id {σ σ₀ A I} {g : Sat256} {locals : Store}
    {id : UInt256}
    (hid : locals.get? "id" = some (.int (Int.ofNat id.toNat)))
    (hbids : locals.get? "bids" = none) :
    evalExpr? config { contract := contract, locals := locals }
      (initState σ σ₀ g A I) (.storage (bidsF (.var "id") "guy")) =
        .ok (.address (AccountAddress.ofNat (bidGuyWord id σ I).toNat)) := by
  rw [evalExpr_bidGuy_of_get_id_evm hid hbids, storage_initState_load]
  rfl

theorem evalExpr_bidTic_of_get_id_evm {evm : EVM.State} {locals : Store}
    {id : UInt256}
    (hid : locals.get? "id" = some (.int (Int.ofNat id.toNat)))
    (hbids : locals.get? "bids" = none) :
    evalExpr? config { contract := contract, locals := locals } evm
      (.storage (bidsF (.var "id") "tic")) =
        .ok (.int (Int.ofNat (UInt256.land
          (UInt256.div (evm.storage.load (bidPackedSlotOfWord id))
            uint48Divisor20) uint48Mask).toNat)) := by
  rw [evalExpr_storage_scalar (hbackend := rfl)
    (t := .int uint48Int)
    (loc := uint48Loc (bidPackedSlotOfWord id) ⟨20, by decide⟩ (by decide))
    (hbase := hbids)
    (her := evalStorageRef_bidField_of_get_id (evm := evm) (locals := locals)
      (id := id) (field := "tic") hid)
    (hty := by
      simp [storageTypeAt?, storageTypeStep?, bidEvaledRefOfWord, contract, storageDecls,
        BidStructTy, uint48St])
    (hloc := by
      simp [config, storageLayout, solidityStorageBackend, storageLayoutRaw,
        bidEvaledRefOfWord, bidPackedSlotOfWord, bidBaseOfWord]
      unfold bidsBase mapSlot solcMappingSlot
      rw [keyValueToWord_uint256_natCast])]
  exact congrArg EvalResult.ok
    (flipperStorageLocLoad_uint48_offset20 evm.storage (bidPackedSlotOfWord id))

theorem evalExpr_bidTic_of_get_id {σ σ₀ A I} {g : Sat256} {locals : Store}
    {id : UInt256}
    (hid : locals.get? "id" = some (.int (Int.ofNat id.toNat)))
    (hbids : locals.get? "bids" = none) :
    evalExpr? config { contract := contract, locals := locals }
      (initState σ σ₀ g A I) (.storage (bidsF (.var "id") "tic")) =
        .ok (.int (Int.ofNat (bidTicWord id σ I).toNat)) := by
  rw [evalExpr_bidTic_of_get_id_evm hid hbids, storage_initState_load]
  rfl

theorem evalExpr_bidEnd_of_get_id_evm {evm : EVM.State} {locals : Store}
    {id : UInt256}
    (hid : locals.get? "id" = some (.int (Int.ofNat id.toNat)))
    (hbids : locals.get? "bids" = none) :
    evalExpr? config { contract := contract, locals := locals } evm
      (.storage (bidsF (.var "id") "end")) =
        .ok (.int (Int.ofNat (UInt256.land
          (UInt256.div (evm.storage.load (bidPackedSlotOfWord id))
            uint48Divisor26) uint48Mask).toNat)) := by
  rw [evalExpr_storage_scalar (hbackend := rfl)
    (t := .int uint48Int)
    (loc := uint48Loc (bidPackedSlotOfWord id) ⟨26, by decide⟩ (by decide))
    (hbase := hbids)
    (her := evalStorageRef_bidField_of_get_id (evm := evm) (locals := locals)
      (id := id) (field := "end") hid)
    (hty := by
      simp [storageTypeAt?, storageTypeStep?, bidEvaledRefOfWord, contract, storageDecls,
        BidStructTy, uint48St])
    (hloc := by
      simp [config, storageLayout, solidityStorageBackend, storageLayoutRaw,
        bidEvaledRefOfWord, bidPackedSlotOfWord, bidBaseOfWord]
      unfold bidsBase mapSlot solcMappingSlot
      rw [keyValueToWord_uint256_natCast])]
  exact congrArg EvalResult.ok
    (flipperStorageLocLoad_uint48_offset26 evm.storage (bidPackedSlotOfWord id))

theorem evalExpr_bidEnd_of_get_id {σ σ₀ A I} {g : Sat256} {locals : Store}
    {id : UInt256}
    (hid : locals.get? "id" = some (.int (Int.ofNat id.toNat)))
    (hbids : locals.get? "bids" = none) :
    evalExpr? config { contract := contract, locals := locals }
      (initState σ σ₀ g A I) (.storage (bidsF (.var "id") "end")) =
        .ok (.int (Int.ofNat (bidEndWord id σ I).toNat)) := by
  rw [evalExpr_bidEnd_of_get_id_evm hid hbids, storage_initState_load]
  rfl

theorem evalExpr_bidUsr_of_get_id_evm {evm : EVM.State} {locals : Store}
    {id : UInt256}
    (hid : locals.get? "id" = some (.int (Int.ofNat id.toNat)))
    (hbids : locals.get? "bids" = none) :
    evalExpr? config { contract := contract, locals := locals } evm
      (.storage (bidsF (.var "id") "usr")) =
        .ok (.address (AccountAddress.ofNat
          (UInt256.land (evm.storage.load (bidSlotOfWord id ⟨3⟩))
            solcAddrMask).toNat)) := by
  rw [evalExpr_storage_scalar (hbackend := rfl)
    (t := .address)
    (loc := addrLoc (bidSlotOfWord id ⟨3⟩))
    (hbase := hbids)
    (her := evalStorageRef_bidField_of_get_id (evm := evm) (locals := locals)
      (id := id) (field := "usr") hid)
    (hty := by
      simp [storageTypeAt?, storageTypeStep?, bidEvaledRefOfWord, contract, storageDecls,
        BidStructTy, addrSt])
    (hloc := by
      simp [config, storageLayout, solidityStorageBackend, storageLayoutRaw,
        bidEvaledRefOfWord, bidSlotOfWord, bidBaseOfWord]
      unfold bidsBase mapSlot solcMappingSlot
      rw [keyValueToWord_uint256_natCast])]
  exact congrArg EvalResult.ok
    (storageLocLoad_address_offset0 evm.storage (bidSlotOfWord id ⟨3⟩))

theorem evalExpr_bidUsr_of_get_id {σ σ₀ A I} {g : Sat256} {locals : Store}
    {id : UInt256}
    (hid : locals.get? "id" = some (.int (Int.ofNat id.toNat)))
    (hbids : locals.get? "bids" = none) :
    evalExpr? config { contract := contract, locals := locals }
      (initState σ σ₀ g A I) (.storage (bidsF (.var "id") "usr")) =
        .ok (.address (AccountAddress.ofNat (bidUsrWord id σ I).toNat)) := by
  rw [evalExpr_bidUsr_of_get_id_evm hid hbids, storage_initState_load]
  rfl

theorem evalExpr_bidGal_of_get_id_evm {evm : EVM.State} {locals : Store}
    {id : UInt256}
    (hid : locals.get? "id" = some (.int (Int.ofNat id.toNat)))
    (hbids : locals.get? "bids" = none) :
    evalExpr? config { contract := contract, locals := locals } evm
      (.storage (bidsF (.var "id") "gal")) =
        .ok (.address (AccountAddress.ofNat
          (UInt256.land (evm.storage.load (bidSlotOfWord id ⟨4⟩))
            solcAddrMask).toNat)) := by
  rw [evalExpr_storage_scalar (hbackend := rfl)
    (t := .address)
    (loc := addrLoc (bidSlotOfWord id ⟨4⟩))
    (hbase := hbids)
    (her := evalStorageRef_bidField_of_get_id (evm := evm) (locals := locals)
      (id := id) (field := "gal") hid)
    (hty := by
      simp [storageTypeAt?, storageTypeStep?, bidEvaledRefOfWord, contract, storageDecls,
        BidStructTy, addrSt])
    (hloc := by
      simp [config, storageLayout, solidityStorageBackend, storageLayoutRaw,
        bidEvaledRefOfWord, bidSlotOfWord, bidBaseOfWord]
      unfold bidsBase mapSlot solcMappingSlot
      rw [keyValueToWord_uint256_natCast])]
  exact congrArg EvalResult.ok
    (storageLocLoad_address_offset0 evm.storage (bidSlotOfWord id ⟨4⟩))

theorem evalExpr_bidGal_of_get_id {σ σ₀ A I} {g : Sat256} {locals : Store}
    {id : UInt256}
    (hid : locals.get? "id" = some (.int (Int.ofNat id.toNat)))
    (hbids : locals.get? "bids" = none) :
    evalExpr? config { contract := contract, locals := locals }
      (initState σ σ₀ g A I) (.storage (bidsF (.var "id") "gal")) =
        .ok (.address (AccountAddress.ofNat (bidGalWord id σ I).toNat)) := by
  rw [evalExpr_bidGal_of_get_id_evm hid hbids, storage_initState_load]
  rfl

theorem evalExpr_bidTab_of_get_id_evm {evm : EVM.State} {locals : Store}
    {id : UInt256}
    (hid : locals.get? "id" = some (.int (Int.ofNat id.toNat)))
    (hbids : locals.get? "bids" = none) :
    evalExpr? config { contract := contract, locals := locals } evm
      (.storage (bidsF (.var "id") "tab")) =
        .ok (.int (Int.ofNat (evm.storage.load (bidSlotOfWord id ⟨5⟩)).toNat)) := by
  rw [evalExpr_storage_scalar (hbackend := rfl)
    (t := .int uint256Int)
    (loc := wordLoc (bidSlotOfWord id ⟨5⟩))
    (hbase := hbids)
    (her := evalStorageRef_bidField_of_get_id (evm := evm) (locals := locals)
      (id := id) (field := "tab") hid)
    (hty := by
      simp [storageTypeAt?, storageTypeStep?, bidEvaledRefOfWord, contract, storageDecls,
        BidStructTy, uint256St])
    (hloc := by
      simp [config, storageLayout, solidityStorageBackend, storageLayoutRaw,
        bidEvaledRefOfWord, bidSlotOfWord, bidBaseOfWord]
      unfold bidsBase mapSlot solcMappingSlot
      rw [keyValueToWord_uint256_natCast])]
  exact congrArg EvalResult.ok
    (storageLocLoad_uint256 evm.storage (bidSlotOfWord id ⟨5⟩))

theorem evalExpr_bidTab_of_get_id {σ σ₀ A I} {g : Sat256} {locals : Store}
    {id : UInt256}
    (hid : locals.get? "id" = some (.int (Int.ofNat id.toNat)))
    (hbids : locals.get? "bids" = none) :
    evalExpr? config { contract := contract, locals := locals }
      (initState σ σ₀ g A I) (.storage (bidsF (.var "id") "tab")) =
        .ok (.int (Int.ofNat (bidTabWord id σ I).toNat)) := by
  rw [evalExpr_bidTab_of_get_id_evm hid hbids, storage_initState_load]
  rfl

/-! ### Write-backs only change the account map -/

@[simp] theorem setStorage_totalGasUsedInBlock (evm : EVM.State) (s : SlotMap) :
    (evm.setStorage s).totalGasUsedInBlock = evm.totalGasUsedInBlock := by
  simpa using (congrArg (fun e : EVM.State => e.totalGasUsedInBlock) (setStorage_eq_accountMap_update evm s)).symm

@[simp] theorem setStorage_transactionReceipts (evm : EVM.State) (s : SlotMap) :
    (evm.setStorage s).transactionReceipts = evm.transactionReceipts := by
  simpa using (congrArg (fun e : EVM.State => e.transactionReceipts) (setStorage_eq_accountMap_update evm s)).symm

@[simp] theorem setStorage_machineState (evm : EVM.State) (s : SlotMap) :
    (evm.setStorage s).machineState = evm.machineState := by
  simpa using (congrArg (fun e : EVM.State => e.machineState) (setStorage_eq_accountMap_update evm s)).symm

/-! ### Writes to `bids[id]` on a state described by its account map

These act on the plain state (for example the state after an external call). -/

theorem assign_bidBidStorage (evm : EVM.State) (id value : UInt256) {locals : Store}
    (hid : locals.get? "id" = some (.int (Int.ofNat id.toNat)))
    (hbids : locals.get? "bids" = none) :
    assignStorageRef? config { contract := contract, locals := locals } evm
      .storage (bidsF (.var "id") "bid") (.int (Int.ofNat value.toNat)) =
        .ok ({ contract := contract, locals := locals },
          evm.setStorage
            (evm.storage.store (bidBaseOfWord id) value)) := by
  apply assignStorageRef_storage_scalar (hbackend := rfl)
      (ty := uint256St)
      (er := bidEvaledRefOfWord id "bid")
      (loc := wordLoc (bidBaseOfWord id)) (hleaf := by first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
      (hbase := hbids)
      (her := evalStorageRef_bidField_of_get_id (evm := evm) (locals := locals)
        (id := id) (field := "bid") hid)
      (hty := by simp [storageTypeAt?, storageTypeStep?, bidEvaledRefOfWord, contract,
        storageDecls, BidStructTy, uint256St])
      (hloc := by
        simp only [config, storageLayout, solidityStorageBackend, storageLayoutRaw,
          bidEvaledRefOfWord, bidsBase_intOfNatWord, bidSlotOfWord])
  exact storageLocStore_plain
    (storageLocStore_uint256 evm.storage (bidBaseOfWord id) value)

theorem assign_bidLotStorage (evm : EVM.State) (id value : UInt256) {locals : Store}
    (hid : locals.get? "id" = some (.int (Int.ofNat id.toNat)))
    (hbids : locals.get? "bids" = none) :
    assignStorageRef? config { contract := contract, locals := locals } evm
      .storage (bidsF (.var "id") "lot") (.int (Int.ofNat value.toNat)) =
        .ok ({ contract := contract, locals := locals },
          evm.setStorage
            (evm.storage.store (bidSlotOfWord id ⟨1⟩) value)) := by
  apply assignStorageRef_storage_scalar (hbackend := rfl)
      (ty := uint256St)
      (er := bidEvaledRefOfWord id "lot")
      (loc := wordLoc (bidSlotOfWord id ⟨1⟩)) (hleaf := by first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
      (hbase := hbids)
      (her := evalStorageRef_bidField_of_get_id (evm := evm) (locals := locals)
        (id := id) (field := "lot") hid)
      (hty := by simp [storageTypeAt?, storageTypeStep?, bidEvaledRefOfWord, contract,
        storageDecls, BidStructTy, uint256St])
      (hloc := by
        simp only [config, storageLayout, solidityStorageBackend, storageLayoutRaw,
          bidEvaledRefOfWord, bidsBase_intOfNatWord, bidSlotOfWord])
  exact storageLocStore_plain
    (storageLocStore_uint256 evm.storage (bidSlotOfWord id ⟨1⟩) value)

/-- Writing `msg.sender` into `bids[id].guy`. -/
theorem assign_bidGuyStorage (evm : EVM.State) (id : UInt256) {locals : Store}
    (hid : locals.get? "id" = some (.int (Int.ofNat id.toNat)))
    (hbids : locals.get? "bids" = none) :
    assignStorageRef? config { contract := contract, locals := locals } evm
      .storage (bidsF (.var "id") "guy") (.address evm.executionEnv.source) =
        .ok ({ contract := contract, locals := locals },
          evm.setStorage
            (evm.storage.store (bidPackedSlotOfWord id)
              (setAddressOffset0Word
                (evm.storage.load (bidPackedSlotOfWord id))
                (solcSourceWord evm.executionEnv)))) := by
  have hvalue :
      (.address evm.executionEnv.source : Value) =
        .address (AccountAddress.ofNat (EVM.word evm.executionEnv.source.val).toNat) := by
    rw [accountAddress_of_word_val]
  rw [hvalue]
  apply assignStorageRef_storage_scalar_value (hbackend := rfl)
      (ty := addrSt)
      (er := bidEvaledRefOfWord id "guy")
      (loc := addrLoc (bidPackedSlotOfWord id)) (hleaf := by exact Or.inl ⟨_, rfl⟩)
      (hbase := hbids)
      (her := evalStorageRef_bidField_of_get_id (evm := evm) (locals := locals)
        (id := id) (field := "guy") hid)
      (hty := by simp [storageTypeAt?, storageTypeStep?, bidEvaledRefOfWord, contract,
        storageDecls, BidStructTy, addrSt])
      (hloc := by
        simp only [config, storageLayout, solidityStorageBackend, storageLayoutRaw,
          bidEvaledRefOfWord, bidsBase_intOfNatWord, bidPackedSlotOfWord])
  exact storageLocStore_plain
    (storageLocStore_address_offset0 evm.storage (bidPackedSlotOfWord id)
      (EVM.word evm.executionEnv.source.val) (word_val_addr_canonical evm.executionEnv.source))

theorem assign_bidTicStorage (evm : EVM.State) (id value : UInt256) {locals : Store}
    (hvalue : value.toNat < 2 ^ 48)
    (hid : locals.get? "id" = some (.int (Int.ofNat id.toNat)))
    (hbids : locals.get? "bids" = none) :
    assignStorageRef? config { contract := contract, locals := locals } evm
      .storage (bidsF (.var "id") "tic") (.int (Int.ofNat value.toNat)) =
        .ok ({ contract := contract, locals := locals },
          evm.setStorage
            (evm.storage.store (bidPackedSlotOfWord id)
              (setUint48Offset20Word
                (evm.storage.load (bidPackedSlotOfWord id)) value))) := by
  apply assignStorageRef_storage_scalar (hbackend := rfl)
      (ty := uint48St)
      (er := bidEvaledRefOfWord id "tic")
      (loc := uint48Loc (bidPackedSlotOfWord id) ⟨20, by decide⟩ (by decide)) (hleaf := by first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
      (hbase := hbids)
      (her := evalStorageRef_bidField_of_get_id (evm := evm) (locals := locals)
        (id := id) (field := "tic") hid)
      (hty := by simp [storageTypeAt?, storageTypeStep?, bidEvaledRefOfWord, contract,
        storageDecls, BidStructTy, uint48St])
      (hloc := by
        simp only [config, storageLayout, solidityStorageBackend, storageLayoutRaw,
          bidEvaledRefOfWord, bidsBase_intOfNatWord, bidPackedSlotOfWord])
  exact storageLocStore_plain
    (flipperStorageLocStore_uint48_offset20 evm.storage (bidPackedSlotOfWord id)
      value hvalue)

end Benchmarks.Dss.Flipper
