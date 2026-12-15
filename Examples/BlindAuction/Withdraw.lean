import Examples.BlindAuction.Storage
import Examples.SimpleAuction.Withdraw
import Reasoning.ExternalCall
import Reasoning.SteleBody

variable {fork : Ethereum.Fork} {logs : Ethereum.LogSeries}

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000

namespace BlindAuction

/-! ## `withdraw()` outer body facts -/

abbrev withdrawSourceWord (I : ExecutionEnv) : UInt256 :=
  UInt256.ofNat I.source.val

def withdrawSenderKey (I : ExecutionEnv) : KeyValue :=
  .address I.source

def withdrawAmountSlot (I : ExecutionEnv) : UInt256 :=
  pendingReturnsSlot (withdrawSenderKey I)

def withdrawAmountWord (σ : AccountMap) (I : ExecutionEnv) : UInt256 :=
  σ.get? I.codeOwner |>.option ⟨0⟩ (fun acc => acc.storage.getD (withdrawAmountSlot I) ⟨0⟩)

def withdrawZeroMap (σ : AccountMap) (I : ExecutionEnv) : AccountMap :=
  sstoreAccountMap I.codeOwner σ (withdrawAmountSlot I) ⟨0⟩

def withdrawClearedState (evm : EVM.State) (I : ExecutionEnv) : EVM.State :=
  Stele.EVM.storageStore evm evm.executionEnv.codeOwner (withdrawAmountSlot I) ⟨0⟩

def withdrawZeroState (evm : EVM.State) : EVM.State :=
  withdrawClearedState evm evm.executionEnv

def withdrawAmountStore (amount : UInt256) : Store :=
  (∅ : Store).insert "amount" (.int (Int.ofNat amount.toNat))

def withdrawCallStore (amount : UInt256) (success : Bool) (out : ByteArray) : Store :=
  ((withdrawAmountStore amount).insert "success" (.bool success)).insert "_data" (.bytes out)

def withdrawBaseSlotMem : ByteArray :=
  (UInt256.toByteArray (⟨7⟩ : UInt256)).write 0 solcFreePtrMem 32 32

def withdrawHashMem (I : ExecutionEnv) : ByteArray :=
  (UInt256.toByteArray (withdrawSourceWord I)).write 0 withdrawBaseSlotMem 0 32

def withdrawKeyMem (I : ExecutionEnv) : ByteArray :=
  (UInt256.toByteArray (withdrawSourceWord I)).write 0 solcFreePtrMem 0 32

def withdrawLoadHashMem (I : ExecutionEnv) : ByteArray :=
  (UInt256.toByteArray (⟨7⟩ : UInt256)).write 0 (withdrawKeyMem I) 32 32

def withdrawRehashKeyMem (I : ExecutionEnv) : ByteArray :=
  (UInt256.toByteArray (withdrawSourceWord I)).write 0 (withdrawLoadHashMem I) 0 32

def withdrawRehashMem (I : ExecutionEnv) : ByteArray :=
  (UInt256.toByteArray (⟨7⟩ : UInt256)).write 0 (withdrawRehashKeyMem I) 32 32

theorem withdrawAmountSlot_spec (I : ExecutionEnv) :
    withdrawAmountSlot I = blindAuctionMappingSlot (withdrawSourceWord I) ⟨7⟩ := by
  unfold withdrawAmountSlot pendingReturnsSlot blindAuctionMappingSlot withdrawSenderKey
  rw [show keyValueToWord (.address I.source) = withdrawSourceWord I by
    simpa [withdrawSourceWord] using keyValueToWord_address I.source]

theorem withdrawBaseSlotMem_size : withdrawBaseSlotMem.size = 96 := by
  unfold withdrawBaseSlotMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by rw [solcFreePtrMem_size]; omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract,
    ByteArray.size_extract, solcFreePtrMem_size, toByteArray_size]
  norm_num

theorem withdrawHashMem_size (I : ExecutionEnv) : (withdrawHashMem I).size = 96 := by
  unfold withdrawHashMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by rw [withdrawBaseSlotMem_size]; omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract,
    ByteArray.size_extract, withdrawBaseSlotMem_size, toByteArray_size]
  norm_num

theorem withdrawKeyMem_size (I : ExecutionEnv) : (withdrawKeyMem I).size = 96 := by
  unfold withdrawKeyMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by rw [solcFreePtrMem_size]; omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract,
    ByteArray.size_extract, solcFreePtrMem_size, toByteArray_size]
  norm_num

theorem withdrawLoadHashMem_size (I : ExecutionEnv) : (withdrawLoadHashMem I).size = 96 := by
  unfold withdrawLoadHashMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by rw [withdrawKeyMem_size]; omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract,
    ByteArray.size_extract, withdrawKeyMem_size, toByteArray_size]
  norm_num

theorem withdrawRehashKeyMem_size (I : ExecutionEnv) : (withdrawRehashKeyMem I).size = 96 := by
  unfold withdrawRehashKeyMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by rw [withdrawLoadHashMem_size]; omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract,
    ByteArray.size_extract, withdrawLoadHashMem_size, toByteArray_size]
  norm_num

theorem withdrawRehashMem_size (I : ExecutionEnv) : (withdrawRehashMem I).size = 96 := by
  unfold withdrawRehashMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by rw [withdrawRehashKeyMem_size]; omega),
    ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract,
    ByteArray.size_extract, withdrawRehashKeyMem_size, toByteArray_size]
  norm_num

theorem withdrawBaseSlotMem_read32 :
    withdrawBaseSlotMem.readWithPadding 32 32 = UInt256.toByteArray (⟨7⟩ : UInt256) := by
  unfold withdrawBaseSlotMem
  rw [write32_read_back _ _ _ (by rw [toByteArray_size])
    (by rw [solcFreePtrMem_size]; omega)]
  rw [show (UInt256.toByteArray (⟨7⟩ : UInt256)).extract 0 32 =
      UInt256.toByteArray (⟨7⟩ : UInt256) from by
        apply ByteArray.ext
        rw [ByteArray.data_extract, Array.extract_eq_self_of_le]
        show (UInt256.toByteArray (⟨7⟩ : UInt256)).data.size ≤ 32
        rw [show (UInt256.toByteArray (⟨7⟩ : UInt256)).data.size =
          (UInt256.toByteArray (⟨7⟩ : UInt256)).size from rfl, toByteArray_size]]

theorem withdrawBaseSlotMem_read64 :
    withdrawBaseSlotMem.readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩ := by
  unfold withdrawBaseSlotMem
  rw [write32_read_above _ _ 32 64 (by rw [toByteArray_size])
    (by rw [solcFreePtrMem_size]; omega)
    (by omega)
    (by rw [solcFreePtrMem_size])]
  exact solcFreePtrMem_read64

theorem withdrawKeyMem_read0 (I : ExecutionEnv) :
    (withdrawKeyMem I).readWithPadding 0 32 =
      UInt256.toByteArray (withdrawSourceWord I) := by
  unfold withdrawKeyMem
  rw [write32_read_back _ _ _ (by rw [toByteArray_size]) (by rw [solcFreePtrMem_size]; omega)]
  rw [show (UInt256.toByteArray (withdrawSourceWord I)).extract 0 32 =
      UInt256.toByteArray (withdrawSourceWord I) from by
        apply ByteArray.ext
        rw [ByteArray.data_extract, Array.extract_eq_self_of_le]
        show (UInt256.toByteArray (withdrawSourceWord I)).data.size ≤ 32
        rw [show (UInt256.toByteArray (withdrawSourceWord I)).data.size =
          (UInt256.toByteArray (withdrawSourceWord I)).size from rfl, toByteArray_size]]

theorem withdrawRehashKeyMem_read0 (I : ExecutionEnv) :
    (withdrawRehashKeyMem I).readWithPadding 0 32 =
      UInt256.toByteArray (withdrawSourceWord I) := by
  unfold withdrawRehashKeyMem
  rw [write32_read_back _ _ _ (by rw [toByteArray_size])
    (by rw [withdrawLoadHashMem_size]; omega)]
  rw [show (UInt256.toByteArray (withdrawSourceWord I)).extract 0 32 =
      UInt256.toByteArray (withdrawSourceWord I) from by
        apply ByteArray.ext
        rw [ByteArray.data_extract, Array.extract_eq_self_of_le]
        show (UInt256.toByteArray (withdrawSourceWord I)).data.size ≤ 32
        rw [show (UInt256.toByteArray (withdrawSourceWord I)).data.size =
          (UInt256.toByteArray (withdrawSourceWord I)).size from rfl, toByteArray_size]]

set_option maxHeartbeats 1000000 in
theorem withdrawLoadHashMem_read0_64 (I : ExecutionEnv) :
    (withdrawLoadHashMem I).readWithPadding 0 64 =
      UInt256.toByteArray (withdrawSourceWord I) ++ UInt256.toByteArray (⟨7⟩ : UInt256) := by
  rw [readWithPadding_eq_extract' _ 0 64 (by norm_num) (by norm_num)
      (by rw [withdrawLoadHashMem_size]; norm_num)]
  unfold withdrawLoadHashMem
  rw [write32_eq _ _ 32 (by rw [toByteArray_size]) (by rw [withdrawKeyMem_size]; omega)]
  let M := withdrawKeyMem I
  let S := UInt256.toByteArray (⟨7⟩ : UInt256)
  change (M.extract 0 32 ++ S.extract 0 32 ++ M.extract (32 + 32) M.size).extract
        0 (0 + 64) =
      UInt256.toByteArray (withdrawSourceWord I) ++ S
  rw [show 0 + 64 = 64 by norm_num]
  rw [byteArray_extract_two_chunks_0]
  · have hM0 : M.extract 0 32 = UInt256.toByteArray (withdrawSourceWord I) := by
      dsimp [M]
      rw [← readWithPadding_eq_extract (withdrawKeyMem I) 0
        (by rw [withdrawKeyMem_size]; omega)]
      exact withdrawKeyMem_read0 I
    have hSself : S.extract 0 32 = S := by
      dsimp [S]
      rw [show 32 = (UInt256.toByteArray (⟨7⟩ : UInt256)).size by rw [toByteArray_size]]
      exact byteArray_extract_self _
    rw [hM0, hSself]
  · rw [ByteArray.size_extract]
    dsimp [M]
    rw [withdrawKeyMem_size]
    norm_num
  · rw [ByteArray.size_extract]
    dsimp [S]
    rw [toByteArray_size]
    norm_num

set_option maxHeartbeats 1000000 in
theorem withdrawRehashMem_read0_64 (I : ExecutionEnv) :
    (withdrawRehashMem I).readWithPadding 0 64 =
      UInt256.toByteArray (withdrawSourceWord I) ++ UInt256.toByteArray (⟨7⟩ : UInt256) := by
  rw [readWithPadding_eq_extract' _ 0 64 (by norm_num) (by norm_num)
      (by rw [withdrawRehashMem_size]; norm_num)]
  unfold withdrawRehashMem
  rw [write32_eq _ _ 32 (by rw [toByteArray_size])
    (by rw [withdrawRehashKeyMem_size]; omega)]
  let M := withdrawRehashKeyMem I
  let S := UInt256.toByteArray (⟨7⟩ : UInt256)
  change (M.extract 0 32 ++ S.extract 0 32 ++ M.extract (32 + 32) M.size).extract
        0 (0 + 64) =
      UInt256.toByteArray (withdrawSourceWord I) ++ S
  rw [show 0 + 64 = 64 by norm_num]
  rw [byteArray_extract_two_chunks_0]
  · have hM0 : M.extract 0 32 = UInt256.toByteArray (withdrawSourceWord I) := by
      dsimp [M]
      rw [← readWithPadding_eq_extract (withdrawRehashKeyMem I) 0
        (by rw [withdrawRehashKeyMem_size]; omega)]
      exact withdrawRehashKeyMem_read0 I
    have hSself : S.extract 0 32 = S := by
      dsimp [S]
      rw [show 32 = (UInt256.toByteArray (⟨7⟩ : UInt256)).size by rw [toByteArray_size]]
      exact byteArray_extract_self _
    rw [hM0, hSself]
  · rw [ByteArray.size_extract]
    dsimp [M]
    rw [withdrawRehashKeyMem_size]
    norm_num
  · rw [ByteArray.size_extract]
    dsimp [S]
    rw [toByteArray_size]
    norm_num

theorem withdrawLoadHashMem_read64 (I : ExecutionEnv) :
    (withdrawLoadHashMem I).readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩ := by
  unfold withdrawLoadHashMem
  rw [write32_read_above _ _ 32 64 (by rw [toByteArray_size])
    (by rw [withdrawKeyMem_size]; omega)
    (by omega)
    (by rw [withdrawKeyMem_size])]
  unfold withdrawKeyMem
  rw [write32_read_above _ _ 0 64 (by rw [toByteArray_size])
    (by rw [solcFreePtrMem_size]; omega)
    (by omega)
    (by rw [solcFreePtrMem_size])]
  exact solcFreePtrMem_read64

theorem withdrawRehashMem_read64 (I : ExecutionEnv) :
    (withdrawRehashMem I).readWithPadding 64 32 = UInt256.toByteArray ⟨128⟩ := by
  unfold withdrawRehashMem
  rw [write32_read_above _ _ 32 64 (by rw [toByteArray_size])
    (by rw [withdrawRehashKeyMem_size]; omega)
    (by omega)
    (by rw [withdrawRehashKeyMem_size])]
  unfold withdrawRehashKeyMem
  rw [write32_read_above _ _ 0 64 (by rw [toByteArray_size])
    (by rw [withdrawLoadHashMem_size]; omega)
    (by omega)
    (by rw [withdrawLoadHashMem_size])]
  exact withdrawLoadHashMem_read64 I

theorem withdrawLoadHashMem_mload64 (I : ExecutionEnv) :
    (if (⟨64⟩ : UInt256).toNat ≥ (withdrawLoadHashMem I).size then ⟨0⟩
     else UInt256.ofNat
       (fromByteArrayBigEndian ((withdrawLoadHashMem I).readWithPadding
         (⟨64⟩ : UInt256).toNat 32))) = ⟨128⟩ :=
  mloadFreePtrValue (by rw [withdrawLoadHashMem_size]; decide)
    (withdrawLoadHashMem_read64 I)

theorem withdrawRehashMem_mload64 (I : ExecutionEnv) :
    (if (⟨64⟩ : UInt256).toNat ≥ (withdrawRehashMem I).size then ⟨0⟩
     else UInt256.ofNat
       (fromByteArrayBigEndian ((withdrawRehashMem I).readWithPadding
         (⟨64⟩ : UInt256).toNat 32))) = ⟨128⟩ :=
  mloadFreePtrValue (by rw [withdrawRehashMem_size]; decide)
    (withdrawRehashMem_read64 I)

set_option maxHeartbeats 2000000 in
theorem withdrawHashMem_read0_64 (I : ExecutionEnv) :
    (withdrawHashMem I).readWithPadding 0 64 =
      UInt256.toByteArray (withdrawSourceWord I) ++ UInt256.toByteArray (⟨7⟩ : UInt256) := by
  rw [readWithPadding_eq_extract' (withdrawHashMem I) 0 64
    (by norm_num) (by norm_num) (by rw [withdrawHashMem_size]; omega)]
  unfold withdrawHashMem
  rw [write32_eq _ _ _ (by rw [toByteArray_size]) (by rw [withdrawBaseSlotMem_size]; omega)]
  have hempty : withdrawBaseSlotMem.extract 0 0 = ByteArray.empty := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    simp
  rw [hempty, empty_append]
  have hfirst :
      ((UInt256.toByteArray (withdrawSourceWord I) ++ withdrawBaseSlotMem.extract 32
          withdrawBaseSlotMem.size).extract 0 64) =
        UInt256.toByteArray (withdrawSourceWord I) ++
          (withdrawBaseSlotMem.extract 32 withdrawBaseSlotMem.size).extract 0 32 := by
    rw [extract_append_span (UInt256.toByteArray (withdrawSourceWord I))
      (withdrawBaseSlotMem.extract 32 withdrawBaseSlotMem.size) 0 64
      (by omega) (by rw [toByteArray_size]; omega)]
    rw [show (UInt256.toByteArray (withdrawSourceWord I)).extract 0
        (UInt256.toByteArray (withdrawSourceWord I)).size =
        UInt256.toByteArray (withdrawSourceWord I) from by
          apply ByteArray.ext
          rw [ByteArray.data_extract, Array.extract_eq_self_of_le]
          rfl]
    rw [toByteArray_size]
  rw [show (UInt256.toByteArray (withdrawSourceWord I)).extract 0 32 =
      UInt256.toByteArray (withdrawSourceWord I) from by
        apply ByteArray.ext
        rw [ByteArray.data_extract, Array.extract_eq_self_of_le]
        show (UInt256.toByteArray (withdrawSourceWord I)).data.size ≤ 32
        rw [show (UInt256.toByteArray (withdrawSourceWord I)).data.size =
          (UInt256.toByteArray (withdrawSourceWord I)).size from rfl, toByteArray_size]]
  simp only [Nat.zero_add]
  rw [hfirst]
  have htail :
      (withdrawBaseSlotMem.extract 32 withdrawBaseSlotMem.size).extract 0 32 =
        UInt256.toByteArray (⟨7⟩ : UInt256) := by
    rw [extract_extract_BA]
    rw [show 32 + 0 = 32 by norm_num]
    rw [show min (32 + 32) withdrawBaseSlotMem.size = 64 by
      rw [withdrawBaseSlotMem_size]; norm_num]
    rw [← readWithPadding_eq_extract withdrawBaseSlotMem 32
      (by rw [withdrawBaseSlotMem_size]; omega)]
    exact withdrawBaseSlotMem_read32
  rw [htail]

theorem withdrawMappingKeccak (I : ExecutionEnv) :
    UInt256.ofNat
        (fromByteArrayBigEndian (KEC ((withdrawHashMem I).readWithPadding 0 64)))
      = withdrawAmountSlot I := by
  rw [withdrawHashMem_read0_64, withdrawAmountSlot_spec]
  exact mappingSlot_single (withdrawSourceWord I) ⟨7⟩

theorem withdrawLoadMappingKeccak (I : ExecutionEnv) :
    UInt256.ofNat
        (fromByteArrayBigEndian (KEC ((withdrawLoadHashMem I).readWithPadding 0 64)))
      = withdrawAmountSlot I := by
  rw [withdrawLoadHashMem_read0_64, withdrawAmountSlot_spec]
  exact mappingSlot_single (withdrawSourceWord I) ⟨7⟩

theorem withdrawRehashMappingKeccak (I : ExecutionEnv) :
    UInt256.ofNat
        (fromByteArrayBigEndian (KEC ((withdrawRehashMem I).readWithPadding 0 64)))
      = withdrawAmountSlot I := by
  rw [withdrawRehashMem_read0_64, withdrawAmountSlot_spec]
  exact mappingSlot_single (withdrawSourceWord I) ⟨7⟩

theorem withdrawStorageLocLoad_uint256 (evm : EVM.State) (slot : UInt256) :
    storageLocLoad evm (blindAuctionUint256Loc slot)
      = .int (Int.ofNat (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner slot).toNat) := by
  exact storageLocLoad_uint256 evm slot

theorem withdrawPendingReturns_evalStorageRef
    (evm : EVM.State) (locals : Store) :
    evalStorageRef blindAuctionConfig { contract := blindAuctionContract, locals := locals } evm
      (pendingReturnsRef sender) =
    .ok { base := "pendingReturns", steps := [.mindex (withdrawSenderKey evm.executionEnv)] } := by
  simp only [evalStorageRef, evalStorageRefSteps, evalStorageRefStep, pendingReturnsRef, sender,
    evalExpr?, envValue, valueToKey?, EvalResult.ofOption, EvalResult.bind, bind, pure,
    withdrawSenderKey]

theorem withdrawPendingReturns_storageType {I : ExecutionEnv} :
    storageTypeAt? blindAuctionContract.storage
      ({ base := "pendingReturns", steps := [.mindex (withdrawSenderKey I)] } : EvaledStorageRef) =
    some uint256St := by
  rfl

theorem withdrawPendingReturns_load (evm : EVM.State) (locals : Store)
    (hbase : locals[(pendingReturnsRef sender).base]? = none) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := locals } evm
      (.storage (pendingReturnsRef sender)) =
    .ok (.int (Int.ofNat (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner
      (withdrawAmountSlot evm.executionEnv)).toNat)) := by
  rw [evalExpr_storage_scalar (hbackend := rfl) (t := .int uint256Int) (hbase := hbase)
    (her := withdrawPendingReturns_evalStorageRef evm locals)
    (hty := withdrawPendingReturns_storageType)
    (hloc := blindAuctionConfig_storage_pendingReturns (withdrawSenderKey evm.executionEnv))]
  simpa [withdrawAmountSlot] using
    withdrawStorageLocLoad_uint256 evm (withdrawAmountSlot evm.executionEnv)

theorem withdrawPendingReturns_clear (evm : EVM.State) (locals : Store)
    (hbase : locals[(pendingReturnsRef sender).base]? = none) :
    assignStorageRef? blindAuctionConfig { contract := blindAuctionContract, locals := locals } evm
      .storage (pendingReturnsRef sender) (.int 0) =
    .ok ({ contract := blindAuctionContract, locals := locals },
      withdrawClearedState evm evm.executionEnv) := by
  rw [assignStorageRef_storage_scalar (hbackend := rfl) (hleaf := Or.inl ⟨_, rfl⟩) (hbase := hbase)
    (her := withdrawPendingReturns_evalStorageRef evm locals)
    (hty := withdrawPendingReturns_storageType)
    (hloc := blindAuctionConfig_storage_pendingReturns (withdrawSenderKey evm.executionEnv))
    (hstore := by
      change storageLocStore evm
          (blindAuctionUint256Loc (withdrawAmountSlot evm.executionEnv))
          (.int (Int.ofNat (⟨0⟩ : UInt256).toNat)) =
        some (withdrawClearedState evm evm.executionEnv)
      erw [storageLocStore_uint256]
      rfl)]

theorem withdrawZeroState_originalMap (evm : EVM.State) :
    (withdrawZeroState evm).σ₀ = evm.σ₀ := by
  unfold withdrawZeroState withdrawClearedState Stele.EVM.storageStore State.lookupAccount
  cases evm.accountMap.get? evm.executionEnv.codeOwner <;> simp [Option.option, State.setAccount]

theorem withdrawZeroState_substate (evm : EVM.State) :
    (withdrawZeroState evm).substate = evm.substate := by
  unfold withdrawZeroState withdrawClearedState Stele.EVM.storageStore State.lookupAccount
  cases evm.accountMap.get? evm.executionEnv.codeOwner <;> simp [Option.option, State.setAccount]

theorem withdrawCallStore_success_get (amount : UInt256) (success : Bool) (out : ByteArray) :
    (withdrawCallStore amount success out)["success"]? = some (.bool success) := by
  change (withdrawCallStore amount success out).get? "success" = some (.bool success)
  unfold withdrawCallStore
  rw [store_get_ne]
  · exact store_get_self _ _ _
  · decide

theorem withdrawCallStore_amount_get (amount : UInt256) (success : Bool) (out : ByteArray) :
    (withdrawCallStore amount success out)["amount"]? =
      some (.int (Int.ofNat amount.toNat)) := by
  change (withdrawCallStore amount success out).get? "amount" =
    some (.int (Int.ofNat amount.toNat))
  unfold withdrawCallStore withdrawAmountStore
  rw [store_get_ne]
  · rw [store_get_ne]
    · exact store_get_self _ _ _
    · decide
  · decide


theorem evalExpr_withdraw_sender (evm : EVM.State) (locals : Store) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := locals } evm
      sender = .ok (.address evm.executionEnv.source) := by
  simp [sender, evalExpr?, envValue, pure]

theorem evalExpr_withdraw_amount_gt_false (evm : EVM.State) (amount : UInt256)
    (hzero : amount = ⟨0⟩) :
    evalExpr? blindAuctionConfig
      { contract := blindAuctionContract, locals := withdrawAmountStore amount } evm
      (.binary .gt (.var "amount") (.intLit 0)) = .ok (.bool false) := by
  subst hzero
  simp [withdrawAmountStore, evalExpr?, EvalResult.bind, EvalResult.ofOption, bind, pure,
    evalBinaryOp?]

theorem evalExpr_withdraw_amount_gt_true (evm : EVM.State) (amount : UInt256)
    (hpos : amount ≠ ⟨0⟩) :
    evalExpr? blindAuctionConfig
      { contract := blindAuctionContract, locals := withdrawAmountStore amount } evm
      (.binary .gt (.var "amount") (.intLit 0)) = .ok (.bool true) := by
  simp [withdrawAmountStore, evalExpr?, EvalResult.bind, EvalResult.ofOption, bind, pure,
    evalBinaryOp?]
  have hnat : 0 < amount.toNat := by
    cases amount with
    | mk val =>
        cases val with
        | mk n hlt =>
            simp [UInt256.toNat] at hpos ⊢
            omega
  omega

theorem evalExpr_withdraw_success (evm : EVM.State) (amount : UInt256) (success : Bool)
    (out : ByteArray) :
    evalExpr? blindAuctionConfig
      { contract := blindAuctionContract, locals := withdrawCallStore amount success out } evm
      (.var "success") = .ok (.bool success) := by
  rw [evalExpr?]
  simp [EvalResult.ofOption, withdrawCallStore_success_get]

theorem evalExpr_withdraw_amount (evm : EVM.State) (amount : UInt256) :
    evalExpr? blindAuctionConfig
      { contract := blindAuctionContract, locals := withdrawAmountStore amount } evm
      (.var "amount") = .ok (.int (Int.ofNat amount.toNat)) := by
  rw [evalExpr?]
  simp [EvalResult.ofOption, withdrawAmountStore]

theorem evalExpr_withdraw_emptyBytes (evm : EVM.State) (locals : Store) :
    evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := locals } evm
      (.newBytes (.intLit 0)) = .ok (.bytes ByteArray.empty) := by
  simp [evalExpr?, pure, bind, EvalResult.bind]
  rfl

theorem withdrawAssignZero (evm : EVM.State) (amount : UInt256) :
    assignStorageRef? blindAuctionConfig
      { contract := blindAuctionContract, locals := withdrawAmountStore amount } evm
      .storage (pendingReturnsRef sender) (.int 0) =
        .ok ({ contract := blindAuctionContract, locals := withdrawAmountStore amount },
          withdrawZeroState evm) := by
  have hbase : (withdrawAmountStore amount).get? "pendingReturns" = none := by
    unfold withdrawAmountStore
    rw [store_get_ne]
    · simp
    · decide
  simpa [withdrawZeroState] using withdrawPendingReturns_clear evm (withdrawAmountStore amount) hbase

theorem blindAuctionWithdrawBodyReturns_zero (evm : EVM.State) (amount : UInt256)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hamount :
      Stele.EVM.storageLoad evm evm.executionEnv.codeOwner
          (withdrawAmountSlot evm.executionEnv) =
        amount)
    (hzero : amount = ⟨0⟩) :
    ExecTransitionBody fork blindAuctionConfig blindAuctionContract evm ∅ withdrawTransition.body
      (.returned { contract := blindAuctionContract, locals := withdrawAmountStore amount }
        evm none) := by
  refine ExecFuncBody.execBlockOK ?_
  unfold withdrawTransition
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  have hamountEval :
      evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := ∅ } evm
        (.storage (pendingReturnsRef sender)) =
          .ok (.int (Int.ofNat amount.toNat)) := by
    simpa [hamount] using withdrawPendingReturns_load evm ∅ (by simp)
  refine ExecBlock.consNormal (ExecStmt.letDecl hamountEval) ?_
  refine ExecBlock.consNormal
    (ExecStmt.iteFalse
      (evalExpr_withdraw_amount_gt_false evm amount hzero)
      ExecBlock.nil) ?_
  exact ExecBlock.nil

theorem blindAuctionWithdrawBodyReturns_callSuccess
    (evm evm' : EVM.State) (amount : UInt256) (out : ByteArray)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hamount :
      Stele.EVM.storageLoad evm evm.executionEnv.codeOwner
          (withdrawAmountSlot evm.executionEnv) =
        amount)
    (hpos : amount ≠ ⟨0⟩)
    (hcall :
      callViaEVM fork (withdrawZeroState evm) (EVM.address (withdrawZeroState evm).executionEnv.source)
        (Int.ofNat amount.toNat) ByteArray.empty (true, evm', out))
    (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork blindAuctionConfig blindAuctionContract evm ∅ withdrawTransition.body
      (.returned { contract := blindAuctionContract, locals := withdrawCallStore amount true out }
        evm' none) := by
  refine ExecFuncBody.execBlockOK ?_
  unfold withdrawTransition
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  have hamountEval :
      evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := ∅ } evm
        (.storage (pendingReturnsRef sender)) =
          .ok (.int (Int.ofNat amount.toNat)) := by
    simpa [hamount] using withdrawPendingReturns_load evm ∅ (by simp)
  refine ExecBlock.consNormal (ExecStmt.letDecl hamountEval) ?_
  refine ExecBlock.consNormal
    (ExecStmt.iteTrue
      (result := .ok
        { contract := blindAuctionContract, locals := withdrawCallStore amount true out } evm')
      (evalExpr_withdraw_amount_gt_true evm amount hpos) ?_) ?_
  · show ExecBlock fork blindAuctionConfig
      { contract := blindAuctionContract, locals := withdrawAmountStore amount } evm
      [ .assign .storage (pendingReturnsRef sender) (.intLit 0),
        .lowLevelCall sender (.var "amount") (.newBytes (.intLit 0)) "success" "_data",
        .require (.var "success") ]
      (.ok { contract := blindAuctionContract, locals := withdrawCallStore amount true out } evm')
    refine ExecBlock.consNormal
      (ExecStmt.assign
        (hperm := Or.inr hperm)
        (by simp [evalExpr?, pure]) (withdrawAssignZero evm amount)) ?_
    refine ExecBlock.consNormal
      (ExecStmt.lowLevelCallSuccess
        (hperm := Or.inr (by simpa [withdrawZeroState, withdrawClearedState] using hperm))
        (evalExpr_withdraw_sender (withdrawZeroState evm) (withdrawAmountStore amount))
        (evalExpr_withdraw_amount (withdrawZeroState evm) amount)
        (evalExpr_withdraw_emptyBytes (withdrawZeroState evm) (withdrawAmountStore amount))
        hcall) ?_
    refine ExecBlock.consNormal
      (ExecStmt.requireTrue (evalExpr_withdraw_success evm' amount true out)) ?_
    exact ExecBlock.nil
  · exact ExecBlock.nil

theorem blindAuctionWithdrawBodyReverts_callFailure
    (evm evm' : EVM.State) (amount : UInt256) (out : ByteArray)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hamount :
      Stele.EVM.storageLoad evm evm.executionEnv.codeOwner
          (withdrawAmountSlot evm.executionEnv) =
        amount)
    (hpos : amount ≠ ⟨0⟩)
    (hcall :
      callViaEVM fork (withdrawZeroState evm) (EVM.address (withdrawZeroState evm).executionEnv.source)
        (Int.ofNat amount.toNat) ByteArray.empty (false, evm', out))
    (hperm : evm.executionEnv.perm = true) :
    ExecTransitionBody fork blindAuctionConfig blindAuctionContract evm ∅
      withdrawTransition.body .reverted := by
  refine ExecFuncBody.execBlockRevert ?_
  unfold withdrawTransition
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  have hamountEval :
      evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := ∅ } evm
        (.storage (pendingReturnsRef sender)) =
          .ok (.int (Int.ofNat amount.toNat)) := by
    simpa [hamount] using withdrawPendingReturns_load evm ∅ (by simp)
  refine ExecBlock.consNormal (ExecStmt.letDecl hamountEval) ?_
  refine ExecBlock.consRevert
    (ExecStmt.iteTrue (result := .reverted)
      (evalExpr_withdraw_amount_gt_true evm amount hpos) ?_)
  show ExecBlock fork blindAuctionConfig
    { contract := blindAuctionContract, locals := withdrawAmountStore amount } evm
    [ .assign .storage (pendingReturnsRef sender) (.intLit 0),
      .lowLevelCall sender (.var "amount") (.newBytes (.intLit 0)) "success" "_data",
      .require (.var "success") ]
    .reverted
  refine ExecBlock.consNormal
    (ExecStmt.assign
      (hperm := Or.inr hperm)
      (by simp [evalExpr?, pure]) (withdrawAssignZero evm amount)) ?_
  refine ExecBlock.consNormal
    (ExecStmt.lowLevelCallFailure
      (hperm := Or.inr (by simpa [withdrawZeroState, withdrawClearedState] using hperm))
      (evalExpr_withdraw_sender (withdrawZeroState evm) (withdrawAmountStore amount))
      (evalExpr_withdraw_amount (withdrawZeroState evm) amount)
      (evalExpr_withdraw_emptyBytes (withdrawZeroState evm) (withdrawAmountStore amount))
      hcall) ?_
  exact ExecBlock.consRevert
    (ExecStmt.requireFalse (evalExpr_withdraw_success evm' amount false out))

theorem blindAuctionWithdrawBodyStatic
    (evm : EVM.State) (amount : UInt256)
    (hwv : evm.executionEnv.weiValue = ⟨0⟩)
    (hamount :
      Stele.EVM.storageLoad evm evm.executionEnv.codeOwner
          (withdrawAmountSlot evm.executionEnv) =
        amount)
    (hpos : amount ≠ ⟨0⟩)
    (hperm : evm.executionEnv.perm = false) :
    ExecTransitionBody fork blindAuctionConfig blindAuctionContract evm ∅
      withdrawTransition.body .staticViolation := by
  refine ExecFuncBody.execBlockStatic ?_
  unfold withdrawTransition
  refine ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hwv)) ?_
  have hamountEval :
      evalExpr? blindAuctionConfig { contract := blindAuctionContract, locals := ∅ } evm
        (.storage (pendingReturnsRef sender)) =
          .ok (.int (Int.ofNat amount.toNat)) := by
    simpa [hamount] using withdrawPendingReturns_load evm ∅ (by simp)
  refine ExecBlock.consNormal (ExecStmt.letDecl hamountEval) ?_
  refine ExecBlock.consStatic
    (ExecStmt.iteTrue (result := .staticViolation)
      (evalExpr_withdraw_amount_gt_true evm amount hpos) ?_)
  show ExecBlock fork blindAuctionConfig
    { contract := blindAuctionContract, locals := withdrawAmountStore amount } evm
    [ .assign .storage (pendingReturnsRef sender) (.intLit 0),
      .lowLevelCall sender (.var "amount") (.newBytes (.intLit 0)) "success" "_data",
      .require (.var "success") ]
    .staticViolation
  exact ExecBlock.consStatic
    (ExecStmt.assignStatic (by simp [evalExpr?, pure]) (withdrawAssignZero evm amount) hperm)

theorem blindAuctionWithdrawSelector_size {I : ExecutionEnv}
    (hsel : selIs I ⟨#[0x3c, 0xcf, 0xd6, 0x0b]⟩) :
    4 ≤ I.calldata.size := by
  have hs := byteArray_size_eq_of_beq hsel
  have hleft : (⟨#[0x3c, 0xcf, 0xd6, 0x0b]⟩ : ByteArray).size = 4 := rfl
  rw [hleft, ByteArray.size_extract] at hs
  omega

theorem blindAuctionDispatch_withdraw {cd : ByteArray}
    (hsel : ((⟨#[0x3c, 0xcf, 0xd6, 0x0b]⟩ : ByteArray) == cd.extract 0 4) = true) :
    dispatchMsg blindAuctionContract cd = some withdrawTransition := by
  have hcd : cd.extract 0 4 = (⟨#[0x3c, 0xcf, 0xd6, 0x0b]⟩ : ByteArray) :=
    (byteArray_eq_of_beq hsel).symm
  refine dispatchMsg_eq_some_of_split
    (pre := [bidTransition, revealTransition])
    (post := [auctionEndTransition, beneficiaryGetter, biddingEndGetter, revealEndGetter,
      endedGetter, highestBidderGetter, highestBidGetter, bidsGetter])
    rfl rfl ?_ (by rw [selectorOf, blindAuctionWithdrawSelectorBytes]; exact hsel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · rw [selectorOf, blindAuctionBidSelectorBytes, hcd]; decide
  · rw [selectorOf, blindAuctionRevealSelectorBytes, hcd]; decide

theorem blindAuctionDecode_withdraw {I : ExecutionEnv} (hsz : 4 ≤ I.calldata.size) :
    decodeCalldata (withdrawTransition.params.map Param.name)
      (transitionSignature withdrawTransition).paramTypes I.calldata = some ∅ := by
  show decodeCalldata [] [] I.calldata = some ∅
  exact decodeCalldata_empty_ok hsz

theorem blindAuctionX_withdraw_nonpayable {σ σ₀ A I} {g : Sat256}
    (hwv : I.weiValue ≠ ⟨0⟩)
    (hreach : ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨332⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    RDrev fork blindAuctionBytecode g (initState σ σ₀ g A I) := by
  obtain ⟨_, _, rd332⟩ := hreach
  have rd340 := evm_run rd332 with [
    jumpdest, callvalue, dup1, iszero, push2 ⟨343⟩,
    jumpiNT (isZero_eq_zero_of_ne hwv)]
  exact rd340.revertStub (by decide) (by decide) (by decide)
    (by simp only [List.length_cons, List.length_nil]; omega)

theorem blindAuctionX_withdraw_entry {σ σ₀ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨332⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨834⟩ [⟨276⟩, blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, rd332⟩ := hreach
  have rd834 := evm_run rd332 with [
    jumpdest, callvalue, dup1, iszero, push2 ⟨343⟩,
    jumpiT (by rw [hwv]; decide) (by jump_dest),
    jumpdest, pop, push2 ⟨276⟩, push2 ⟨834⟩, jump (by jump_dest)]
  exact ⟨_, _, rd834⟩

theorem blindAuctionX_withdraw_loadAmount {σ σ₀ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨332⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C) :
    ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨850⟩
      [withdrawAmountWord σ I, ⟨276⟩, blindAuctionSelWord I]
      (withdrawLoadHashMem I) (UInt256.ofNat 3) ByteArray.empty σ k C := by
  obtain ⟨_, _, rd834⟩ := blindAuctionX_withdraw_entry
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g) hwv hreach
  have rd849₀ := evm_run rd834 with [
    jumpdest, caller, push0, swap1, dup2,
    raw mstore 0 (withdrawKeyMem I) (UInt256.ofNat 3) (by decide)
      mem_cost
      (by
        change (UInt256.toByteArray (withdrawSourceWord I)).write 0 solcFreePtrMem 0 32 =
          withdrawKeyMem I
        rfl)
      (by decide) (by evm_ov),
    push1 ⟨7⟩, push1 ⟨32⟩,
    raw mstore 0 (withdrawLoadHashMem I) (UInt256.ofNat 3) (by decide)
      mem_cost
      (by rfl)
      (by decide) (by evm_ov),
    push1 ⟨64⟩, swap1,
    raw keccak256 0 (withdrawAmountSlot I) (UInt256.ofNat 3) (by decide)
      mem_cost (withdrawLoadMappingKeccak I) (by decide) (by evm_ov)]
  obtain ⟨_, _, rd850₀⟩ := rd849₀.sload (by decide) (by evm_ov)
  exact ⟨_, _, by simpa [withdrawAmountWord, initState] using rd850₀⟩

theorem blindAuctionX_withdraw_zero {σ σ₀ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨332⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hzero : withdrawAmountWord σ I = ⟨0⟩) :
    RDret fork blindAuctionBytecode g (initState σ σ₀ g A I) σ
      ByteArray.empty := by
  obtain ⟨_, _, rd850⟩ := blindAuctionX_withdraw_loadAmount
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g) hwv hreach
  have rd852₀ := evm_run rd850 with [dup1, iszero]
  have rd852 := rd852₀
  rw [hzero, show UInt256.isZero (⟨0⟩ : UInt256) = ⟨1⟩ from by decide] at rd852
  have rd884 := evm_run rd852 with [push2 ⟨884⟩, jumpiT one_ne_zero_uint (by jump_dest)]
  have rd276 := evm_run rd884 with [jumpdest, pop, jump (by jump_dest), jumpdest]
  exact rd276.stop (by decide) (by evm_ov)

set_option maxHeartbeats 1000000 in
theorem blindAuctionX_withdraw_toCall {σ σ₀ A I} {g : Sat256}
    (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨332⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hpos : withdrawAmountWord σ I ≠ ⟨0⟩) :
    (I.perm = true ∧
    ∃ gasArg k C, RD fork blindAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨766⟩
      [gasArg, withdrawSourceWord I, withdrawAmountWord σ I,
        ⟨128⟩, ⟨0⟩, ⟨128⟩, ⟨0⟩, ⟨128⟩,
        withdrawAmountWord σ I, withdrawSourceWord I, ⟨0⟩,
        withdrawAmountWord σ I, ⟨276⟩, blindAuctionSelWord I]
      (withdrawRehashMem I) (UInt256.ofNat 3) ByteArray.empty
      (withdrawZeroMap σ I) k C) ∨
      (I.perm = false ∧ RDstatic fork blindAuctionBytecode g (initState σ σ₀ g A I)) := by
  obtain ⟨_, _, rd850⟩ := blindAuctionX_withdraw_loadAmount
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g) hwv hreach
  have hnez : UInt256.isZero (withdrawAmountWord σ I) = ⟨0⟩ :=
    isZero_eq_zero_of_ne hpos
  have rd852₀ := evm_run rd850 with [dup1, iszero]
  have rd852 := rd852₀
  rw [hnez] at rd852
  have rd873₀ := evm_run rd852 with [
    push2 ⟨884⟩, jumpiNT (by decide),
    caller, push0, dup2, dup2,
    raw mstore 0 (withdrawRehashKeyMem I) (UInt256.ofNat 3) (by decide)
      mem_cost
      (by rfl)
      (by decide) (by evm_ov),
    push1 ⟨7⟩, push1 ⟨32⟩,
    raw mstore 0 (withdrawRehashMem I) (UInt256.ofNat 3) (by decide)
      mem_cost
      (by rfl)
      (by decide) (by evm_ov),
    push1 ⟨64⟩, dup1, dup3,
    raw keccak256 0 (withdrawAmountSlot I) (UInt256.ofNat 3) (by decide)
      mem_cost (withdrawRehashMappingKeccak I) (by decide) (by evm_ov),
    dup3, swap1]
  by_cases hperm : I.perm = true
  swap
  · exact Or.inr ⟨by simpa using hperm,
      rd873₀.sstoreStatic (by simpa using hperm) (by decide) (by evm_ov)⟩
  refine Or.inl ⟨hperm, ?_⟩
  obtain ⟨_, _, rd874₀⟩ := rd873₀.sstore hperm (by decide) (by evm_ov)
  have rd765₀ := evm_run rd874₀ with [
    raw mload 0 ⟨128⟩ (UInt256.ofNat 3) (by decide)
      mem_cost (withdrawRehashMem_mload64 I) (by decide) (by evm_ov),
    swap1, swap2, swap1, dup4, swap1, push2 ⟨754⟩, jump (by jump_dest),
    jumpdest, push0, push1 ⟨64⟩,
    raw mload 0 ⟨128⟩ (UInt256.ofNat 3) (by decide)
      mem_cost (withdrawRehashMem_mload64 I) (by decide) (by evm_ov),
    dup1, dup4, sub, dup2, dup6, dup8]
  obtain ⟨gasArg, rd766⟩ := rd765₀.gas (by decide) (by evm_ov)
  exact ⟨gasArg, _, _, by simpa [withdrawZeroMap] using rd766⟩

set_option maxHeartbeats 1000000 in
theorem blindAuctionX_withdraw_callMade {σ σ₀ A I} {g : Sat256}
    (hperm : I.perm = true) (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨332⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hpos : withdrawAmountWord σ I ≠ ⟨0⟩)
    (hbalance : withdrawAmountWord σ I ≤
      (withdrawZeroMap σ I |>.get? I.codeOwner |>.elim ⟨0⟩ (·.balance)))
    (hdepth : I.depth.val < 1024) :
    ∃ (σ' : AccountMap)
      (z : Bool) (o : ByteArray) (A_in A' : Substate) (callGas : UInt256) (k C : ℕ),
      (∃ g'' : UInt256,
        (σ', g'', A', z, o) = Ethereum.EVM.Θ fork (withdrawZeroMap σ I)
          (initState σ σ₀ g A I).σ₀ A_in
          (AccountAddress.ofUInt256 (UInt256.ofNat I.codeOwner)) I.sender
          (AccountAddress.ofUInt256 (withdrawSourceWord I))
          (toExecute fork (withdrawZeroMap σ I) (AccountAddress.ofUInt256 (withdrawSourceWord I)))
          callGas (UInt256.ofNat I.gasPrice)
          (withdrawAmountWord σ I) (withdrawAmountWord σ I)
          ByteArray.empty (I.depth + 1) I.header I.blobVersionedHashes I.blocks I.perm)
      ∧ A_in.logSeries = (initState σ σ₀ g A I).substate.logSeries
      ∧ o.size < UInt256.size
      ∧ RD fork blindAuctionBytecode I g (initState σ σ₀ g A I) ⟨767⟩
          [(if z then ⟨1⟩ else ⟨0⟩), ⟨128⟩,
            withdrawAmountWord σ I, withdrawSourceWord I, ⟨0⟩,
            withdrawAmountWord σ I, ⟨276⟩, blindAuctionSelWord I]
          (withdrawRehashMem I) (UInt256.ofNat 3) o σ' k C A'.logSeries := by
  obtain ⟨gasArg, _, _, rd766⟩ := permSplit_true hperm (blindAuctionX_withdraw_toCall
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g)
    hwv hreach hpos)
  obtain ⟨σ', z, o, A_in, A', callGas, k', C', hΘ, hlogs, rd767₀, hosz⟩ :=
    rd766.callValueMade (by decide) hperm hbalance hdepth (by evm_ov)
  have hmin : (min (⟨0⟩ : UInt256) (UInt256.ofNat o.size)).toNat = 0 := by
    have hle : (⟨0⟩ : UInt256) ≤ UInt256.ofNat o.size := by
      show (0 : Nat) ≤ (UInt256.ofNat o.size).val.val
      exact Nat.zero_le _
    simp [min, hle]
  have hcd : (withdrawRehashMem I).readWithPadding (⟨128⟩ : UInt256).toNat
      (⟨0⟩ : UInt256).toNat = ByteArray.empty := by
    exact byteArray_readWithPadding_zero _ _
  have hΘ' : ∃ g'' : UInt256,
      (σ', g'', A', z, o) = Ethereum.EVM.Θ fork (withdrawZeroMap σ I)
        (initState σ σ₀ g A I).σ₀ A_in
        (AccountAddress.ofUInt256 (UInt256.ofNat I.codeOwner)) I.sender
        (AccountAddress.ofUInt256 (withdrawSourceWord I))
        (toExecute fork (withdrawZeroMap σ I) (AccountAddress.ofUInt256 (withdrawSourceWord I)))
        callGas (UInt256.ofNat I.gasPrice)
        (withdrawAmountWord σ I) (withdrawAmountWord σ I)
        ByteArray.empty (I.depth + 1) I.header I.blobVersionedHashes I.blocks I.perm := by
    rcases hΘ with ⟨g'', hΘeq⟩
    refine ⟨g'', ?_⟩
    rw [hcd] at hΘeq
    exact hΘeq
  have haw : UInt256.ofNat
      (MachineState.M (MachineState.M (UInt256.ofNat 3).toNat (⟨128⟩ : UInt256).toNat
        (⟨0⟩ : UInt256).toNat) (⟨128⟩ : UInt256).toNat (⟨0⟩ : UInt256).toNat) =
      (UInt256.ofNat 3) := by
    decide
  rw [hmin, byteArray_write_len_zero, haw] at rd767₀
  exact ⟨σ', z, o, A_in, A', callGas, k', C', hΘ', hlogs, hosz,
    by simpa [initState] using rd767₀⟩

set_option maxHeartbeats 1000000 in
theorem blindAuctionX_withdraw_callDepth {σ σ₀ A I} {g : Sat256}
    (hperm : I.perm = true) (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨332⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hpos : withdrawAmountWord σ I ≠ ⟨0⟩)
    (hdepth : I.depth = 1024) :
    ∃ k C, RD fork blindAuctionBytecode I g (initState σ σ₀ g A I) ⟨767⟩
      [⟨0⟩, ⟨128⟩, withdrawAmountWord σ I, withdrawSourceWord I, ⟨0⟩,
        withdrawAmountWord σ I, ⟨276⟩, blindAuctionSelWord I]
      (withdrawRehashMem I) (UInt256.ofNat 3) ByteArray.empty
      (withdrawZeroMap σ I) k C := by
  obtain ⟨gasArg, _, _, rd766⟩ := permSplit_true hperm (blindAuctionX_withdraw_toCall
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g)
    hwv hreach hpos)
  obtain ⟨k', C', rd767₀⟩ := rd766.callValueDepthLimit hperm (by decide) hdepth (by evm_ov)
  have hmin : (min (⟨0⟩ : UInt256) (UInt256.ofNat ByteArray.empty.size)).toNat = 0 := by
    decide
  have haw : UInt256.ofNat
      (MachineState.M (MachineState.M (UInt256.ofNat 3).toNat (⟨128⟩ : UInt256).toNat
        (⟨0⟩ : UInt256).toNat) (⟨128⟩ : UInt256).toNat (⟨0⟩ : UInt256).toNat) =
      (UInt256.ofNat 3) := by
    decide
  rw [hmin, byteArray_write_len_zero, haw] at rd767₀
  exact ⟨k', C', by simpa [withdrawZeroMap, initState] using rd767₀⟩

set_option maxHeartbeats 1000000 in
theorem blindAuctionX_withdraw_callInsufficient {σ σ₀ A I} {g : Sat256}
    (hperm : I.perm = true) (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨332⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hpos : withdrawAmountWord σ I ≠ ⟨0⟩)
    (hbalance : ¬ withdrawAmountWord σ I ≤
      (withdrawZeroMap σ I |>.get? I.codeOwner |>.elim ⟨0⟩ (·.balance)))
    (hdepth : I.depth.val < 1024) :
    ∃ k C, RD fork blindAuctionBytecode I g (initState σ σ₀ g A I) ⟨767⟩
      [⟨0⟩, ⟨128⟩, withdrawAmountWord σ I, withdrawSourceWord I, ⟨0⟩,
        withdrawAmountWord σ I, ⟨276⟩, blindAuctionSelWord I]
      (withdrawRehashMem I) (UInt256.ofNat 3) ByteArray.empty
      (withdrawZeroMap σ I) k C := by
  obtain ⟨gasArg, _, _, rd766⟩ := permSplit_true hperm (blindAuctionX_withdraw_toCall
    (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g)
    hwv hreach hpos)
  obtain ⟨k', C', rd767₀⟩ :=
    RD.callValueInsufficientBalance rd766 hperm
      (by decide) hbalance hdepth (by evm_ov)
  have hmin : (min (⟨0⟩ : UInt256) (UInt256.ofNat ByteArray.empty.size)).toNat = 0 := by
    decide
  have haw : UInt256.ofNat
      (MachineState.M (MachineState.M (UInt256.ofNat 3).toNat (⟨128⟩ : UInt256).toNat
        (⟨0⟩ : UInt256).toNat) (⟨128⟩ : UInt256).toNat (⟨0⟩ : UInt256).toNat) =
      (UInt256.ofNat 3) := by
    decide
  rw [hmin, byteArray_write_len_zero, haw] at rd767₀
  exact ⟨k', C', by simpa [withdrawZeroMap, initState] using rd767₀⟩

theorem blindAuctionX_withdraw_postCallEmpty_toBranch {σ σ₀ A I} {g : Sat256}
    {acc : AccountMap}
    {mem : ByteArray} {aw : UInt256} {k C : ℕ} {z amount sender : UInt256}
    (rd : RD fork blindAuctionBytecode I g (initState σ σ₀ g A I) ⟨767⟩
      [z, ⟨128⟩, amount, sender, ⟨0⟩, amount, ⟨276⟩, blindAuctionSelWord I]
      mem aw ByteArray.empty acc k C logs) :
    ∃ k' C', RD fork blindAuctionBytecode I g (initState σ σ₀ g A I) ⟨822⟩
      [z, amount, ⟨276⟩, blindAuctionSelWord I] mem aw ByteArray.empty acc k' C' logs := by
  refine ⟨_, _, evm_run rd with [
    swap3, pop, pop, pop,
    returndatasize, dup1, push0, dup2, eq, push2 ⟨812⟩,
    jumpiT (by decide) (by jump_dest),
    jumpdest, push1 ⟨96⟩, swap2, pop,
    jumpdest, pop, pop, swap1, pop]⟩

set_option maxHeartbeats 1000000 in
theorem blindAuctionX_withdraw_postCallNonempty_toBranch {σ σ₀ A I} {g : Sat256}
    {acc : AccountMap}
    {mem : ByteArray} {k C : ℕ} {z amount sender : UInt256} {o : ByteArray}
    (rd : RD fork blindAuctionBytecode I g (initState σ σ₀ g A I) ⟨767⟩
      [z, ⟨128⟩, amount, sender, ⟨0⟩, amount, ⟨276⟩, blindAuctionSelWord I]
      mem (UInt256.ofNat 3) o acc k C logs)
    (hfp : (if (⟨64⟩ : UInt256).toNat ≥ mem.size then ⟨0⟩
        else UInt256.ofNat
          (fromByteArrayBigEndian (mem.readWithPadding (⟨64⟩ : UInt256).toNat 32))) =
        ⟨128⟩)
    (ho0 : o.size ≠ 0) (hosz : o.size < UInt256.size) :
    ∃ mem' aw' k' C', RD fork blindAuctionBytecode I g (initState σ σ₀ g A I) ⟨822⟩
      [z, amount, ⟨276⟩, blindAuctionSelWord I] mem' aw' o acc k' C' logs := by
  let rdsz : UInt256 := UInt256.ofNat o.size
  have hrdsz_toNat : rdsz.toNat = o.size := by
    simpa [rdsz] using UInt256.toNat_ofNat_of_lt hosz
  have hrdsz_ne : rdsz ≠ ⟨0⟩ := by
    intro h
    have hnat : rdsz.toNat = 0 := by rw [h]; rfl
    exact ho0 (by rwa [hrdsz_toNat] at hnat)
  have heq0 : UInt256.eq rdsz (⟨0⟩ : UInt256) = ⟨0⟩ := u256_eq_of_ne hrdsz_ne
  have rd776₀ := evm_run rd with [swap3, pop, pop, pop, returndatasize, dup1, push0, dup2, eq]
  have rd776 := rd776₀
  change UInt256.eq rdsz (⟨0⟩ : UInt256) = ⟨0⟩ at heq0
  rw [show UInt256.ofNat o.size = rdsz from rfl, heq0] at rd776
  have rd780 := evm_run rd776 with [push2 ⟨812⟩, jumpiNT (by decide)]
  let rounded : UInt256 := UInt256.land (UInt256.add rdsz ⟨63⟩) (UInt256.lnot ⟨31⟩)
  let mem2 : ByteArray := (UInt256.toByteArray (UInt256.add ⟨128⟩ rounded)).write 0 mem 64 32
  have rd798 := evm_run rd780 with [
    push1 ⟨64⟩,
    raw mload 0 ⟨128⟩ (UInt256.ofNat 3) (by decide)
      mem_cost hfp (by decide) (by evm_ov),
    swap2, pop, push1 ⟨31⟩, not, push1 ⟨63⟩, returndatasize, add, and, dup3, add,
    push1 ⟨64⟩,
    raw mstore 0 mem2 (UInt256.ofNat 3) (by decide)
      mem_cost (by rfl) (by decide) (by evm_ov)]
  let mem3 : ByteArray := (UInt256.toByteArray rdsz).write 0 mem2 128 32
  have rd801 := evm_run rd798 with [
    returndatasize, dup3,
    raw mstore (Cₘ (UInt256.ofNat 5) - Cₘ (UInt256.ofNat 3))
      mem3 (UInt256.ofNat 5) (by decide)
      (by
        simp [M]
        decide)
      (by rfl) (by decide) (by evm_ov)]
  have rd807 := evm_run rd801 with [returndatasize, push0, push1 ⟨32⟩, dup5, add]
  let copyDest : UInt256 := (⟨128⟩ : UInt256) + ⟨32⟩
  let copyLen : UInt256 := UInt256.ofNat o.size
  have hcopyDest_toNat : copyDest.toNat = 160 := by
    decide
  have hcopyLen_toNat : copyLen.toNat = o.size := by
    simpa [copyLen] using UInt256.toNat_ofNat_of_lt hosz
  let mem4 : ByteArray := o.write 0 mem3 copyDest.toNat copyLen.toNat
  have haw4 :
      UInt256.ofNat (MachineState.M (UInt256.ofNat 5).toNat copyDest.toNat copyLen.toNat) =
        SimpleAuction.withdrawReturnDataActiveWords o := by
    simp [SimpleAuction.withdrawReturnDataActiveWords, copyDest, copyLen, hcopyDest_toNat,
      hcopyLen_toNat]
  have rd808 := RD.returndatacopy
    (Cₘ (SimpleAuction.withdrawReturnDataActiveWords o) - Cₘ (UInt256.ofNat 5))
    mem4
    (SimpleAuction.withdrawReturnDataActiveWords o)
    rd807 (by decide)
    (by rw [show (⟨0⟩ : UInt256).toNat = 0 from rfl, hcopyLen_toNat]; omega)
    (by
      simp [M, copyDest, copyLen,
        SimpleAuction.withdrawReturnDataActiveWords, hcopyDest_toNat, hcopyLen_toNat])
    (by rfl)
    haw4
    (by evm_ov)
  have rd817 := evm_run rd808 with [push2 ⟨817⟩, jump (by jump_dest), jumpdest]
  exact ⟨_, _, _, _, evm_run rd817 with [pop, pop, swap1, pop]⟩

theorem blindAuctionX_withdraw_requireSuccess_return {σ σ₀ A I} {g : Sat256}
    {acc : AccountMap}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {k C : ℕ} {amount : UInt256}
    (rd : RD fork blindAuctionBytecode I g (initState σ σ₀ g A I) ⟨822⟩
      [⟨1⟩, amount, ⟨276⟩, blindAuctionSelWord I]
      mem aw rdata acc k C logs) :
    RDret fork blindAuctionBytecode g (initState σ σ₀ g A I) acc ByteArray.empty logs := by
  have rd276 := evm_run rd with [
    dup1, push2 ⟨830⟩, jumpiT (by decide) (by jump_dest),
    jumpdest, pop, pop, jump (by jump_dest), jumpdest]
  exact rd276.stop (by decide) (by evm_ov)

theorem blindAuctionX_withdraw_requireSuccess_revert {σ σ₀ A I} {g : Sat256}
    {acc : AccountMap}
    {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {k C : ℕ} {amount : UInt256}
    (rd : RD fork blindAuctionBytecode I g (initState σ σ₀ g A I) ⟨822⟩
      [⟨0⟩, amount, ⟨276⟩, blindAuctionSelWord I]
      mem aw rdata acc k C logs) :
    RDrev fork blindAuctionBytecode g (initState σ σ₀ g A I) := by
  have rd827 := evm_run rd with [dup1, push2 ⟨830⟩, jumpiNT (by decide), push0, push0]
  exact RD.rev _ rd827 (by decide)
    (by rfl)
    (by evm_ov)

theorem blindAuctionX_withdraw_afterCall_revert {σ σ₀ A I} {g : Sat256}
    {acc : AccountMap} {o : ByteArray} {k C : ℕ}
    {amount : UInt256}
    (rd : RD fork blindAuctionBytecode I g (initState σ σ₀ g A I) ⟨767⟩
      [⟨0⟩, ⟨128⟩, amount, withdrawSourceWord I, ⟨0⟩, amount, ⟨276⟩,
        blindAuctionSelWord I]
      (withdrawRehashMem I) (UInt256.ofNat 3) o acc k C logs)
    (hosz : o.size < UInt256.size) :
    RDrev fork blindAuctionBytecode g (initState σ σ₀ g A I) := by
  by_cases ho : o.size = 0
  · have hoempty : o = ByteArray.empty := byteArray_eq_empty_of_size_eq_zero o ho
    subst o
    obtain ⟨_, _, rd822⟩ :=
      blindAuctionX_withdraw_postCallEmpty_toBranch
        (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g) rd
    exact blindAuctionX_withdraw_requireSuccess_revert rd822
  · obtain ⟨_, _, _, _, rd822⟩ :=
      blindAuctionX_withdraw_postCallNonempty_toBranch
        (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g) rd
        (withdrawRehashMem_mload64 I) ho hosz
    exact blindAuctionX_withdraw_requireSuccess_revert rd822

theorem blindAuctionX_withdraw_afterCall_return {σ σ₀ A I} {g : Sat256}
    {acc : AccountMap} {o : ByteArray} {k C : ℕ}
    {amount : UInt256}
    (rd : RD fork blindAuctionBytecode I g (initState σ σ₀ g A I) ⟨767⟩
      [⟨1⟩, ⟨128⟩, amount, withdrawSourceWord I, ⟨0⟩, amount, ⟨276⟩,
        blindAuctionSelWord I]
      (withdrawRehashMem I) (UInt256.ofNat 3) o acc k C logs)
    (hosz : o.size < UInt256.size) :
    RDret fork blindAuctionBytecode g (initState σ σ₀ g A I) acc ByteArray.empty logs := by
  by_cases ho : o.size = 0
  · have hoempty : o = ByteArray.empty := byteArray_eq_empty_of_size_eq_zero o ho
    subst o
    obtain ⟨_, _, rd822⟩ :=
      blindAuctionX_withdraw_postCallEmpty_toBranch
        (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g) rd
    exact blindAuctionX_withdraw_requireSuccess_return rd822
  · obtain ⟨_, _, _, _, rd822⟩ :=
      blindAuctionX_withdraw_postCallNonempty_toBranch
        (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g) rd
        (withdrawRehashMem_mload64 I) ho hosz
    exact blindAuctionX_withdraw_requireSuccess_return rd822

theorem blindAuctionX_withdraw_callDepth_revert {σ σ₀ A I} {g : Sat256}
    (hperm : I.perm = true) (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨332⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hpos : withdrawAmountWord σ I ≠ ⟨0⟩)
    (hdepth : I.depth = 1024) :
    RDrev fork blindAuctionBytecode g (initState σ σ₀ g A I) := by
  obtain ⟨_, _, rd767⟩ :=
    blindAuctionX_withdraw_callDepth (g := g) hperm hwv hreach hpos hdepth
  obtain ⟨_, _, rd822⟩ :=
    blindAuctionX_withdraw_postCallEmpty_toBranch
      (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g) rd767
  exact blindAuctionX_withdraw_requireSuccess_revert rd822

theorem blindAuctionX_withdraw_callInsufficient_revert {σ σ₀ A I} {g : Sat256}
    (hperm : I.perm = true) (hwv : I.weiValue = ⟨0⟩)
    (hreach : ∃ k C, RD fork blindAuctionBytecode I g
      (initState σ σ₀ g A I) ⟨332⟩ [blindAuctionSelWord I]
      solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ k C)
    (hpos : withdrawAmountWord σ I ≠ ⟨0⟩)
    (hbalance : ¬ withdrawAmountWord σ I ≤
      (withdrawZeroMap σ I |>.get? I.codeOwner |>.elim ⟨0⟩ (·.balance)))
    (hdepth : I.depth.val < 1024) :
    RDrev fork blindAuctionBytecode g (initState σ σ₀ g A I) := by
  obtain ⟨_, _, rd767⟩ :=
    blindAuctionX_withdraw_callInsufficient (g := g) hperm hwv hreach hpos hbalance hdepth
  obtain ⟨_, _, rd822⟩ :=
    blindAuctionX_withdraw_postCallEmpty_toBranch
      (σ := σ) (σ₀ := σ₀) (A := A) (I := I) (g := g) rd767
  exact blindAuctionX_withdraw_requireSuccess_revert rd822

theorem blindAuctionWithdrawBodyReverts_nonpayable {evm : EVM.State} {locals : Store}
    (h : evm.executionEnv.weiValue ≠ ⟨0⟩) :
    ExecTransitionBody fork blindAuctionConfig blindAuctionContract evm locals
      withdrawTransition.body .reverted := by
  dsimp [withdrawTransition]
  exact bodyReverts_nonPayable h

/-- `withdraw()` body (pc 332) refines its transition. -/
theorem blindAuctionWithdrawBodyCore {σ σ₀ A I}
    {g : UInt256}
    (hcode : I.code = blindAuctionBytecode) (hsize : I.calldata.size < UInt256.size)
    (hsel : selIs I ⟨#[0x3c, 0xcf, 0xd6, 0x0b]⟩)
    (hreach : ∃ k C, RD fork blindAuctionBytecode I (Sat256.ofUInt256 g)
      (initState σ σ₀ (Sat256.ofUInt256 g) A I) ⟨332⟩
      [blindAuctionSelWord I] solcFreePtrMem (UInt256.ofNat 3) ByteArray.empty σ
      k C)
 :
    runtimeRefinementFor fork blindAuctionConfig blindAuctionContract
      σ σ₀ g A I := by
  have _hsize : I.calldata.size < UInt256.size := hsize

  have hsz := blindAuctionWithdrawSelector_size hsel
  have hd := blindAuctionDispatch_withdraw (cd := I.calldata) hsel
  have hdec := blindAuctionDecode_withdraw (I := I) hsz
  by_cases hwv : I.weiValue = ⟨0⟩
  · by_cases hzero : withdrawAmountWord σ I = ⟨0⟩
    · have hzeroS : withdrawAmountWord σ I = ⟨0⟩ := hzero
      let evmS := initState σ σ₀ (Sat256.ofUInt256 g) A I
      have hamountS :
          Stele.EVM.storageLoad evmS evmS.executionEnv.codeOwner
              (withdrawAmountSlot evmS.executionEnv) =
            withdrawAmountWord σ I := by
        simp [evmS, initState, withdrawAmountWord, Stele.EVM.storageLoad,
          State.lookupAccount, Account.lookupStorage]
      have hbody :
          ExecTransitionBody fork blindAuctionConfig blindAuctionContract evmS ∅
            withdrawTransition.body
            (.returned
              { contract := blindAuctionContract
                locals := withdrawAmountStore (withdrawAmountWord σ I) }
              evmS none) :=
        blindAuctionWithdrawBodyReturns_zero evmS (withdrawAmountWord σ I)
          (by simpa [evmS, initState] using hwv) hamountS hzeroS
      exact (blindAuctionX_withdraw_zero (g := Sat256.ofUInt256 g) hwv hreach hzero)
        |>.reEquivExecution hcode hd hdec hbody
          (returnEquiv.fallthrough rfl rfl (by native_decide))
    · have hnonzero : withdrawAmountWord σ I ≠ ⟨0⟩ := hzero
      have hposS : withdrawAmountWord σ I ≠ ⟨0⟩ := hnonzero
      let evmS := initState σ σ₀ (Sat256.ofUInt256 g) A I
      let evmSZero := withdrawZeroState evmS
      have hamountS :
          Stele.EVM.storageLoad evmS evmS.executionEnv.codeOwner
              (withdrawAmountSlot evmS.executionEnv) =
            withdrawAmountWord σ I := by
        simp [evmS, initState, withdrawAmountWord, Stele.EVM.storageLoad,
          State.lookupAccount, Account.lookupStorage]
      have hZeroMap : withdrawZeroMap σ I = withdrawZeroMap σ I := rfl
      by_cases hperm : I.perm = true
      swap
      · have hpf : I.perm = false := by simpa using hperm
        exact (permSplit_false hpf (blindAuctionX_withdraw_toCall (g := Sat256.ofUInt256 g)
            hwv hreach hnonzero)).reEquivStaticHalt hcode hd hdec
          (blindAuctionWithdrawBodyStatic evmS (withdrawAmountWord σ I)
            (by simpa [evmS, initState] using hwv) hamountS hposS
            (by simpa [evmS, initState] using hpf))
      by_cases hdepthEq : I.depth = 1024
      · let evmSFail : EVM.State :=
          { evmSZero with
            substate := (Ethereum.EVM.callSubstate fork evmSZero.accountMap
              (EVM.address evmSZero.executionEnv.source) evmSZero.substate) }
        have hcall :
            callViaEVM fork evmSZero (EVM.address evmSZero.executionEnv.source)
              (Int.ofNat (withdrawAmountWord σ I).toNat) ByteArray.empty
              (false, evmSFail, ByteArray.empty) := by
          apply callViaEVM.callNotMade
          · rfl
          · rfl
          · rintro ⟨_, hdepthNe⟩
            exact hdepthNe (by
              simpa [evmSZero, withdrawZeroState, withdrawClearedState, evmS, initState,
                storageStore_executionEnv] using hdepthEq)
        have hbody :
            ExecTransitionBody fork blindAuctionConfig blindAuctionContract evmS ∅
              withdrawTransition.body .reverted :=
          blindAuctionWithdrawBodyReverts_callFailure (hperm := by assumption) evmS evmSFail
            (withdrawAmountWord σ I) ByteArray.empty
            (by simpa [evmS, initState] using hwv) hamountS hposS
            (by simpa [evmSZero] using hcall)
        exact (blindAuctionX_withdraw_callDepth_revert (g := Sat256.ofUInt256 g)
            hperm hwv hreach hnonzero hdepthEq)
          |>.reEquivExecutionRevert hcode hd hdec hbody
      · have hdepthLt : I.depth.val < 1024 := by
          have hle : I.depth.val ≤ 1024 := Nat.le_of_lt_succ I.depth.isLt
          have hneVal : I.depth.val ≠ 1024 := by
            intro hv
            apply hdepthEq
            exact Fin.ext hv
          omega
        by_cases hbalance : withdrawAmountWord σ I ≤
            (withdrawZeroMap σ I |>.get? I.codeOwner |>.elim ⟨0⟩ (·.balance))
        · obtain ⟨σ', z, out, A_in, A', callGas, kCall, CCall, hTheta, hlogsIn, houtsz, rd767⟩ :=
            blindAuctionX_withdraw_callMade (g := Sat256.ofUInt256 g) hperm hwv hreach
              hzero hbalance hdepthLt
          obtain ⟨g'', hThetaEq⟩ := hTheta
          let evmEZero : EVM.State :=
            { initState σ σ₀ (Sat256.ofUInt256 g) A I with
              accountMap := withdrawZeroMap σ I }
          let evmECall : EVM.State :=
            { evmEZero with accountMap := σ', substate := A' }
          let targetE : EVM.Address := AccountAddress.ofUInt256 (withdrawSourceWord I)
          let valueE : ℤ := Int.ofNat (withdrawAmountWord σ I).toNat
          have hcallE :
              callViaEVM fork evmEZero targetE valueE ByteArray.empty (z, evmECall, out) := by
            refine callViaEVM.callMade
              (valueWord := withdrawAmountWord σ I)
              (σ' := σ') (g' := g'') (A' := A')
              ?_ ?_ ?_ ?_ ?_
            · exact (wordOfInt_ofNat_toNat (withdrawAmountWord σ I)).symm
            · refine ⟨callGas, A_in, ?_, hlogsIn⟩
              simpa [evmEZero, targetE, valueE, initState, hperm, accountAddress_roundtrip,
                withdrawSourceWord] using hThetaEq
            · simp [evmECall]
            · simpa [evmEZero, initState] using hbalance
            · intro hd'
              exact hdepthEq (by simpa [evmEZero, initState] using hd')
          have hAddressId (a : AccountAddress) : EVM.address a = a := by
            apply Fin.ext
            simp [EVM.address, EVM.uintN]
            exact Nat.mod_eq_of_lt a.isLt
          have hTargetEq : targetE = EVM.address evmSZero.executionEnv.source := by
            calc
              targetE = I.source := by
                simpa [targetE, withdrawSourceWord] using accountAddress_roundtrip I.source
              _ = EVM.address evmSZero.executionEnv.source := by
                simp [evmSZero, withdrawZeroState, withdrawClearedState, evmS, initState,
                  storageStore_executionEnv, hAddressId]
          have hValueEq : valueE = Int.ofNat (withdrawAmountWord σ I).toNat := by
            rfl
          have hZeroState : evmEZero = evmSZero := by
            have hMap : evmEZero.accountMap = evmSZero.accountMap := by
              change withdrawZeroMap σ I =
                (Stele.EVM.storageStore (initState σ σ₀ (Sat256.ofUInt256 g) A I)
                  I.codeOwner (withdrawAmountSlot I) ⟨0⟩).accountMap
              rw [withdrawZeroMap, storageStore_accountMap]
              rfl
            calc
              evmEZero = {evmS with accountMap := evmEZero.accountMap} := by rfl
              _ = {evmS with accountMap := evmSZero.accountMap} := by
                exact congrArg (fun accounts => {evmS with accountMap := accounts}) hMap
              _ = evmSZero := by
                unfold evmSZero withdrawZeroState withdrawClearedState Stele.EVM.storageStore
                cases evmS.lookupAccount evmS.executionEnv.codeOwner <;>
                  simp [Option.option, State.setAccount]
          let evmSCall : EVM.State :=
            { evmSZero with accountMap := σ', substate := A' }
          have hcallS :
              callViaEVM fork evmSZero (EVM.address evmSZero.executionEnv.source)
                (Int.ofNat (withdrawAmountWord σ I).toNat) ByteArray.empty
                (z, evmSCall, out) := by
            simpa [evmSCall, hTargetEq, hValueEq, ← hZeroState, evmECall] using hcallE
          cases z
          · have hbody :
                ExecTransitionBody fork blindAuctionConfig blindAuctionContract evmS ∅
                  withdrawTransition.body .reverted :=
              blindAuctionWithdrawBodyReverts_callFailure (hperm := by assumption) evmS evmSCall
                (withdrawAmountWord σ I) out
                (by simpa [evmS, initState] using hwv) hamountS hposS
                (by simpa [evmSZero] using hcallS)
            exact (blindAuctionX_withdraw_afterCall_revert
                (g := Sat256.ofUInt256 g) (by simpa using rd767) houtsz)
              |>.reEquivExecutionRevert hcode hd hdec hbody
          · have hbody :
                ExecTransitionBody fork blindAuctionConfig blindAuctionContract evmS ∅
                  withdrawTransition.body
                  (.returned
                    { contract := blindAuctionContract
                      locals := withdrawCallStore (withdrawAmountWord σ I) true out }
                    evmSCall none) :=
              blindAuctionWithdrawBodyReturns_callSuccess (hperm := by assumption) evmS evmSCall
                (withdrawAmountWord σ I) out
                (by simpa [evmS, initState] using hwv) hamountS hposS
                (by simpa [evmSZero] using hcallS)
            have hret : RDret fork blindAuctionBytecode (Sat256.ofUInt256 g)
                (initState σ σ₀ (Sat256.ofUInt256 g) A I)
                σ' ByteArray.empty A'.logSeries :=
              blindAuctionX_withdraw_afterCall_return (g := Sat256.ofUInt256 g)
                (by simpa using rd767) houtsz
            exact hret.reEquivExecutionGen hcode hd hdec hbody
              (by simp [evmSCall])
              (returnEquiv.fallthrough rfl rfl (by native_decide))
        · let evmSFail : EVM.State :=
            { evmSZero with
              substate := (Ethereum.EVM.callSubstate fork evmSZero.accountMap
                (EVM.address evmSZero.executionEnv.source) evmSZero.substate) }
          have hBalEq :
              (withdrawZeroMap σ I |>.get? I.codeOwner |>.elim ⟨0⟩ (·.balance)) =
                (withdrawZeroMap σ I |>.get? I.codeOwner |>.elim ⟨0⟩ (·.balance)) :=
            accountMap_balance_eq_of_eq hZeroMap I.codeOwner
          have hcall :
              callViaEVM fork evmSZero (EVM.address evmSZero.executionEnv.source)
                (Int.ofNat (withdrawAmountWord σ I).toNat) ByteArray.empty
                (false, evmSFail, ByteArray.empty) := by
            apply callViaEVM.callNotMade
            · rfl
            · rfl
            · rintro ⟨hvalueBal, _⟩
              rw [wordOfInt_ofNat_toNat] at hvalueBal
              have hvalueBalS :
                    withdrawAmountWord σ I ≤
                      (withdrawZeroMap σ I |>.get? I.codeOwner |>.elim ⟨0⟩
                        (·.balance)) := by
                simpa [evmSZero, withdrawZeroState, withdrawClearedState, evmS, initState,
                  withdrawZeroMap, storageStore_accountMap,
                  storageStore_executionEnv] using hvalueBal
              exact hbalance (by simpa using hvalueBalS)
          have hbody :
              ExecTransitionBody fork blindAuctionConfig blindAuctionContract evmS ∅
                withdrawTransition.body .reverted :=
            blindAuctionWithdrawBodyReverts_callFailure (hperm := by assumption) evmS evmSFail
              (withdrawAmountWord σ I) ByteArray.empty
              (by simpa [evmS, initState] using hwv) hamountS hposS
              (by simpa [evmSZero] using hcall)
          exact (blindAuctionX_withdraw_callInsufficient_revert (g := Sat256.ofUInt256 g)
              hperm hwv hreach hzero hbalance hdepthLt)
            |>.reEquivExecutionRevert hcode hd hdec hbody
  · have hrev := blindAuctionX_withdraw_nonpayable (g := Sat256.ofUInt256 g) hwv hreach
    have hbody :
        ExecTransitionBody fork blindAuctionConfig blindAuctionContract
          (initState σ σ₀ (Sat256.ofUInt256 g) A I) ∅
          withdrawTransition.body .reverted := by
      exact blindAuctionWithdrawBodyReverts_nonpayable
        (by simp only [initState]; exact hwv)
    exact hrev.reEquivExecutionRevert hcode hd hdec hbody

end BlindAuction
