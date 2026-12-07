import Benchmarks.Dss.Flipper.BidAccess

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Benchmarks.Dss.Flipper

/-! ## Generic `delete bids[id]` helpers -/

abbrev bidEvaledBaseRefOfWord (id : UInt256) : EvaledStorageRef :=
  { base := "bids", steps := [.mindex (.int (Int.ofNat id.toNat))] }

abbrev bidDeleteSlot2ClearedWord : UInt256 :=
  ⟨0⟩

abbrev bidDeletedEVM (evm : EVM.State) (id : UInt256) : EVM.State :=
  let base := bidBaseOfWord id
  let evm0 := Stele.EVM.storageStore evm evm.executionEnv.codeOwner base ⟨0⟩
  let evm1 := Stele.EVM.storageStore evm0 evm0.executionEnv.codeOwner (base + ⟨1⟩) ⟨0⟩
  let evm2 := Stele.EVM.storageStore evm1 evm1.executionEnv.codeOwner (base + ⟨2⟩)
    (setAddressOffset0Word
      (Stele.EVM.storageLoad evm1 evm1.executionEnv.codeOwner (base + ⟨2⟩)) ⟨0⟩)
  let evm3 := Stele.EVM.storageStore evm2 evm2.executionEnv.codeOwner (base + ⟨2⟩)
    (setUint48Offset20Word
      (Stele.EVM.storageLoad evm2 evm2.executionEnv.codeOwner (base + ⟨2⟩)) ⟨0⟩)
  let evm4 := Stele.EVM.storageStore evm3 evm3.executionEnv.codeOwner (base + ⟨2⟩)
    (setUint48Offset26Word
      (Stele.EVM.storageLoad evm3 evm3.executionEnv.codeOwner (base + ⟨2⟩)) ⟨0⟩)
  let evm5 := Stele.EVM.storageStore evm4 evm4.executionEnv.codeOwner (base + ⟨3⟩)
    (setAddressOffset0Word
      (Stele.EVM.storageLoad evm4 evm4.executionEnv.codeOwner (base + ⟨3⟩)) ⟨0⟩)
  let evm6 := Stele.EVM.storageStore evm5 evm5.executionEnv.codeOwner (base + ⟨4⟩)
    (setAddressOffset0Word
      (Stele.EVM.storageLoad evm5 evm5.executionEnv.codeOwner (base + ⟨4⟩)) ⟨0⟩)
  Stele.EVM.storageStore evm6 evm6.executionEnv.codeOwner (base + ⟨5⟩) ⟨0⟩

abbrev bidDeleteCollapsedAccountMap (owner : AccountAddress) (σ : AccountMap)
    (id : UInt256) : AccountMap :=
  let base := bidBaseOfWord id
  let σ0 := sstoreAccountMap owner σ base ⟨0⟩
  let σ1 := sstoreAccountMap owner σ0 (base + ⟨1⟩) ⟨0⟩
  let σ2 := sstoreAccountMap owner σ1 (base + ⟨2⟩) ⟨0⟩
  let σ3 := sstoreAccountMap owner σ2 (base + ⟨3⟩)
    (setAddressOffset0Word
      ((σ2.get? owner).option ⟨0⟩ (fun acc => acc.storage.getD (base + ⟨3⟩) ⟨0⟩))
      ⟨0⟩)
  let σ4 := sstoreAccountMap owner σ3 (base + ⟨4⟩)
    (setAddressOffset0Word
      ((σ3.get? owner).option ⟨0⟩ (fun acc => acc.storage.getD (base + ⟨4⟩) ⟨0⟩))
      ⟨0⟩)
  sstoreAccountMap owner σ4 (base + ⟨5⟩) ⟨0⟩

abbrev bidDeleteSourceAccountMap (owner : AccountAddress) (σ : AccountMap)
    (id : UInt256) : AccountMap :=
  let base := bidBaseOfWord id
  let σ0 := sstoreAccountMap owner σ base ⟨0⟩
  let σ1 := sstoreAccountMap owner σ0 (base + ⟨1⟩) ⟨0⟩
  let σ2 := sstoreAccountMap owner σ1 (base + ⟨2⟩)
    (setAddressOffset0Word
      ((σ1.get? owner).option ⟨0⟩ (fun acc => acc.storage.getD (base + ⟨2⟩) ⟨0⟩))
      ⟨0⟩)
  let σ3 := sstoreAccountMap owner σ2 (base + ⟨2⟩)
    (setUint48Offset20Word
      ((σ2.get? owner).option ⟨0⟩ (fun acc => acc.storage.getD (base + ⟨2⟩) ⟨0⟩))
      ⟨0⟩)
  let σ4 := sstoreAccountMap owner σ3 (base + ⟨2⟩)
    (setUint48Offset26Word
      ((σ3.get? owner).option ⟨0⟩ (fun acc => acc.storage.getD (base + ⟨2⟩) ⟨0⟩))
      ⟨0⟩)
  let σ5 := sstoreAccountMap owner σ4 (base + ⟨3⟩)
    (setAddressOffset0Word
      ((σ4.get? owner).option ⟨0⟩ (fun acc => acc.storage.getD (base + ⟨3⟩) ⟨0⟩))
      ⟨0⟩)
  let σ6 := sstoreAccountMap owner σ5 (base + ⟨4⟩)
    (setAddressOffset0Word
      ((σ5.get? owner).option ⟨0⟩ (fun acc => acc.storage.getD (base + ⟨4⟩) ⟨0⟩))
      ⟨0⟩)
  sstoreAccountMap owner σ6 (base + ⟨5⟩) ⟨0⟩

theorem evalStorageRef_bidRef_of_get_id {evm : EVM.State} {locals : Store} {id : UInt256}
    (hid : locals.get? "id" = some (.int (Int.ofNat id.toNat))) :
    evalStorageRef config { contract := contract, locals := locals } evm (bidRef (.var "id")) =
      .ok (bidEvaledBaseRefOfWord id) := by
  rw [evalStorageRef, bidRef]
  simp only [evalStorageRefSteps, evalStorageRefStep, evalExpr?, EvalResult.bind, bind,
    pure, EvalResult.ofOption]
  rw [hid]
  simp [bidEvaledBaseRefOfWord, valueToKey?]

theorem resolveStorageRef_bidRef_of_get_id {evm : EVM.State} {locals : Store} {id : UInt256}
    (hid : locals.get? "id" = some (.int (Int.ofNat id.toNat)))
    (hbids : locals.get? "bids" = none) :
    resolveStorageRef? config { contract := contract, locals := locals } evm
      (bidRef (.var "id")) = .ok (bidEvaledBaseRefOfWord id, BidStructTy) := by
  rw [resolveStorageRef?]
  simp only [EvalResult.bind, bind]
  rw [evalStorageRef_bidRef_of_get_id (evm := evm) (locals := locals) (id := id) hid]
  simp only [bidRef]
  rw [hbids]
  simp [bidEvaledBaseRefOfWord, contract, storageDecls, storageTypeAt?, storageTypeStep?,
    EvalResult.ofOption, pure]

theorem clearStorage_bid_bid {s : SlotMap} {id : UInt256} :
    solidityClearStorage? storageLayoutRaw s
      { base := "bids", steps := [.mindex (.int (Int.ofNat id.toNat)), .field "bid"] }
      uint256St =
        .ok (s.store (bidBaseOfWord id) ⟨0⟩) := by
  simp only [uint256St, config, storageLayout, solidityStorageBackend, solidityClearStorage?, solidityLeafLoc?, EvalResult.ofOption]
  simp only [storageLayoutRaw, bidsBase_intOfNatWord]
  change (match storageLocStore s (wordLoc (bidBaseOfWord id))
      (.int (Int.ofNat (⟨0⟩ : UInt256).toNat)) with
    | some a => EvalResult.ok a
    | none => EvalResult.error EvalError.storageError) = _
  erw [storageLocStore_uint256 s]

theorem clearStorage_bid_lot {s : SlotMap} {id : UInt256} :
    solidityClearStorage? storageLayoutRaw s
      { base := "bids", steps := [.mindex (.int (Int.ofNat id.toNat)), .field "lot"] }
      uint256St =
        .ok (s.store (bidSlotOfWord id ⟨1⟩) ⟨0⟩) := by
  simp only [uint256St, config, storageLayout, solidityStorageBackend, solidityClearStorage?, solidityLeafLoc?, EvalResult.ofOption]
  simp only [storageLayoutRaw, bidsBase_intOfNatWord]
  change (match storageLocStore s (wordLoc (bidBaseOfWord id + ⟨1⟩))
      (.int (Int.ofNat (⟨0⟩ : UInt256).toNat)) with
    | some a => EvalResult.ok a
    | none => EvalResult.error EvalError.storageError) = _
  rw [show bidSlotOfWord id ⟨1⟩ = bidBaseOfWord id + ⟨1⟩ by rfl]
  erw [storageLocStore_uint256 s]

theorem clearStorage_bid_guy {s : SlotMap} {id : UInt256} :
    solidityClearStorage? storageLayoutRaw s
      { base := "bids", steps := [.mindex (.int (Int.ofNat id.toNat)), .field "guy"] }
      addrSt =
        .ok (s.store (bidSlotOfWord id ⟨2⟩) (setAddressOffset0Word (s.load (bidSlotOfWord id ⟨2⟩)) ⟨0⟩)) := by
  simp only [addrSt, config, storageLayout, solidityStorageBackend, solidityClearStorage?, solidityLeafLoc?, EvalResult.ofOption]
  simp only [storageLayoutRaw, bidsBase_intOfNatWord]
  change (match storageLocStore s (addrLoc (bidBaseOfWord id + ⟨2⟩))
      (.address (AccountAddress.ofNat (⟨0⟩ : UInt256).toNat)) with
    | some a => EvalResult.ok a
    | none => EvalResult.error EvalError.storageError) = _
  rw [show bidSlotOfWord id ⟨2⟩ = bidBaseOfWord id + ⟨2⟩ by rfl]
  rw [show addrLoc (bidBaseOfWord id + ⟨2⟩) =
    addressOffset0Loc (bidBaseOfWord id + ⟨2⟩) by rfl]
  rw [storageLocStore_address_offset0 s (bidBaseOfWord id + ⟨2⟩) ⟨0⟩
    (by decide : (⟨0⟩ : UInt256).toNat < EVM.addressModulus)]

theorem clearStorage_bid_tic {s : SlotMap} {id : UInt256} :
    solidityClearStorage? storageLayoutRaw s
      { base := "bids", steps := [.mindex (.int (Int.ofNat id.toNat)), .field "tic"] }
      uint48St =
        .ok (s.store (bidSlotOfWord id ⟨2⟩) (setUint48Offset20Word (s.load (bidSlotOfWord id ⟨2⟩)) ⟨0⟩)) := by
  simp only [uint48St, config, storageLayout, solidityStorageBackend, solidityClearStorage?, solidityLeafLoc?, EvalResult.ofOption]
  simp only [storageLayoutRaw, bidsBase_intOfNatWord]
  change (match storageLocStore s (uint48Loc (bidBaseOfWord id + ⟨2⟩)
      ⟨20, by decide⟩ (by decide)) (.int (Int.ofNat (⟨0⟩ : UInt256).toNat)) with
    | some a => EvalResult.ok a
    | none => EvalResult.error EvalError.storageError) = _
  rw [show bidSlotOfWord id ⟨2⟩ = bidBaseOfWord id + ⟨2⟩ by rfl]
  rw [flipperStorageLocStore_uint48_offset20_map s (bidBaseOfWord id + ⟨2⟩) ⟨0⟩
    (by decide : (⟨0⟩ : UInt256).toNat < 2 ^ 48)]

theorem clearStorage_bid_end {s : SlotMap} {id : UInt256} :
    solidityClearStorage? storageLayoutRaw s
      { base := "bids", steps := [.mindex (.int (Int.ofNat id.toNat)), .field "end"] }
      uint48St =
        .ok (s.store (bidSlotOfWord id ⟨2⟩) (setUint48Offset26Word (s.load (bidSlotOfWord id ⟨2⟩)) ⟨0⟩)) := by
  simp only [uint48St, config, storageLayout, solidityStorageBackend, solidityClearStorage?, solidityLeafLoc?, EvalResult.ofOption]
  simp only [storageLayoutRaw, bidsBase_intOfNatWord]
  change (match storageLocStore s (uint48Loc (bidBaseOfWord id + ⟨2⟩)
      ⟨26, by decide⟩ (by decide)) (.int (Int.ofNat (⟨0⟩ : UInt256).toNat)) with
    | some a => EvalResult.ok a
    | none => EvalResult.error EvalError.storageError) = _
  rw [show bidSlotOfWord id ⟨2⟩ = bidBaseOfWord id + ⟨2⟩ by rfl]
  rw [flipperStorageLocStore_uint48_offset26_map s (bidBaseOfWord id + ⟨2⟩) ⟨0⟩
    (by decide : (⟨0⟩ : UInt256).toNat < 2 ^ 48)]

theorem clearStorage_bid_usr {s : SlotMap} {id : UInt256} :
    solidityClearStorage? storageLayoutRaw s
      { base := "bids", steps := [.mindex (.int (Int.ofNat id.toNat)), .field "usr"] }
      addrSt =
        .ok (s.store (bidSlotOfWord id ⟨3⟩) (setAddressOffset0Word (s.load (bidSlotOfWord id ⟨3⟩)) ⟨0⟩)) := by
  simp only [addrSt, config, storageLayout, solidityStorageBackend, solidityClearStorage?, solidityLeafLoc?, EvalResult.ofOption]
  simp only [storageLayoutRaw, bidsBase_intOfNatWord]
  change (match storageLocStore s (addrLoc (bidBaseOfWord id + ⟨3⟩))
      (.address (AccountAddress.ofNat (⟨0⟩ : UInt256).toNat)) with
    | some a => EvalResult.ok a
    | none => EvalResult.error EvalError.storageError) = _
  rw [show bidSlotOfWord id ⟨3⟩ = bidBaseOfWord id + ⟨3⟩ by rfl]
  rw [show addrLoc (bidBaseOfWord id + ⟨3⟩) =
    addressOffset0Loc (bidBaseOfWord id + ⟨3⟩) by rfl]
  rw [storageLocStore_address_offset0 s (bidBaseOfWord id + ⟨3⟩) ⟨0⟩
    (by decide : (⟨0⟩ : UInt256).toNat < EVM.addressModulus)]

theorem clearStorage_bid_gal {s : SlotMap} {id : UInt256} :
    solidityClearStorage? storageLayoutRaw s
      { base := "bids", steps := [.mindex (.int (Int.ofNat id.toNat)), .field "gal"] }
      addrSt =
        .ok (s.store (bidSlotOfWord id ⟨4⟩) (setAddressOffset0Word (s.load (bidSlotOfWord id ⟨4⟩)) ⟨0⟩)) := by
  simp only [addrSt, config, storageLayout, solidityStorageBackend, solidityClearStorage?, solidityLeafLoc?, EvalResult.ofOption]
  simp only [storageLayoutRaw, bidsBase_intOfNatWord]
  change (match storageLocStore s (addrLoc (bidBaseOfWord id + ⟨4⟩))
      (.address (AccountAddress.ofNat (⟨0⟩ : UInt256).toNat)) with
    | some a => EvalResult.ok a
    | none => EvalResult.error EvalError.storageError) = _
  rw [show bidSlotOfWord id ⟨4⟩ = bidBaseOfWord id + ⟨4⟩ by rfl]
  rw [show addrLoc (bidBaseOfWord id + ⟨4⟩) =
    addressOffset0Loc (bidBaseOfWord id + ⟨4⟩) by rfl]
  rw [storageLocStore_address_offset0 s (bidBaseOfWord id + ⟨4⟩) ⟨0⟩
    (by decide : (⟨0⟩ : UInt256).toNat < EVM.addressModulus)]

theorem clearStorage_bid_tab {s : SlotMap} {id : UInt256} :
    solidityClearStorage? storageLayoutRaw s
      { base := "bids", steps := [.mindex (.int (Int.ofNat id.toNat)), .field "tab"] }
      uint256St =
        .ok (s.store (bidSlotOfWord id ⟨5⟩) ⟨0⟩) := by
  simp only [uint256St, config, storageLayout, solidityStorageBackend, solidityClearStorage?, solidityLeafLoc?, EvalResult.ofOption]
  simp only [storageLayoutRaw, bidsBase_intOfNatWord]
  change (match storageLocStore s (wordLoc (bidBaseOfWord id + ⟨5⟩))
      (.int (Int.ofNat (⟨0⟩ : UInt256).toNat)) with
    | some a => EvalResult.ok a
    | none => EvalResult.error EvalError.storageError) = _
  rw [show bidSlotOfWord id ⟨5⟩ = bidBaseOfWord id + ⟨5⟩ by rfl]
  erw [storageLocStore_uint256 s]

theorem bid_slot2_delete_word {old : UInt256} :
    setUint48Offset26Word
        (setUint48Offset20Word (setAddressOffset0Word old ⟨0⟩) ⟨0⟩) ⟨0⟩ =
      ⟨0⟩ := by
  apply u256_inj
  have haddr :
      (setAddressOffset0Word old ⟨0⟩).toNat =
        (old.toNat / 2 ^ 160) * 2 ^ 160 := by
    simpa using setAddressOffset0Word_toNat old ⟨0⟩
      (by decide : (⟨0⟩ : UInt256).toNat < EVM.addressModulus)
  have htic :
      (setUint48Offset20Word (setAddressOffset0Word old ⟨0⟩) ⟨0⟩).toNat =
        (old.toNat / 2 ^ 208) * 2 ^ 208 := by
    rw [setUint48Offset20Word_toNat _ ⟨0⟩
      (by decide : (⟨0⟩ : UInt256).toNat < 2 ^ 48)]
    rw [haddr]
    have hmod : old.toNat / 2 ^ 160 * 2 ^ 160 % 2 ^ 160 = 0 := by
      rw [Nat.mul_comm]
      exact Nat.mul_mod_right (2 ^ 160) (old.toNat / 2 ^ 160)
    have hdiv :
        old.toNat / 2 ^ 160 * 2 ^ 160 / 2 ^ 208 = old.toNat / 2 ^ 208 := by
      rw [show 2 ^ 208 = 2 ^ 160 * 2 ^ 48 by norm_num [Nat.pow_add]]
      rw [show old.toNat / 2 ^ 160 * 2 ^ 160 / (2 ^ 160 * 2 ^ 48) =
          old.toNat / 2 ^ 160 / 2 ^ 48 by
        rw [Nat.mul_comm (old.toNat / 2 ^ 160) (2 ^ 160)]
        rw [Nat.mul_div_mul_left _ _ (by norm_num : 0 < 2 ^ 160)]]
      rw [Nat.div_div_eq_div_mul]
    rw [hmod, hdiv]
    norm_num
  rw [setUint48Offset26Word_toNat _ ⟨0⟩
    (by decide : (⟨0⟩ : UInt256).toNat < 2 ^ 48)]
  rw [htic]
  have hmod : old.toNat / 2 ^ 208 * 2 ^ 208 % 2 ^ 208 = 0 := by
    rw [Nat.mul_comm]
    exact Nat.mul_mod_right (2 ^ 208) (old.toNat / 2 ^ 208)
  rw [hmod]
  norm_num


theorem bidDeleteCollapsedAccountMap_eq_source (owner : AccountAddress)
    (σ : AccountMap) (id : UInt256) :
    bidDeleteCollapsedAccountMap owner σ id =
      bidDeleteSourceAccountMap owner σ id := by
  let base := bidBaseOfWord id
  let σ0 := sstoreAccountMap owner σ base ⟨0⟩
  let σ1 := sstoreAccountMap owner σ0 (base + ⟨1⟩) ⟨0⟩
  let slot2 := base + (⟨2⟩ : UInt256)
  let slot3 := base + (⟨3⟩ : UInt256)
  let slot4 := base + (⟨4⟩ : UInt256)
  let slot5 := base + (⟨5⟩ : UInt256)
  let σ2c := sstoreAccountMap owner σ1 slot2 ⟨0⟩
  let v1 := setAddressOffset0Word
    ((σ1.get? owner).option ⟨0⟩ (fun acc => acc.storage.getD slot2 ⟨0⟩)) ⟨0⟩
  let σ2s := sstoreAccountMap owner σ1 slot2 v1
  let v2 := setUint48Offset20Word
    ((σ2s.get? owner).option ⟨0⟩ (fun acc => acc.storage.getD slot2 ⟨0⟩)) ⟨0⟩
  let σ3s := sstoreAccountMap owner σ2s slot2 v2
  let v3 := setUint48Offset26Word
    ((σ3s.get? owner).option ⟨0⟩ (fun acc => acc.storage.getD slot2 ⟨0⟩)) ⟨0⟩
  let σ4s := sstoreAccountMap owner σ3s slot2 v3
  by_cases howner : ∃ acc, σ.get? owner = some acc
  · obtain ⟨acc, hacc⟩ := howner
    obtain ⟨_, hσ0⟩ := sstoreAccountMap_get?_owner_some_of_some σ owner base ⟨0⟩ hacc
    obtain ⟨_, hσ1⟩ :=
      sstoreAccountMap_get?_owner_some_of_some σ0 owner (base + ⟨1⟩) ⟨0⟩ hσ0
    have hload2 :
        ((σ2s.get? owner).option ⟨0⟩ (fun acc => acc.storage.getD slot2 ⟨0⟩)) =
          v1 := by
      exact sstoreAccountMap_storage_getD_self_zero_present σ1 owner slot2 v1 hσ1
    obtain ⟨_, hσ2s⟩ :=
      sstoreAccountMap_get?_owner_some_of_some σ1 owner slot2 v1 hσ1
    have hload3 :
        ((σ3s.get? owner).option ⟨0⟩ (fun acc => acc.storage.getD slot2 ⟨0⟩)) =
          setUint48Offset20Word v1 ⟨0⟩ := by
      have h := sstoreAccountMap_storage_getD_self_zero_present σ2s owner slot2 v2 hσ2s
      simpa [-Std.ExtTreeMap.get?_eq_getElem?, σ3s, v2, hload2] using h
    have hv3 : v3 = ⟨0⟩ := by
      simpa [-Std.ExtTreeMap.get?_eq_getElem?, v3, hload3, v1] using
        (bid_slot2_delete_word (old := ((σ1.get? owner).option ⟨0⟩
          (fun acc => acc.storage.getD slot2 ⟨0⟩))))
    have hslot2a : σ2c = sstoreAccountMap owner σ2s slot2 ⟨0⟩ := by
      simpa [σ2c, σ2s] using sstoreAccountMap_self_update σ1 owner slot2 v1 ⟨0⟩
    have hslot2 : σ2c = σ4s := by
      have h2 := sstoreAccountMap_self_update σ2s owner slot2 v2 ⟨0⟩
      have htrans := hslot2a.trans h2
      simpa [σ4s, σ3s, hv3] using htrans
    let σ3c := sstoreAccountMap owner σ2c slot3
      (setAddressOffset0Word
        ((σ2c.get? owner).option ⟨0⟩ (fun acc => acc.storage.getD slot3 ⟨0⟩)) ⟨0⟩)
    let σ5s := sstoreAccountMap owner σ4s slot3
      (setAddressOffset0Word
        ((σ4s.get? owner).option ⟨0⟩ (fun acc => acc.storage.getD slot3 ⟨0⟩)) ⟨0⟩)
    have hval3 :
        setAddressOffset0Word
          ((σ4s.get? owner).option ⟨0⟩ (fun acc => acc.storage.getD slot3 ⟨0⟩)) ⟨0⟩ =
        setAddressOffset0Word
          ((σ2c.get? owner).option ⟨0⟩ (fun acc => acc.storage.getD slot3 ⟨0⟩)) ⟨0⟩ := by
      rw [← hslot2]
    have hslot3 : σ3c = σ5s := by
      simp [σ3c, σ5s, ← hslot2, hval3]
    let σ4c := sstoreAccountMap owner σ3c slot4
      (setAddressOffset0Word
        ((σ3c.get? owner).option ⟨0⟩ (fun acc => acc.storage.getD slot4 ⟨0⟩)) ⟨0⟩)
    let σ6s := sstoreAccountMap owner σ5s slot4
      (setAddressOffset0Word
        ((σ5s.get? owner).option ⟨0⟩ (fun acc => acc.storage.getD slot4 ⟨0⟩)) ⟨0⟩)
    have hval4 :
        setAddressOffset0Word
          ((σ5s.get? owner).option ⟨0⟩ (fun acc => acc.storage.getD slot4 ⟨0⟩)) ⟨0⟩ =
        setAddressOffset0Word
          ((σ3c.get? owner).option ⟨0⟩ (fun acc => acc.storage.getD slot4 ⟨0⟩)) ⟨0⟩ := by
      rw [← hslot3]
    have hslot4 : σ4c = σ6s := by
      simp [σ4c, σ6s, ← hslot3, hval4]
    have hslot5 := congrArg (fun m => sstoreAccountMap owner m slot5 ⟨0⟩) hslot4
    simpa [-Std.ExtTreeMap.get?_eq_getElem?, bidDeleteCollapsedAccountMap, bidDeleteSourceAccountMap, base, σ0, σ1, slot2,
      slot3, slot4, slot5, σ2c, σ3c, σ4c, σ2s, σ3s, σ4s, σ5s, σ6s, v1, v2, v3, hv3]
      using hslot5
  · have hmissing : σ.get? owner = none := by
      cases h : σ.get? owner with
      | none => rfl
      | some acc => exact False.elim (howner ⟨acc, h⟩)
    simp [-Std.ExtTreeMap.get?_eq_getElem?, bidDeleteCollapsedAccountMap, bidDeleteSourceAccountMap, sstoreAccountMap_absent_same,
      hmissing]

theorem bidDeletedEVM_accountMap (evm : EVM.State) (id : UInt256) :
    (bidDeletedEVM evm id).accountMap =
      bidDeleteSourceAccountMap evm.executionEnv.codeOwner evm.accountMap id := by
  simp [bidDeletedEVM, bidDeleteSourceAccountMap, storageStore_accountMap,
    storageStore_executionEnv, Stele.EVM.storageLoad, State.lookupAccount, Account.lookupStorage]

theorem bidDeleteCollapsedAccountMap_eq_bidDeletedEVM
    (evm : EVM.State) (id : UInt256) :
    bidDeleteCollapsedAccountMap evm.executionEnv.codeOwner evm.accountMap id =
      (bidDeletedEVM evm id).accountMap := by
  rw [bidDeletedEVM_accountMap]
  exact bidDeleteCollapsedAccountMap_eq_source evm.executionEnv.codeOwner evm.accountMap id

theorem solidityClearStorage_bid_bid {s : SlotMap} {id : UInt256} :
    solidityClearStorage? config.storageBackend.locate? s
      { base := "bids", steps := [.mindex (.int (Int.ofNat id.toNat)), .field "bid"] }
      uint256St =
        .ok (s.store (bidBaseOfWord id) ⟨0⟩) := by
  exact clearStorage_bid_bid (s := s) (id := id)

theorem solidityClearStorage_bid_lot {s : SlotMap} {id : UInt256} :
    solidityClearStorage? config.storageBackend.locate? s
      { base := "bids", steps := [.mindex (.int (Int.ofNat id.toNat)), .field "lot"] }
      uint256St =
        .ok (s.store (bidSlotOfWord id ⟨1⟩) ⟨0⟩) := by
  exact clearStorage_bid_lot (s := s) (id := id)

theorem solidityClearStorage_bid_guy {s : SlotMap} {id : UInt256} :
    solidityClearStorage? config.storageBackend.locate? s
      { base := "bids", steps := [.mindex (.int (Int.ofNat id.toNat)), .field "guy"] }
      addrSt =
        .ok (s.store (bidSlotOfWord id ⟨2⟩) (setAddressOffset0Word (s.load (bidSlotOfWord id ⟨2⟩)) ⟨0⟩)) := by
  exact clearStorage_bid_guy (s := s) (id := id)

theorem solidityClearStorage_bid_tic {s : SlotMap} {id : UInt256} :
    solidityClearStorage? config.storageBackend.locate? s
      { base := "bids", steps := [.mindex (.int (Int.ofNat id.toNat)), .field "tic"] }
      uint48St =
        .ok (s.store (bidSlotOfWord id ⟨2⟩) (setUint48Offset20Word (s.load (bidSlotOfWord id ⟨2⟩)) ⟨0⟩)) := by
  exact clearStorage_bid_tic (s := s) (id := id)

theorem solidityClearStorage_bid_end {s : SlotMap} {id : UInt256} :
    solidityClearStorage? config.storageBackend.locate? s
      { base := "bids", steps := [.mindex (.int (Int.ofNat id.toNat)), .field "end"] }
      uint48St =
        .ok (s.store (bidSlotOfWord id ⟨2⟩) (setUint48Offset26Word (s.load (bidSlotOfWord id ⟨2⟩)) ⟨0⟩)) := by
  exact clearStorage_bid_end (s := s) (id := id)

theorem solidityClearStorage_bid_usr {s : SlotMap} {id : UInt256} :
    solidityClearStorage? config.storageBackend.locate? s
      { base := "bids", steps := [.mindex (.int (Int.ofNat id.toNat)), .field "usr"] }
      addrSt =
        .ok (s.store (bidSlotOfWord id ⟨3⟩) (setAddressOffset0Word (s.load (bidSlotOfWord id ⟨3⟩)) ⟨0⟩)) := by
  exact clearStorage_bid_usr (s := s) (id := id)

theorem solidityClearStorage_bid_gal {s : SlotMap} {id : UInt256} :
    solidityClearStorage? config.storageBackend.locate? s
      { base := "bids", steps := [.mindex (.int (Int.ofNat id.toNat)), .field "gal"] }
      addrSt =
        .ok (s.store (bidSlotOfWord id ⟨4⟩) (setAddressOffset0Word (s.load (bidSlotOfWord id ⟨4⟩)) ⟨0⟩)) := by
  exact clearStorage_bid_gal (s := s) (id := id)

theorem solidityClearStorage_bid_tab {s : SlotMap} {id : UInt256} :
    solidityClearStorage? config.storageBackend.locate? s
      { base := "bids", steps := [.mindex (.int (Int.ofNat id.toNat)), .field "tab"] }
      uint256St =
        .ok (s.store (bidSlotOfWord id ⟨5⟩) ⟨0⟩) := by
  exact clearStorage_bid_tab (s := s) (id := id)

theorem clearStorage_bid_struct {evm : EVM.State} {id : UInt256} :
    (solidityClearStorage? storageLayoutRaw (Stele.EVM.storage evm) (bidEvaledBaseRefOfWord id)
        BidStructTy).bind (fun s' => .ok (Stele.EVM.setStorage evm s')) =
      .ok (bidDeletedEVM evm id) := by
  rw [Stele.solidityClearStorage?.eq_def]
  simp only [BidStructTy]
  change (solidityClearFields? storageLayoutRaw (Stele.EVM.storage evm)
      { base := "bids", steps := [.mindex (.int (Int.ofNat id.toNat))] }
      [("bid", uint256St), ("lot", uint256St), ("guy", addrSt), ("tic", uint48St),
        ("end", uint48St), ("usr", addrSt), ("gal", addrSt), ("tab", uint256St)]).bind
        (fun s' => .ok (Stele.EVM.setStorage evm s')) =
    .ok (bidDeletedEVM evm id)
  rw [solidityClearFields?]
  simp only [List.singleton_append]
  rw [clearStorage_bid_bid]
  simp only [EvalResult.bind, bind]
  rw [solidityClearFields?]
  simp only [List.singleton_append]
  rw [clearStorage_bid_lot]
  simp only [EvalResult.bind, bind]
  rw [solidityClearFields?]
  simp only [List.singleton_append]
  rw [clearStorage_bid_guy]
  simp only [EvalResult.bind, bind]
  rw [solidityClearFields?]
  simp only [List.singleton_append]
  rw [clearStorage_bid_tic]
  simp only [EvalResult.bind, bind]
  rw [solidityClearFields?]
  simp only [List.singleton_append]
  rw [clearStorage_bid_end]
  simp only [EvalResult.bind, bind]
  rw [solidityClearFields?]
  simp only [List.singleton_append]
  rw [clearStorage_bid_usr]
  simp only [EvalResult.bind, bind]
  rw [solidityClearFields?]
  simp only [List.singleton_append]
  rw [clearStorage_bid_gal]
  simp only [EvalResult.bind, bind]
  rw [solidityClearFields?]
  simp only [List.singleton_append]
  rw [clearStorage_bid_tab]
  simp only [EvalResult.bind, bind]
  simp only [solidityClearFields?, EvalResult.bind, bind]
  have hrel := ((((((((StorageRel.refl evm).store (bidBaseOfWord id) (fun _ => ⟨0⟩)).store
    (bidSlotOfWord id ⟨1⟩) (fun _ => ⟨0⟩)).store
    (bidSlotOfWord id ⟨2⟩) (fun w => setAddressOffset0Word w ⟨0⟩)).store
    (bidSlotOfWord id ⟨2⟩) (fun w => setUint48Offset20Word w ⟨0⟩)).store
    (bidSlotOfWord id ⟨2⟩) (fun w => setUint48Offset26Word w ⟨0⟩)).store
    (bidSlotOfWord id ⟨3⟩) (fun w => setAddressOffset0Word w ⟨0⟩)).store
    (bidSlotOfWord id ⟨4⟩) (fun w => setAddressOffset0Word w ⟨0⟩)).store
    (bidSlotOfWord id ⟨5⟩) (fun _ => ⟨0⟩)
  simp only at hrel
  rw [hrel.1]

theorem deleteStorage_bidRef_of_get_id {evm : EVM.State} {locals : Store} {id : UInt256}
    (hid : locals.get? "id" = some (.int (Int.ofNat id.toNat)))
    (hbids : locals.get? "bids" = none) :
    deleteStorage? config { contract := contract, locals := locals } evm (bidRef (.var "id")) =
      .ok (bidDeletedEVM evm id) := by
  rw [deleteStorage?]
  simp only [EvalResult.bind, bind]
  rw [resolveStorageRef_bidRef_of_get_id (evm := evm) (locals := locals) (id := id)
    hid hbids]
  exact clearStorage_bid_struct (evm := evm) (id := id)

end Benchmarks.Dss.Flipper
