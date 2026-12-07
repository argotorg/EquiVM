import Benchmarks.Morpho.MorphoBlue.MarketParamsCommon
import Benchmarks.Morpho.MorphoBlue.Storage

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
namespace Benchmarks.Morpho.MorphoBlue
set_option maxRecDepth 1000

-- LIBRARY CANDIDATE: assignment through a resolved storage backend, including structs.
theorem assignStorageRef_backend {cfg : Config} {frame : Frame} {evm evm' : EVM.State}
    {s' : SlotMap}
    {ref : StorageRef} {er : EvaledStorageRef} {ty : StorageType} {value : Value}
    (hbase : frame.locals.get? ref.base = none)
    (her : evalStorageRef cfg frame evm ref = .ok er)
    (hty : storageTypeAt? frame.contract.storage er = some ty)
    (hwrite : cfg.storageBackend.write er ty value (Stele.EVM.storage evm) = .ok s')
    (hlift : Stele.EVM.setStorage evm s' = evm') :
    assignStorageRef? cfg frame evm .storage ref value = .ok (frame, evm') := by
  subst hlift
  simp only [assignStorageRef?, resolveStorageRef?_ok hbase her hty,
    hwrite, bind, pure, EvalResult.bind]

-- LIBRARY CANDIDATE: a named struct write threads the state in field order.
theorem solidityWriteFields_cons {layout : StorageLayout} {s s' s'' : SlotMap}
    {er : EvaledStorageRef} {name : Ident} {ty : StorageType} {value : Value}
    {types : List (Ident × StorageType)} {values : List (Ident × Value)}
    (hhead : solidityWriteStorage? layout s
      { er with steps := er.steps ++ [.field name] } ty value = .ok s')
    (htail : solidityWriteFields? layout s' er types values = .ok s'') :
    solidityWriteFields? layout s er ((name, ty) :: types) ((name, value) :: values) =
      .ok s'' := by
  simp only [solidityWriteFields?, if_pos rfl, ↓reduceIte, hhead, bind, EvalResult.bind, htail]

def marketParamsStorageType : StorageType := .struct "MarketParams"
  [("loanToken", .elem .address), ("collateralToken", .elem .address),
   ("oracle", .elem .address), ("irm", .elem .address),
   ("lltv", .elem (.int (.uint ⟨256, by decide⟩)))]

def MarketParamsWords.structValue (p : MarketParamsWords) : Value := .struct "MarketParams"
  [("loanToken", .address (AccountAddress.ofNat p.loanToken.toNat)),
   ("collateralToken", .address (AccountAddress.ofNat p.collateralToken.toNat)),
   ("oracle", .address (AccountAddress.ofNat p.oracle.toNat)),
   ("irm", .address (AccountAddress.ofNat p.irm.toNat)),
   ("lltv", .int (Int.ofNat p.lltv.toNat))]

def marketParamsStructExpr (e : Expr) : Expr := .structLit "MarketParams"
  [("loanToken", .tupleGet e 0), ("collateralToken", .tupleGet e 1),
   ("oracle", .tupleGet e 2), ("irm", .tupleGet e 3), ("lltv", .tupleGet e 4)]

theorem evalMarketParamsStruct {cfg : Config} {frame : Frame} {evm : EVM.State}
    {e : Expr} (p : MarketParamsWords) (he : evalExpr? cfg frame evm e = .ok p.value) :
    evalExpr? cfg frame evm (marketParamsStructExpr e) = .ok p.structValue := by
  simp only [marketParamsStructExpr, evalExpr?, evalStructFields?, he,
    MarketParamsWords.value, tupleGetValue?, bind, pure, EvalResult.bind, EvalResult.ofOption]
  rfl

def storeAddressWord (evm : EVM.State) (slot value : UInt256) : EVM.State :=
  Stele.EVM.storageStore evm evm.executionEnv.codeOwner slot
    (setAddressOffset0Word (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner slot) value)

def storeMarketParams (evm : EVM.State) (id : UInt256) (p : MarketParamsWords) : EVM.State :=
  let s1 := storeAddressWord evm (marketParamsFieldSlot id 0) p.loanToken
  let s2 := storeAddressWord s1 (marketParamsFieldSlot id 1) p.collateralToken
  let s3 := storeAddressWord s2 (marketParamsFieldSlot id 2) p.oracle
  let s4 := storeAddressWord s3 (marketParamsFieldSlot id 3) p.irm
  Stele.EVM.storageStore s4 s4.executionEnv.codeOwner (marketParamsFieldSlot id 4) p.lltv

def storeAddressSlot (s : SlotMap) (slot value : UInt256) : SlotMap :=
  s.store slot (setAddressOffset0Word (s.load slot) value)

def storeMarketParamsSlot (s : SlotMap) (id : UInt256) (p : MarketParamsWords) : SlotMap :=
  let s1 := storeAddressSlot s (marketParamsFieldSlot id 0) p.loanToken
  let s2 := storeAddressSlot s1 (marketParamsFieldSlot id 1) p.collateralToken
  let s3 := storeAddressSlot s2 (marketParamsFieldSlot id 2) p.oracle
  let s4 := storeAddressSlot s3 (marketParamsFieldSlot id 3) p.irm
  s4.store (marketParamsFieldSlot id 4) p.lltv

-- LIBRARY CANDIDATE: reading the executing account's storage after replacing it.
theorem storageLoad_setStorage_own {evm : EVM.State}
    (hex : evm.accountMap.get? evm.executionEnv.codeOwner ≠ none) (s : SlotMap) (key : UInt256) :
    Stele.EVM.storageLoad (Stele.EVM.setStorage evm s) evm.executionEnv.codeOwner key =
      s.load key := by
  have h := Stele.EVM.storage_load (Stele.EVM.setStorage evm s) key
  rw [setStorage_executionEnv, storage_setStorage hex s] at h
  exact h.symm

theorem setStorage_storeAddressSlot (evm : EVM.State) (s : SlotMap) (slot value : UInt256) :
    Stele.EVM.setStorage evm (storeAddressSlot s slot value) =
      storeAddressWord (Stele.EVM.setStorage evm s) slot value := by
  cases hacc : evm.accountMap.get? evm.executionEnv.codeOwner with
  | none =>
      rw [setStorage_of_get?_none hacc, setStorage_of_get?_none hacc, storeAddressWord,
        storageStore_absent evm _ hacc]
  | some acc =>
      have hex : evm.accountMap.get? evm.executionEnv.codeOwner ≠ none := by
        rw [hacc]; exact Option.some_ne_none _
      rw [storeAddressSlot, setStorage_slotStore, storeAddressWord, setStorage_executionEnv,
        storageLoad_setStorage_own hex]

theorem storeAddressWord_executionEnv (evm : EVM.State) (slot value : UInt256) :
    (storeAddressWord evm slot value).executionEnv = evm.executionEnv := by
  simp only [storeAddressWord, storageStore_executionEnv]

theorem setStorage_storeMarketParamsSlot (evm : EVM.State) (id : UInt256)
    (p : MarketParamsWords) :
    Stele.EVM.setStorage evm (storeMarketParamsSlot (Stele.EVM.storage evm) id p) =
      storeMarketParams evm id p := by
  simp only [storeMarketParamsSlot, storeMarketParams, setStorage_slotStore,
    setStorage_storeAddressSlot, setStorage_storage, storeAddressWord_executionEnv]

theorem writeMarketParamsAddress (s : SlotMap) (id value : UInt256) (i : Fin 4)
    (hc : value.toNat < EVM.addressModulus) :
    solidityWriteStorage? Syntax.modelLayout s
      ⟨"idToMarketParams", [.mindex (.fixedBytes ⟨31, by decide⟩ (EVM.Word.toBytesBE id)),
        .field (marketParamsAddressField i)]⟩ (.elem .address)
      (.address (AccountAddress.ofNat value.toNat)) =
        .ok (storeAddressSlot s (marketParamsFieldSlot id i) value) := by
  exact solidityStorageBackend_write_elem _ _ _ _ _ _ _
    (morphoLayout_marketParamsAddress id i) (storageLocStore_address_offset0 s _ value hc)

theorem writeMarketParams (s : SlotMap) (id : UInt256) (p : MarketParamsWords)
    (hc : p.Canonical) :
    config.storageBackend.write
      ⟨"idToMarketParams", [.mindex (.fixedBytes ⟨31, by decide⟩ (EVM.Word.toBytesBE id))]⟩
      marketParamsStorageType p.structValue s = .ok (storeMarketParamsSlot s id p) := by
  change solidityWriteStorage? Syntax.modelLayout s _ _ _ = _
  rw [marketParamsStorageType, MarketParamsWords.structValue, solidityWriteStorage?]
  simp only [↓reduceIte]
  apply solidityWriteFields_cons (writeMarketParamsAddress _ id p.loanToken ⟨0, by decide⟩ hc.1)
  apply solidityWriteFields_cons (writeMarketParamsAddress _ id p.collateralToken ⟨1, by decide⟩ hc.2.1)
  apply solidityWriteFields_cons (writeMarketParamsAddress _ id p.oracle ⟨2, by decide⟩ hc.2.2.1)
  apply solidityWriteFields_cons (writeMarketParamsAddress _ id p.irm ⟨3, by decide⟩ hc.2.2.2)
  apply solidityWriteFields_cons
    (solidityStorageBackend_write_elem _ _ _ _ _ _ _ (morphoLayout_marketParamsLltv id)
      (storageLocStore_uint256 _ _ p.lltv))
  simp only [solidityWriteFields?]
  rfl

theorem assignMarketParams (evm : EVM.State) (locals imms : Store) (key : Expr)
    (id : UInt256) (p : MarketParamsWords) (hc : p.Canonical)
    (hbase : locals.get? "idToMarketParams" = none)
    (hkey : evalExpr? config { contract := contract, locals := locals, immutables := imms }
      evm key = .ok (.fixedBytes ⟨31, by decide⟩ (EVM.Word.toBytesBE id))) :
    assignStorageRef? config { contract := contract, locals := locals, immutables := imms }
      evm .storage ⟨"idToMarketParams", [.mindex key]⟩ p.structValue =
      .ok ({ contract := contract, locals := locals, immutables := imms },
        storeMarketParams evm id p) := by
  apply assignStorageRef_backend hbase (evalStorageRef_mindex hkey ?_) rfl
    (writeMarketParams _ id p hc) (setStorage_storeMarketParamsSlot evm id p)
  simp only [valueToKey?, word_toBytesBE_length_32,
    if_pos (by decide : (32 : Nat) = 31 + 1), ↓reduceIte, pure]

theorem storeMarketParams_executionEnv (evm : EVM.State) (id : UInt256) (p : MarketParamsWords) :
    (storeMarketParams evm id p).executionEnv = evm.executionEnv := by
  simp only [storeMarketParams, storeAddressWord, storageStore_executionEnv]

end Benchmarks.Morpho.MorphoBlue
