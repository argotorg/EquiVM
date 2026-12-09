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
    (hwrite : cfg.storageBackend.write er ty value evm.storage = .ok s')
    (hlift : evm.setStorage s' = evm') :
    assignStorageRef? cfg frame evm .storage ref value = .ok (frame, evm') := by
  subst hlift
  simp only [assignStorageRef?, resolveStorageRef?_ok hbase her hty,
    hwrite, bind, pure, EvalResult.bind]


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

def storeAddressSlot (s : SlotMap) (slot value : UInt256) : SlotMap :=
  s.store slot (setAddressOffset0Word (s.load slot) value)

def storeMarketParamsSlot (s : SlotMap) (id : UInt256) (p : MarketParamsWords) : SlotMap :=
  let s1 := storeAddressSlot s (marketParamsFieldSlot id 0) p.loanToken
  let s2 := storeAddressSlot s1 (marketParamsFieldSlot id 1) p.collateralToken
  let s3 := storeAddressSlot s2 (marketParamsFieldSlot id 2) p.oracle
  let s4 := storeAddressSlot s3 (marketParamsFieldSlot id 3) p.irm
  s4.store (marketParamsFieldSlot id 4) p.lltv

def storeMarketParams (evm : EVM.State) (id : UInt256) (p : MarketParamsWords) : EVM.State :=
  evm.setStorage (storeMarketParamsSlot evm.storage id p)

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
    (writeMarketParams _ id p hc) rfl
  simp only [valueToKey?, word_toBytesBE_length_32,
    if_pos (by decide : (32 : Nat) = 31 + 1), ↓reduceIte, pure]

theorem storeMarketParams_executionEnv (evm : EVM.State) (id : UInt256) (p : MarketParamsWords) :
    (storeMarketParams evm id p).executionEnv = evm.executionEnv := by
  exact setStorage_executionEnv _ _

end Benchmarks.Morpho.MorphoBlue
