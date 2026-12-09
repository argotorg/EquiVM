import Benchmarks.UniswapV3.Pool.PackedPrefix
import Benchmarks.UniswapV3.Pool.OracleObservationStorage

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
namespace Benchmarks.UniswapV3.Pool
set_option maxRecDepth 10000

def oracleInitializeWord (time : UInt256) : UInt256 := UInt256.ofNat (time.toNat + 2 ^ 248)

def oracleInitializeSlots (s : SlotMap) (time : UInt256) : SlotMap :=
  s.store ⟨8⟩ (oracleInitializeWord time)

def oracleInitializeState (evm : EVM.State) (time : UInt256) : EVM.State :=
  evm.setStorage (oracleInitializeSlots evm.storage time)

def oracleInitializeValue (time : UInt256) : Value :=
  .struct "Observation" [("blockTimestamp", .int (Int.ofNat time.toNat)),
    ("tickCumulative", .int 0), ("secondsPerLiquidityCumulativeX128", .int 0),
    ("initialized", .bool true)]

def oracleInitializeTimeLoc : StorageLoc :=
  {slot := ⟨8⟩, offset := 0, size := 4, type := .int (.uint ⟨32, by decide⟩), hbound := by decide}

def oracleInitializeTickLoc : StorageLoc :=
  {slot := ⟨8⟩, offset := 4, size := 7, type := .int (.sint ⟨56, by decide⟩), hbound := by decide}

def oracleInitializeSecondsLoc : StorageLoc :=
  {slot := ⟨8⟩, offset := 11, size := 20, type := .int (.uint ⟨160, by decide⟩), hbound := by decide}

def oracleInitializeFlagLoc : StorageLoc :=
  {slot := ⟨8⟩, offset := 31, size := 1, type := .bool, hbound := by decide}

theorem oracleInitializeWord_toNat (time : UInt256) (ht : time.toNat < 2 ^ 32) :
    (oracleInitializeWord time).toNat = time.toNat + 2 ^ 248 := by
  apply UInt256.toNat_ofNat_of_lt
  change _ < 2 ^ 256
  omega

theorem oracleInitializeFields (s s0 s1 s2 s3 : SlotMap) (time : UInt256)
    (h0 : storageLocStore s oracleInitializeTimeLoc (.int (Int.ofNat time.toNat)) = some s0)
    (h1 : storageLocStore s0 oracleInitializeTickLoc (.int 0) = some s1)
    (h2 : storageLocStore s1 oracleInitializeSecondsLoc (.int 0) = some s2)
    (h3 : storageLocStore s2 oracleInitializeFlagLoc (.bool true) = some s3) :
    solidityWriteStorage? storageBackend.locate? s
      ⟨"observations", [.aindex (.int 0)]⟩ observationStorageType (oracleInitializeValue time) =
      .ok s3 := by
  have hl0 : storageBackend.locate?
      ⟨"observations", [.aindex (.int 0), .field "blockTimestamp"]⟩ =
      some (.leaf oracleInitializeTimeLoc) := rfl
  have hl1 : storageBackend.locate?
      ⟨"observations", [.aindex (.int 0), .field "tickCumulative"]⟩ =
      some (.leaf oracleInitializeTickLoc) := rfl
  have hl2 : storageBackend.locate?
      ⟨"observations", [.aindex (.int 0), .field "secondsPerLiquidityCumulativeX128"]⟩ =
      some (.leaf oracleInitializeSecondsLoc) := rfl
  have hl3 : storageBackend.locate?
      ⟨"observations", [.aindex (.int 0), .field "initialized"]⟩ =
      some (.leaf oracleInitializeFlagLoc) := rfl
  simp only [observationStorageType, oracleInitializeValue, solidityWriteStorage?,
    solidityWriteFields?, ↓reduceIte, List.cons_append, List.nil_append,
    solidityLeafLoc?_of_leaf hl0, solidityLeafLoc?_of_leaf hl1,
    solidityLeafLoc?_of_leaf hl2, solidityLeafLoc?_of_leaf hl3,
    h0, h1, h2, h3, EvalResult.ofOption, bind, EvalResult.bind]

theorem oracleInitializeWrite (s : SlotMap) (time : UInt256) (ht : time.toNat < 2 ^ 32) :
    solidityWriteStorage? storageBackend.locate? s
      ⟨"observations", [.aindex (.int 0)]⟩ observationStorageType (oracleInitializeValue time) =
      .ok (oracleInitializeSlots s time) := by
  let old := s.load ⟨8⟩
  have ht88 : time.toNat < 2 ^ 88 := lt_of_lt_of_le ht (by decide)
  have ht248 : time.toNat < 2 ^ 248 := lt_of_lt_of_le ht (by decide)
  have h0 : storageLocStore s oracleInitializeTimeLoc (.int (Int.ofNat time.toNat)) =
      some (s.store ⟨8⟩ (packedPrefixWord old time 32)) := by
    apply storageLocStore_packed_of_toNat s _ _ time _
      (by simp only [valueToWord, wordOfInt_ofNat_toNat, pure]) rfl
    rw [packedPrefixWord_toNat old time 32 (by decide) ht]
    change _ = old.toNat % 1 + 1 * (time.toNat % 2 ^ 32) + 2 ^ 32 * (old.toNat / 2 ^ 32)
    rw [Nat.mod_one, Nat.mod_eq_of_lt ht]
    omega
  have h1 : storageLocStore (s.store ⟨8⟩ (packedPrefixWord old time 32))
      oracleInitializeTickLoc (.int 0) = some (s.store ⟨8⟩ (packedPrefixWord old time 88)) := by
    have h := storageLocStore_extendPrefix s oracleInitializeTickLoc (.int 0) ⟨0⟩ time time
      rfl rfl (by change _ < 2 ^ 32; exact ht) (by change _ = _ + 2 ^ 32 * 0; omega)
    exact h
  have h2 : storageLocStore (s.store ⟨8⟩ (packedPrefixWord old time 88))
      oracleInitializeSecondsLoc (.int 0) =
      some (s.store ⟨8⟩ (packedPrefixWord old time 248)) := by
    have h := storageLocStore_extendPrefix s oracleInitializeSecondsLoc (.int 0) ⟨0⟩ time time
      rfl rfl (by change _ < 2 ^ 88; exact ht88) (by change _ = _ + 2 ^ 88 * 0; omega)
    exact h
  have h3 : storageLocStore (s.store ⟨8⟩ (packedPrefixWord old time 248))
      oracleInitializeFlagLoc (.bool true) = some (oracleInitializeSlots s time) := by
    have hs := storageLocStore_packed_of_toNat
      (s.store ⟨8⟩ (packedPrefixWord old time 248)) oracleInitializeFlagLoc (.bool true)
      ⟨1⟩ (oracleInitializeWord time) rfl rfl (by
        rw [oracleInitializeWord_toNat time ht]
        change _ = ((s.store ⟨8⟩ (packedPrefixWord old time 248)).load ⟨8⟩).toNat
            % 2 ^ 248 + 2 ^ 248 * 1 +
          2 ^ 256 * (((s.store ⟨8⟩ (packedPrefixWord old time 248)).load ⟨8⟩).toNat
            / 2 ^ 256)
        rw [SlotMap.load_store_self, packedPrefixWord_mod old time 248 (by decide) ht248]
        have hbound : (packedPrefixWord old time 248).toNat < 2 ^ 256 :=
          (packedPrefixWord old time 248).val.isLt
        rw [Nat.div_eq_of_lt hbound]
        omega)
    rw [hs]
    exact congrArg some (SlotMap.store_store_self s ⟨8⟩ _ _)
  exact oracleInitializeFields s _ _ _ _ time h0 h1 h2 h3

end Benchmarks.UniswapV3.Pool
