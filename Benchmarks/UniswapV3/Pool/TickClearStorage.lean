import Benchmarks.UniswapV3.Pool.TickClearFields

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
namespace Benchmarks.UniswapV3.Pool
set_option maxRecDepth 1000

theorem tickClearStorage (s : SlotMap) (tick : Int) :
    solidityClearStorage? storageBackend.locate? s
      (tickReference tick) tickStorageType = .ok (tickClearSlots s tick) := by
  let s1 := s.store (tickClearBase tick) ⟨0⟩
  let s2 := s1.store (tickFieldSlot tick 1) ⟨0⟩
  let s3 := s2.store (tickFieldSlot tick 2) ⟨0⟩
  have h0 : storageLocStore s (tickClearGrossLoc tick) (.int 0) =
      some (clearPackedPrefix s (tickClearBase tick) 128) :=
    storageLocStore_clearLow s (tickClearGrossLoc tick) rfl rfl
  have h1 : storageLocStore (clearPackedPrefix s (tickClearBase tick) 128)
      (tickClearNetLoc tick) (.int 0) = some s1 := by
    have h := storageLocStore_clearMore s (tickClearNetLoc tick) rfl
    change storageLocStore (clearPackedPrefix s (tickClearBase tick) 128)
      (tickClearNetLoc tick) (.int 0) = some (clearPackedPrefix s (tickClearBase tick) 256) at h
    rw [h, clearPackedPrefix_full]
  have h2 : storageLocStore s1 (tickClearFee0Loc tick) (.int 0) = some s2 := by
    have h := storageLocStore_clearLow s1 (tickClearFee0Loc tick) rfl rfl
    change storageLocStore s1 (tickClearFee0Loc tick) (.int 0) =
      some (clearPackedPrefix s1 (tickFieldSlot tick 1) 256) at h
    rw [h, clearPackedPrefix_full]
  have h3 : storageLocStore s2 (tickClearFee1Loc tick) (.int 0) = some s3 := by
    have h := storageLocStore_clearLow s2 (tickClearFee1Loc tick) rfl rfl
    change storageLocStore s2 (tickClearFee1Loc tick) (.int 0) =
      some (clearPackedPrefix s2 (tickFieldSlot tick 2) 256) at h
    rw [h, clearPackedPrefix_full]
  have h4 : storageLocStore s3 (tickClearCumulativeLoc tick) (.int 0) =
      some (clearPackedPrefix s3 (tickFieldSlot tick 3) 56) :=
    storageLocStore_clearLow s3 (tickClearCumulativeLoc tick) rfl rfl
  have h5 : storageLocStore (clearPackedPrefix s3 (tickFieldSlot tick 3) 56)
      (tickClearSecondsPerLiquidityLoc tick) (.int 0) =
      some (clearPackedPrefix s3 (tickFieldSlot tick 3) 216) :=
    storageLocStore_clearMore s3 (tickClearSecondsPerLiquidityLoc tick) rfl
  have h6 : storageLocStore (clearPackedPrefix s3 (tickFieldSlot tick 3) 216)
      (tickClearSecondsLoc tick) (.int 0) =
      some (clearPackedPrefix s3 (tickFieldSlot tick 3) 248) :=
    storageLocStore_clearMore s3 (tickClearSecondsLoc tick) rfl
  have h7 : storageLocStore (clearPackedPrefix s3 (tickFieldSlot tick 3) 248)
      (tickClearInitializedLoc tick) (.int 0) = some (tickClearSlots s tick) := by
    have h := storageLocStore_clearMore s3 (tickClearInitializedLoc tick) rfl
    change storageLocStore (clearPackedPrefix s3 (tickFieldSlot tick 3) 248)
      (tickClearInitializedLoc tick) (.int 0) =
      some (clearPackedPrefix s3 (tickFieldSlot tick 3) 256) at h
    rw [h, clearPackedPrefix_full]
    rfl
  exact tickClearFields tick s _ s1 s2 s3 _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7

end Benchmarks.UniswapV3.Pool
