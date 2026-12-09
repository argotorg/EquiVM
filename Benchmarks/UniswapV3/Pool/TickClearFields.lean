import Benchmarks.UniswapV3.Pool.PackedClear
import Benchmarks.UniswapV3.Pool.TickReferences
import Reasoning.ExternalCall

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
namespace Benchmarks.UniswapV3.Pool
set_option maxRecDepth 1000

def tickClearBase (tick : Int) : UInt256 := solcMappingSlot ⟨5⟩ (EVM.wordOfInt tick)

def tickClearGrossLoc (tick : Int) : StorageLoc :=
  {slot := tickClearBase tick, offset := 0, size := 16, hbound := by decide,
    type := .int (.uint ⟨128, by decide⟩)}

def tickClearNetLoc (tick : Int) : StorageLoc :=
  {slot := tickClearBase tick, offset := 16, size := 16, hbound := by decide,
    type := .int (.sint ⟨128, by decide⟩)}

def tickClearFee0Loc (tick : Int) : StorageLoc :=
  {slot := tickFieldSlot tick 1, offset := 0, size := 32, hbound := by decide,
    type := .int (.uint ⟨256, by decide⟩)}

def tickClearFee1Loc (tick : Int) : StorageLoc :=
  {slot := tickFieldSlot tick 2, offset := 0, size := 32, hbound := by decide,
    type := .int (.uint ⟨256, by decide⟩)}

def tickClearCumulativeLoc (tick : Int) : StorageLoc :=
  {slot := tickFieldSlot tick 3, offset := 0, size := 7, hbound := by decide,
    type := .int (.sint ⟨56, by decide⟩)}

def tickClearSecondsPerLiquidityLoc (tick : Int) : StorageLoc :=
  {slot := tickFieldSlot tick 3, offset := 7, size := 20, hbound := by decide,
    type := .int (.uint ⟨160, by decide⟩)}

def tickClearSecondsLoc (tick : Int) : StorageLoc :=
  {slot := tickFieldSlot tick 3, offset := 27, size := 4, hbound := by decide,
    type := .int (.uint ⟨32, by decide⟩)}

def tickClearInitializedLoc (tick : Int) : StorageLoc :=
  {slot := tickFieldSlot tick 3, offset := 31, size := 1, hbound := by decide,
    type := .bool}

theorem tickClearFields (tick : Int) (s s0 s1 s2 s3 s4 s5 s6 s7 : SlotMap)
    (h0 : storageLocStore s (tickClearGrossLoc tick) (.int 0) = some s0)
    (h1 : storageLocStore s0 (tickClearNetLoc tick) (.int 0) = some s1)
    (h2 : storageLocStore s1 (tickClearFee0Loc tick) (.int 0) = some s2)
    (h3 : storageLocStore s2 (tickClearFee1Loc tick) (.int 0) = some s3)
    (h4 : storageLocStore s3 (tickClearCumulativeLoc tick) (.int 0) = some s4)
    (h5 : storageLocStore s4 (tickClearSecondsPerLiquidityLoc tick) (.int 0) = some s5)
    (h6 : storageLocStore s5 (tickClearSecondsLoc tick) (.int 0) = some s6)
    (h7 : storageLocStore s6 (tickClearInitializedLoc tick) (.int 0) = some s7) :
    solidityClearStorage? storageBackend.locate? s
      (tickReference tick) tickStorageType = .ok s7 := by
  have hl0 : storageBackend.locate? ⟨"ticks", [.mindex (.int tick), .field "liquidityGross"]⟩ =
      some (.leaf (tickClearGrossLoc tick)) := rfl
  have hl1 : storageBackend.locate? ⟨"ticks", [.mindex (.int tick), .field "liquidityNet"]⟩ =
      some (.leaf (tickClearNetLoc tick)) := rfl
  have hl2 : storageBackend.locate? ⟨"ticks", [.mindex (.int tick), .field "feeGrowthOutside0X128"]⟩ =
      some (.leaf (tickClearFee0Loc tick)) := rfl
  have hl3 : storageBackend.locate? ⟨"ticks", [.mindex (.int tick), .field "feeGrowthOutside1X128"]⟩ =
      some (.leaf (tickClearFee1Loc tick)) := rfl
  have hl4 : storageBackend.locate? ⟨"ticks", [.mindex (.int tick), .field "tickCumulativeOutside"]⟩ =
      some (.leaf (tickClearCumulativeLoc tick)) := rfl
  have hl5 : storageBackend.locate? ⟨"ticks", [.mindex (.int tick), .field "secondsPerLiquidityOutsideX128"]⟩ =
      some (.leaf (tickClearSecondsPerLiquidityLoc tick)) := rfl
  have hl6 : storageBackend.locate? ⟨"ticks", [.mindex (.int tick), .field "secondsOutside"]⟩ =
      some (.leaf (tickClearSecondsLoc tick)) := rfl
  have hl7 : storageBackend.locate? ⟨"ticks", [.mindex (.int tick), .field "initialized"]⟩ =
      some (.leaf (tickClearInitializedLoc tick)) := rfl
  simp only [tickStorageType, tickReference, solidityClearStorage?, solidityClearFields?,
    List.cons_append, List.nil_append,
    solidityLeafLoc?_of_leaf hl0, solidityLeafLoc?_of_leaf hl1,
    solidityLeafLoc?_of_leaf hl2, solidityLeafLoc?_of_leaf hl3,
    solidityLeafLoc?_of_leaf hl4, solidityLeafLoc?_of_leaf hl5,
    solidityLeafLoc?_of_leaf hl6, solidityLeafLoc?_of_leaf hl7,
    h0, h1, h2, h3, h4, h5, h6, h7, EvalResult.ofOption, bind, EvalResult.bind]

def tickClearSlots (s : SlotMap) (tick : Int) : SlotMap :=
  let s0 := s.store (tickClearBase tick) ⟨0⟩
  let s1 := s0.store (tickFieldSlot tick 1) ⟨0⟩
  let s2 := s1.store (tickFieldSlot tick 2) ⟨0⟩
  s2.store (tickFieldSlot tick 3) ⟨0⟩

def tickClearState (evm : EVM.State) (tick : Int) : EVM.State :=
  evm.setStorage (tickClearSlots evm.storage tick)

def tickClearMap (σ : AccountMap) (ee : ExecutionEnv) (tick : Int) : AccountMap :=
  let σ0 := sstoreAccountMap ee.codeOwner σ (tickClearBase tick) ⟨0⟩
  let σ1 := sstoreAccountMap ee.codeOwner σ0 (tickFieldSlot tick 1) ⟨0⟩
  let σ2 := sstoreAccountMap ee.codeOwner σ1 (tickFieldSlot tick 2) ⟨0⟩
  sstoreAccountMap ee.codeOwner σ2 (tickFieldSlot tick 3) ⟨0⟩

theorem tickClearState_executionEnv (evm : EVM.State) (tick : Int) :
    (tickClearState evm tick).executionEnv = evm.executionEnv := by
  simp only [tickClearState, setStorage_executionEnv]

theorem SourceState.tickClear {s0 : EVM.State} {ee : ExecutionEnv} {σ : AccountMap}
    {evm : EVM.State} (hs : SourceState s0 ee σ evm) (tick : Int) :
    SourceState s0 ee (tickClearMap σ ee tick) (tickClearState evm tick) := by
  have h0 := hs.slotWrite (tickClearBase tick) ⟨0⟩
  have h1 := h0.slotWrite (tickFieldSlot tick 1) ⟨0⟩
  rw [setStorage_store_setStorage] at h1
  have h2 := h1.slotWrite (tickFieldSlot tick 2) ⟨0⟩
  rw [setStorage_store_setStorage] at h2
  have h3 := h2.slotWrite (tickFieldSlot tick 3) ⟨0⟩
  rw [setStorage_store_setStorage] at h3
  exact h3

end Benchmarks.UniswapV3.Pool
