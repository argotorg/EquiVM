import Benchmarks.UniswapV3.Pool.Common

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach
namespace Benchmarks.UniswapV3.Pool

-- GENERALIZES Reasoning.SteleBody.evalExpr_storage_scalar to resolved local storage references.
theorem evalExpr_storage_resolved {cfg : Config} {layout : StorageLayout}
    {frame : Frame} {evm : EVM.State} {slot : StorageRef}
    {er : EvaledStorageRef} {t : ABI.ElemType} {loc : StorageLoc}
    (hresolve : resolveStorageRef? cfg frame evm slot = .ok (er, .elem t))
    (hbackend : cfg.storageBackend = solidityStorageBackend layout)
    (hloc : layout er = some (.leaf loc)) :
    evalExpr? cfg frame evm (.storage slot) = .ok (storageLocLoad (Stele.EVM.storage evm) loc) := by
  rw [evalExpr?]
  simp only [hresolve, bind, EvalResult.bind, readStorage?_elem hbackend hloc]

-- GENERALIZES Reasoning.SteleBody.assignStorageRef_storage_scalar_value to resolved aliases.
theorem assignStorageRef_resolved_scalar {cfg : Config} {layout : StorageLayout}
    {frame : Frame} {evm evm' : EVM.State} {slot : StorageRef}
    {er : EvaledStorageRef} {t : ABI.ElemType} {loc : StorageLoc} {value : Value}
    (hresolve : resolveStorageRef? cfg frame evm slot = .ok (er, .elem t))
    (hbackend : cfg.storageBackend = solidityStorageBackend layout)
    (hloc : layout er = some (.leaf loc))
    (hstore : (storageLocStore (Stele.EVM.storage evm) loc value).map (Stele.EVM.setStorage evm) = some evm') :
    assignStorageRef? cfg frame evm .storage slot value = .ok (frame, evm') := by
  rcases h : storageLocStore (Stele.EVM.storage evm) loc value with _ | s'
  · simp [h] at hstore
  · simp only [h, Option.map_some, Option.some.injEq] at hstore
    subst hstore
    simp [assignStorageRef?, hresolve, hbackend, solidityStorageBackend,
      solidityWriteStorage?, solidityLeafLoc?_of_leaf hloc, h,
      EvalResult.ofOption, EvalResult.bind, bind, pure]

end Benchmarks.UniswapV3.Pool
