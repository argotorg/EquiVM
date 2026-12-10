import Reasoning.Reach
import Reasoning.Immutables
import Benchmarks.UniswapV4PoolManager.ImmutableCode
import Benchmarks.UniswapV4PoolManager.Bytecode

variable {fork : Ethereum.Fork}

open Stele ABI Ethereum Ethereum.EVM
open Reasoning.Theory Reasoning.Reach

namespace poolManagerBlocks

open Reasoning.Immutables
set_option maxRecDepth 10000

/-- Final stack for bytecode block summary `poolManager_block_22918`. -/
def poolManager_block_22918_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.mulMod x0 x1 x2) :: x3 :: x4 :: ((UInt256.div (UInt256.sub (⟨0⟩ : UInt256) (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) + (UInt256.ofNat 1)) :: (UInt256.mulMod x0 x1 x2) :: (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2) :: x3 :: (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2))))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2))))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2))))))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2))))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2))))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2))))) (UInt256.mul (UInt256.sub (UInt256.ofNat 2) (UInt256.mul (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2)) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))) (UInt256.xor (UInt256.mul (UInt256.ofNat 3) (UInt256.div x2 (UInt256.land (UInt256.sub (⟨0⟩ : UInt256) x2) x2))) (UInt256.ofNat 2)))))))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 22918. -/
theorem poolManager_block_22918 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22918) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22991) (poolManager_block_22918_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw rdata σ (k + 64) (C + ((225))) := by
  let r0 := h
  have d0 := (Benchmarks.UniswapV4PoolManager.Bytecode.decodes_code immWords (t := 22851) rfl).drop 31 22918 rfl
  have r1 := r0.swap1 d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.dup3 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.swap2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.mulmod d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push0 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.sub d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.and d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.dup1 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.swap3 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.div d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.push1 (UInt256.ofNat 2) d12.head (by evm_ov)
  have d13 := d12.next 2 rfl
  have r14 := r13.dup2 d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push1 (UInt256.ofNat 3) d14.head (by evm_ov)
  have d15 := d14.next 2 rfl
  have r16 := r15.mul d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.xor d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.dup1 d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.dup3 d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.mul d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.push1 (UInt256.ofNat 2) d20.head (by evm_ov)
  have d21 := d20.next 2 rfl
  have r22 := r21.sub d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.mul d22.head (by evm_ov)
  have d23 := d22.next 1 rfl
  have r24 := r23.dup1 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.dup3 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.mul d25.head (by evm_ov)
  have d26 := d25.next 1 rfl
  have r27 := r26.push1 (UInt256.ofNat 2) d26.head (by evm_ov)
  have d27 := d26.next 2 rfl
  have r28 := r27.sub d27.head (by evm_ov)
  have d28 := d27.next 1 rfl
  have r29 := r28.mul d28.head (by evm_ov)
  have d29 := d28.next 1 rfl
  have r30 := r29.dup1 d29.head (by evm_ov)
  have d30 := d29.next 1 rfl
  have r31 := r30.dup3 d30.head (by evm_ov)
  have d31 := d30.next 1 rfl
  have r32 := r31.mul d31.head (by evm_ov)
  have d32 := d31.next 1 rfl
  have r33 := r32.push1 (UInt256.ofNat 2) d32.head (by evm_ov)
  have d33 := d32.next 2 rfl
  have r34 := r33.sub d33.head (by evm_ov)
  have d34 := d33.next 1 rfl
  have r35 := r34.mul d34.head (by evm_ov)
  have d35 := d34.next 1 rfl
  have r36 := r35.dup1 d35.head (by evm_ov)
  have d36 := d35.next 1 rfl
  have r37 := r36.dup3 d36.head (by evm_ov)
  have d37 := d36.next 1 rfl
  have r38 := r37.mul d37.head (by evm_ov)
  have d38 := d37.next 1 rfl
  have r39 := r38.push1 (UInt256.ofNat 2) d38.head (by evm_ov)
  have d39 := d38.next 2 rfl
  have r40 := r39.sub d39.head (by evm_ov)
  have d40 := d39.next 1 rfl
  have r41 := r40.mul d40.head (by evm_ov)
  have d41 := d40.next 1 rfl
  have r42 := r41.dup1 d41.head (by evm_ov)
  have d42 := d41.next 1 rfl
  have r43 := r42.dup3 d42.head (by evm_ov)
  have d43 := d42.next 1 rfl
  have r44 := r43.mul d43.head (by evm_ov)
  have d44 := d43.next 1 rfl
  have r45 := r44.push1 (UInt256.ofNat 2) d44.head (by evm_ov)
  have d45 := d44.next 2 rfl
  have r46 := r45.sub d45.head (by evm_ov)
  have d46 := d45.next 1 rfl
  have r47 := r46.mul d46.head (by evm_ov)
  have d47 := d46.next 1 rfl
  have r48 := r47.dup1 d47.head (by evm_ov)
  have d48 := d47.next 1 rfl
  have r49 := r48.swap2 d48.head (by evm_ov)
  have d49 := d48.next 1 rfl
  have r50 := r49.mul d49.head (by evm_ov)
  have d50 := d49.next 1 rfl
  have r51 := r50.push1 (UInt256.ofNat 2) d50.head (by evm_ov)
  have d51 := d50.next 2 rfl
  have r52 := r51.sub d51.head (by evm_ov)
  have d52 := d51.next 1 rfl
  have r53 := r52.mul d52.head (by evm_ov)
  have d53 := d52.next 1 rfl
  have r54 := r53.swap4 d53.head (by evm_ov)
  have d54 := d53.next 1 rfl
  have r55 := r54.push1 (UInt256.ofNat 1) d54.head (by evm_ov)
  have d55 := d54.next 2 rfl
  have r56 := r55.dup4 d55.head (by evm_ov)
  have d56 := d55.next 1 rfl
  have r57 := r56.dup1 d56.head (by evm_ov)
  have d57 := d56.next 1 rfl
  have r58 := r57.push0 d57.head (by evm_ov)
  have d58 := d57.next 1 rfl
  have r59 := r58.sub d58.head (by evm_ov)
  have d59 := d58.next 1 rfl
  have r60 := r59.div d59.head (by evm_ov)
  have d60 := d59.next 1 rfl
  have r61 := r60.add d60.head (by evm_ov)
  have d61 := d60.next 1 rfl
  have r62 := r61.swap1 d61.head (by evm_ov)
  have d62 := d61.next 1 rfl
  have r63 := r62.dup5 d62.head (by evm_ov)
  have d63 := d62.next 1 rfl
  have r64 := r63.dup4 d63.head (by evm_ov)
  exact RD.normalizeCounters r64 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManager_block_22918_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22918) (x0 :: x1 :: x2 :: x3 :: x4 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22991) (poolManager_block_22918_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManager_block_22918 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManager_block_22991`. -/
def poolManager_block_22991_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {x5 : UInt256} {x6 : UInt256} {x7 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.mul (UInt256.lor (UInt256.div (UInt256.sub x6 x4) x5) (UInt256.mul (UInt256.sub x2 (UInt256.gt x0 x1)) x3)) x7) :: R)

/-- Automatically generated RD summary for bytecode block at pc 22991. -/
theorem poolManager_block_22991 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (hvalid : (D_J (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) 0).contains x8 = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22991) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 x8 (poolManager_block_22991_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (R := R)) mem aw rdata σ (k + 11) (C + ((44))) := by
  let r0 := h
  have d0 := (Benchmarks.UniswapV4PoolManager.Bytecode.decodes_code immWords (t := 22851) rfl).drop 95 22991 rfl
  have r1 := r0.gt d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.sub d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.mul d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap3 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.sub d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.div d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.or d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.mul d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap1 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.jump d10.head hvalid (by evm_ov)
  exact RD.normalizeCounters r11 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManager_block_22991_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 : UInt256} {R : List UInt256}
    (hstack : R.length + 9 ≤ 1024)
    (hvalid : (D_J (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) 0).contains x8 = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22991) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 x8 (poolManager_block_22991_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManager_block_22991 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManager_block_23002`. -/
def poolManager_block_23002_stack {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.div x3 x2) :: R)

/-- Automatically generated RD summary for bytecode block at pc 23002. -/
theorem poolManager_block_23002 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hvalid : (D_J (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) 0).contains x5 = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23002) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 x5 (poolManager_block_23002_stack (x2 := x2) (x3 := x3) (R := R)) mem aw rdata σ (k + 8) (C + ((26))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.Bytecode.decodes_code immWords (t := 23002) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pop d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pop d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.swap2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.pop d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.div d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.swap1 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.jump d7.head hvalid (by evm_ov)
  exact RD.normalizeCounters r8 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManager_block_23002_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hvalid : (D_J (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) 0).contains x5 = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23002) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 x5 (poolManager_block_23002_stack (x2 := x2) (x3 := x3) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManager_block_23002 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManager_block_23010`. -/
def poolManager_block_23010_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.land x2 (UInt256.ofNat 340282366920938463463374607431768211455)) :: (UInt256.xor ((UInt256.sar (UInt256.ofNat 255) (UInt256.sub (UInt256.land x0 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) (UInt256.land x1 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)))) + (UInt256.sub (UInt256.land x0 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) (UInt256.land x1 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)))) (UInt256.sar (UInt256.ofNat 255) (UInt256.sub (UInt256.land x0 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) (UInt256.land x1 (UInt256.ofNat 1461501637330902918203684832716283019655932542975))))) :: (UInt256.ofNat 23092) :: (UInt256.xor ((UInt256.sar (UInt256.ofNat 255) (UInt256.sub (UInt256.land x0 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) (UInt256.land x1 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)))) + (UInt256.sub (UInt256.land x0 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) (UInt256.land x1 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)))) (UInt256.sar (UInt256.ofNat 255) (UInt256.sub (UInt256.land x0 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) (UInt256.land x1 (UInt256.ofNat 1461501637330902918203684832716283019655932542975))))) :: (UInt256.ofNat 79228162514264337593543950336) :: (UInt256.ofNat 1) :: (UInt256.land x2 (UInt256.ofNat 340282366920938463463374607431768211455)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 23010. -/
theorem poolManager_block_23010 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23010) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22544) (poolManager_block_23010_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw rdata σ (k + 27) (C + ((84))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.Bytecode.decodes_code immWords (t := 23010) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pushConst (UInt256.ofNat 340282366920938463463374607431768211455) (width := 16) (op := .PUSH16) (by decide) d1.head (by evm_ov)
  have d2 := d1.next (Nat.succ 16) rfl
  have r3 := r2.pushConst (UInt256.ofNat 79228162514264337593543950336) (width := 13) (op := .PUSH13) (by decide) d2.head (by evm_ov)
  have d3 := d2.next (Nat.succ 13) rfl
  have r4 := r3.swap2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d4.head (by evm_ov)
  have d5 := d4.next 21 rfl
  have r6 := r5.dup1 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.push1 (UInt256.ofNat 1) d6.head (by evm_ov)
  have d7 := d6.next 2 rfl
  have r8 := r7.swap6 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.and d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap2 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.and d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.sub d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.dup1 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (UInt256.ofNat 255) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.sar d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.swap1 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.dup2 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.add d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.xor d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.swap4 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.and d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.swap3 d21.head (by evm_ov)
  have d22 := d21.next 1 rfl
  have r23 := r22.push2 (UInt256.ofNat 23092) d22.head (by evm_ov)
  have d23 := d22.next 3 rfl
  have r24 := r23.dup2 d23.head (by evm_ov)
  have d24 := d23.next 1 rfl
  have r25 := r24.dup6 d24.head (by evm_ov)
  have d25 := d24.next 1 rfl
  have r26 := r25.push2 (UInt256.ofNat 22544) d25.head (by evm_ov)
  have d26 := d25.next 3 rfl
  have r27 := r26.jump d26.head (Benchmarks.UniswapV4PoolManager.Bytecode.jumpdest_code immWords (t := 22544) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r27 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManager_block_23010_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23010) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22544) (poolManager_block_23010_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManager_block_23010 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManager_block_23092`. -/
def poolManager_block_23092_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {x4 : UInt256} {R : List UInt256} : List UInt256 :=
  (((UInt256.land (UInt256.isZero (UInt256.isZero (UInt256.mulMod x4 x1 x2))) x3) + x0) :: R)

/-- Automatically generated RD summary for bytecode block at pc 23092. -/
theorem poolManager_block_23092 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hvalid : (D_J (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) 0).contains x5 = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23092) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 x5 (poolManager_block_23092_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw rdata σ (k + 9) (C + ((35))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.Bytecode.decodes_code immWords (t := 23092) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap4 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.mulmod d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.iszero d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.iszero d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.and d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.add d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap1 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.jump d8.head hvalid (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManager_block_23092_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 x4 x5 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hvalid : (D_J (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) 0).contains x5 = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23092) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 x5 (poolManager_block_23092_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManager_block_23092 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManager_block_23101`. -/
def poolManager_block_23101_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.land x2 (UInt256.ofNat 340282366920938463463374607431768211455)) :: (UInt256.xor ((UInt256.sar (UInt256.ofNat 255) (UInt256.sub (UInt256.land x0 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) (UInt256.land x1 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)))) + (UInt256.sub (UInt256.land x0 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) (UInt256.land x1 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)))) (UInt256.sar (UInt256.ofNat 255) (UInt256.sub (UInt256.land x0 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) (UInt256.land x1 (UInt256.ofNat 1461501637330902918203684832716283019655932542975))))) :: (UInt256.ofNat 13903) :: R)

/-- Automatically generated RD summary for bytecode block at pc 23101. -/
theorem poolManager_block_23101 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23101) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22544) (poolManager_block_23101_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw rdata σ (k + 23) (C + ((72))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.Bytecode.decodes_code immWords (t := 23101) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pushConst (UInt256.ofNat 340282366920938463463374607431768211455) (width := 16) (op := .PUSH16) (by decide) d1.head (by evm_ov)
  have d2 := d1.next (Nat.succ 16) rfl
  have r3 := r2.swap1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d3.head (by evm_ov)
  have d4 := d3.next 21 rfl
  have r5 := r4.dup1 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push2 (UInt256.ofNat 13903) d5.head (by evm_ov)
  have d6 := d5.next 3 rfl
  have r7 := r6.swap6 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap5 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.and d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap2 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.and d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.sub d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.dup1 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (UInt256.ofNat 255) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.sar d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.swap1 d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.dup2 d16.head (by evm_ov)
  have d17 := d16.next 1 rfl
  have r18 := r17.add d17.head (by evm_ov)
  have d18 := d17.next 1 rfl
  have r19 := r18.xor d18.head (by evm_ov)
  have d19 := d18.next 1 rfl
  have r20 := r19.swap2 d19.head (by evm_ov)
  have d20 := d19.next 1 rfl
  have r21 := r20.and d20.head (by evm_ov)
  have d21 := d20.next 1 rfl
  have r22 := r21.push2 (UInt256.ofNat 22544) d21.head (by evm_ov)
  have d22 := d21.next 3 rfl
  have r23 := r22.jump d22.head (Benchmarks.UniswapV4PoolManager.Bytecode.jumpdest_code immWords (t := 22544) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r23 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManager_block_23101_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 7 ≤ 1024)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23101) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22544) (poolManager_block_23101_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManager_block_23101 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManager_block_23165_taken`. -/
def poolManager_block_23165_taken_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  (x1 :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 23165. -/
theorem poolManager_block_23165_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.land x0 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) (UInt256.land x1 (UInt256.ofNat 1461501637330902918203684832716283019655932542975))) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23165) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23342) (poolManager_block_23165_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 11) (C + ((38))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.Bytecode.decodes_code immWords (t := 23165) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d2.head (by evm_ov)
  have d3 := d2.next 21 rfl
  have r4 := r3.dup2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.and d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d5.head (by evm_ov)
  have d6 := d5.next 21 rfl
  have r7 := r6.dup4 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.and d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.gt d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (UInt256.ofNat 23342) d9.head (by evm_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jumpiT d10.head hcond (Benchmarks.UniswapV4PoolManager.Bytecode.jumpdest_code immWords (t := 23342) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r11 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManager_block_23165_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.land x0 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) (UInt256.land x1 (UInt256.ofNat 1461501637330902918203684832716283019655932542975))) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23165) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23342) (poolManager_block_23165_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManager_block_23165_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManager_block_23165_fallthrough`. -/
def poolManager_block_23165_fallthrough_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  (x1 :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 23165. -/
theorem poolManager_block_23165_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.land x0 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) (UInt256.land x1 (UInt256.ofNat 1461501637330902918203684832716283019655932542975))) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23165) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23218) (poolManager_block_23165_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 11) (C + ((38))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.Bytecode.decodes_code immWords (t := 23165) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d2.head (by evm_ov)
  have d3 := d2.next 21 rfl
  have r4 := r3.dup2 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.and d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d5.head (by evm_ov)
  have d6 := d5.next 21 rfl
  have r7 := r6.dup4 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.and d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.gt d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.push2 (UInt256.ofNat 23342) d9.head (by evm_ov)
  have d10 := d9.next 3 rfl
  have r11 := r10.jumpiNT d10.head hcond (by evm_ov)
  exact RD.normalizeCounters r11 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManager_block_23165_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.land x0 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) (UInt256.land x1 (UInt256.ofNat 1461501637330902918203684832716283019655932542975))) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23165) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23218) (poolManager_block_23165_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManager_block_23165_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManager_block_23218_taken`. -/
def poolManager_block_23218_taken_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  (x2 :: x0 :: x1 :: (UInt256.land x1 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 23218. -/
theorem poolManager_block_23218_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.land x1 (UInt256.ofNat 1461501637330902918203684832716283019655932542975))) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23218) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23330) (poolManager_block_23218_taken_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw rdata σ (k + 9) (C + ((32))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.Bytecode.decodes_code immWords (t := 23218) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d1.head (by evm_ov)
  have d2 := d1.next 21 rfl
  have r3 := r2.dup3 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.and d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap3 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup4 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.iszero d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (UInt256.ofNat 23330) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiT d8.head hcond (Benchmarks.UniswapV4PoolManager.Bytecode.jumpdest_code immWords (t := 23330) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManager_block_23218_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.land x1 (UInt256.ofNat 1461501637330902918203684832716283019655932542975))) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23218) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23330) (poolManager_block_23218_taken_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManager_block_23218_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManager_block_23218_fallthrough`. -/
def poolManager_block_23218_fallthrough_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  (x2 :: x0 :: x1 :: (UInt256.land x1 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 23218. -/
theorem poolManager_block_23218_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.land x1 (UInt256.ofNat 1461501637330902918203684832716283019655932542975))) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23218) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23249) (poolManager_block_23218_fallthrough_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw rdata σ (k + 9) (C + ((32))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.Bytecode.decodes_code immWords (t := 23218) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d1.head (by evm_ov)
  have d2 := d1.next 21 rfl
  have r3 := r2.dup3 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.and d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap3 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup4 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.iszero d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (UInt256.ofNat 23330) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiNT d8.head hcond (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManager_block_23218_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 6 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.land x1 (UInt256.ofNat 1461501637330902918203684832716283019655932542975))) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23218) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23249) (poolManager_block_23218_fallthrough_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManager_block_23218_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManager_block_23249`. -/
def poolManager_block_23249_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.land (UInt256.shiftLeft x0 (UInt256.ofNat 96)) (UInt256.ofNat 26959946667150639794667015087019630673557916260026308143510066298880)) :: (UInt256.land (UInt256.sub x1 x2) (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) :: (UInt256.land x1 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) :: (UInt256.ofNat 23318) :: R)

/-- Automatically generated RD summary for bytecode block at pc 23249. -/
theorem poolManager_block_23249 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23249) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23656) (poolManager_block_23249_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw rdata σ (k + 16) (C + ((53))) := by
  let r0 := h
  have d0 := (Benchmarks.UniswapV4PoolManager.Bytecode.decodes_code immWords (t := 23218) rfl).drop 9 23249 rfl
  have r1 := r0.pushConst (UInt256.ofNat 26959946667150639794667015087019630673557916260026308143510066298880) (width := 28) (op := .PUSH28) (by decide) d0.head (by evm_ov)
  have d1 := d0.next (Nat.succ 28) rfl
  have r2 := r1.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d1.head (by evm_ov)
  have d2 := d1.next 21 rfl
  have r3 := r2.push2 (UInt256.ofNat 23318) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.swap5 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.dup2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup6 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.and d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap5 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.sub d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.and d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.swap2 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.push1 (UInt256.ofNat 96) d11.head (by evm_ov)
  have d12 := d11.next 2 rfl
  have r13 := r12.shl d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.and d13.head (by evm_ov)
  have d14 := d13.next 1 rfl
  have r15 := r14.push2 (UInt256.ofNat 23656) d14.head (by evm_ov)
  have d15 := d14.next 3 rfl
  have r16 := r15.jump d15.head (Benchmarks.UniswapV4PoolManager.Bytecode.jumpdest_code immWords (t := 23656) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r16 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManager_block_23249_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 8 ≤ 1024)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23249) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23656) (poolManager_block_23249_stack (x0 := x0) (x1 := x1) (x2 := x2) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManager_block_23249 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManager_block_23318`. -/
def poolManager_block_23318_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  (((UInt256.div x0 x1) + (UInt256.isZero (UInt256.isZero (UInt256.mod x0 x1)))) :: R)

/-- Automatically generated RD summary for bytecode block at pc 23318. -/
theorem poolManager_block_23318 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : (D_J (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) 0).contains x2 = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23318) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 x2 (poolManager_block_23318_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 12) (C + ((43))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.Bytecode.decodes_code immWords (t := 23318) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.dup1 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.dup3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.mod d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.iszero d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.iszero d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.swap2 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.div d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.add d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.swap1 d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.jump d11.head hvalid (by evm_ov)
  exact RD.normalizeCounters r12 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManager_block_23318_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hvalid : (D_J (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) 0).contains x2 = true)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23318) (x0 :: x1 :: x2 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 x2 (poolManager_block_23318_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManager_block_23318 hstack hvalid h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 23330. -/
theorem poolManager_block_23330 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 2 ≤ 1024)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23330) R mem aw rdata σ k C)
    : RDrev fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) g s0 := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.Bytecode.decodes_code immWords (t := 23330) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.pushConst (UInt256.ofNat 12568865) (width := 3) (op := .PUSH3) (by decide) d1.head (by evm_ov)
  have d2 := d1.next (Nat.succ 3) rfl
  have r3 := r2.push0 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := RD.genMstore r3 d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push1 (UInt256.ofNat 4) d4.head (by evm_ov)
  have d5 := d4.next 2 rfl
  have r6 := r5.push1 (UInt256.ofNat 28) d5.head (by evm_ov)
  have d6 := d5.next 2 rfl
  exact RD.genRev r6 d6.head (by evm_ov)

/-- Final stack for bytecode block summary `poolManager_block_23342`. -/
def poolManager_block_23342_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  (x1 :: x0 :: R)

/-- Automatically generated RD summary for bytecode block at pc 23342. -/
theorem poolManager_block_23342 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23342) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23218) (poolManager_block_23342_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 4) (C + ((15))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.Bytecode.decodes_code immWords (t := 23342) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.swap1 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.push2 (UInt256.ofNat 23218) d2.head (by evm_ov)
  have d3 := d2.next 3 rfl
  have r4 := r3.jump d3.head (Benchmarks.UniswapV4PoolManager.Bytecode.jumpdest_code immWords (t := 23218) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r4 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManager_block_23342_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 3 ≤ 1024)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23342) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23218) (poolManager_block_23342_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManager_block_23342 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 23348. -/
theorem poolManager_block_23348_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.land x0 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) (UInt256.land x1 (UInt256.ofNat 1461501637330902918203684832716283019655932542975))) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23348) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23509) (x0 :: x1 :: R) mem aw rdata σ (k + 10) (C + ((35))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.Bytecode.decodes_code immWords (t := 23348) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d1.head (by evm_ov)
  have d2 := d1.next 21 rfl
  have r3 := r2.dup3 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.and d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d4.head (by evm_ov)
  have d5 := d4.next 21 rfl
  have r6 := r5.dup3 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.and d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.gt d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (UInt256.ofNat 23509) d8.head (by evm_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiT d9.head hcond (Benchmarks.UniswapV4PoolManager.Bytecode.jumpdest_code immWords (t := 23509) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r10 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManager_block_23348_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.land x0 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) (UInt256.land x1 (UInt256.ofNat 1461501637330902918203684832716283019655932542975))) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23348) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23509) (x0 :: x1 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManager_block_23348_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 23348. -/
theorem poolManager_block_23348_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.land x0 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) (UInt256.land x1 (UInt256.ofNat 1461501637330902918203684832716283019655932542975))) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23348) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23400) (x0 :: x1 :: R) mem aw rdata σ (k + 10) (C + ((35))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.Bytecode.decodes_code immWords (t := 23348) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d1.head (by evm_ov)
  have d2 := d1.next 21 rfl
  have r3 := r2.dup3 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.and d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d4.head (by evm_ov)
  have d5 := d4.next 21 rfl
  have r6 := r5.dup3 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.and d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.gt d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.push2 (UInt256.ofNat 23509) d8.head (by evm_ov)
  have d9 := d8.next 3 rfl
  have r10 := r9.jumpiNT d9.head hcond (by evm_ov)
  exact RD.normalizeCounters r10 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManager_block_23348_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.gt (UInt256.land x0 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) (UInt256.land x1 (UInt256.ofNat 1461501637330902918203684832716283019655932542975))) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23348) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23400) (x0 :: x1 :: R) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManager_block_23348_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManager_block_23400_taken`. -/
def poolManager_block_23400_taken_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  (x1 :: x0 :: (UInt256.land x0 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 23400. -/
theorem poolManager_block_23400_taken {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.land x0 (UInt256.ofNat 1461501637330902918203684832716283019655932542975))) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23400) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23330) (poolManager_block_23400_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 9) (C + ((32))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.Bytecode.decodes_code immWords (t := 23400) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d1.head (by evm_ov)
  have d2 := d1.next 21 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.and d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup3 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.iszero d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (UInt256.ofNat 23330) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiT d8.head hcond (Benchmarks.UniswapV4PoolManager.Bytecode.jumpdest_code immWords (t := 23330) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManager_block_23400_taken_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.land x0 (UInt256.ofNat 1461501637330902918203684832716283019655932542975))) ≠ (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23400) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23330) (poolManager_block_23400_taken_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManager_block_23400_taken hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManager_block_23400_fallthrough`. -/
def poolManager_block_23400_fallthrough_stack {x0 : UInt256} {x1 : UInt256} {R : List UInt256} : List UInt256 :=
  (x1 :: x0 :: (UInt256.land x0 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) :: R)

/-- Automatically generated RD summary for bytecode block at pc 23400. -/
theorem poolManager_block_23400_fallthrough {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.land x0 (UInt256.ofNat 1461501637330902918203684832716283019655932542975))) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23400) (x0 :: x1 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23431) (poolManager_block_23400_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem aw rdata σ (k + 9) (C + ((32))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.Bytecode.decodes_code immWords (t := 23400) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d1.head (by evm_ov)
  have d2 := d1.next 21 rfl
  have r3 := r2.dup2 d2.head (by evm_ov)
  have d3 := d2.next 1 rfl
  have r4 := r3.and d3.head (by evm_ov)
  have d4 := d3.next 1 rfl
  have r5 := r4.swap2 d4.head (by evm_ov)
  have d5 := d4.next 1 rfl
  have r6 := r5.dup3 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.iszero d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.push2 (UInt256.ofNat 23330) d7.head (by evm_ov)
  have d8 := d7.next 3 rfl
  have r9 := r8.jumpiNT d8.head hcond (by evm_ov)
  exact RD.normalizeCounters r9 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManager_block_23400_fallthrough_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 : UInt256} {R : List UInt256}
    (hstack : R.length + 5 ≤ 1024)
    (hcond : (UInt256.isZero (UInt256.land x0 (UInt256.ofNat 1461501637330902918203684832716283019655932542975))) = (UInt256.ofNat 0))
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23400) (x0 :: x1 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23431) (poolManager_block_23400_fallthrough_stack (x0 := x0) (x1 := x1) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManager_block_23400_fallthrough hstack hcond h)
  exact ⟨_, k', C', h'⟩

/-- Final stack for bytecode block summary `poolManager_block_23431`. -/
def poolManager_block_23431_stack {x0 : UInt256} {x1 : UInt256} {x2 : UInt256} {x3 : UInt256} {R : List UInt256} : List UInt256 :=
  ((UInt256.land (UInt256.shiftLeft x3 (UInt256.ofNat 96)) (UInt256.ofNat 26959946667150639794667015087019630673557916260026308143510066298880)) :: (UInt256.land (UInt256.sub x0 x1) (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) :: (UInt256.land x0 (UInt256.ofNat 1461501637330902918203684832716283019655932542975)) :: (UInt256.ofNat 23504) :: x2 :: (UInt256.ofNat 13903) :: R)

/-- Automatically generated RD summary for bytecode block at pc 23431. -/
theorem poolManager_block_23431 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 10 ≤ 1024)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23431) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22851) (poolManager_block_23431_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) mem aw rdata σ (k + 18) (C + ((59))) := by
  let r0 := h
  have d0 := (Benchmarks.UniswapV4PoolManager.Bytecode.decodes_code immWords (t := 23400) rfl).drop 9 23431 rfl
  have r1 := r0.push2 (UInt256.ofNat 13903) d0.head (by evm_ov)
  have d1 := d0.next 3 rfl
  have r2 := r1.swap4 d1.head (by evm_ov)
  have d2 := d1.next 1 rfl
  have r3 := r2.pushConst (UInt256.ofNat 26959946667150639794667015087019630673557916260026308143510066298880) (width := 28) (op := .PUSH28) (by decide) d2.head (by evm_ov)
  have d3 := d2.next (Nat.succ 28) rfl
  have r4 := r3.push20 (UInt256.ofNat 1461501637330902918203684832716283019655932542975) d3.head (by evm_ov)
  have d4 := d3.next 21 rfl
  have r5 := r4.push2 (UInt256.ofNat 23504) d4.head (by evm_ov)
  have d5 := d4.next 3 rfl
  have r6 := r5.swap5 d5.head (by evm_ov)
  have d6 := d5.next 1 rfl
  have r7 := r6.dup2 d6.head (by evm_ov)
  have d7 := d6.next 1 rfl
  have r8 := r7.dup6 d7.head (by evm_ov)
  have d8 := d7.next 1 rfl
  have r9 := r8.and d8.head (by evm_ov)
  have d9 := d8.next 1 rfl
  have r10 := r9.swap5 d9.head (by evm_ov)
  have d10 := d9.next 1 rfl
  have r11 := r10.sub d10.head (by evm_ov)
  have d11 := d10.next 1 rfl
  have r12 := r11.and d11.head (by evm_ov)
  have d12 := d11.next 1 rfl
  have r13 := r12.swap2 d12.head (by evm_ov)
  have d13 := d12.next 1 rfl
  have r14 := r13.push1 (UInt256.ofNat 96) d13.head (by evm_ov)
  have d14 := d13.next 2 rfl
  have r15 := r14.shl d14.head (by evm_ov)
  have d15 := d14.next 1 rfl
  have r16 := r15.and d15.head (by evm_ov)
  have d16 := d15.next 1 rfl
  have r17 := r16.push2 (UInt256.ofNat 22851) d16.head (by evm_ov)
  have d17 := d16.next 3 rfl
  have r18 := r17.jump d17.head (Benchmarks.UniswapV4PoolManager.Bytecode.jumpdest_code immWords (t := 22851) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r18 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManager_block_23431_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {x0 x1 x2 x3 : UInt256} {R : List UInt256}
    (hstack : R.length + 10 ≤ 1024)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23431) (x0 :: x1 :: x2 :: x3 :: R) mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 22851) (poolManager_block_23431_stack (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (R := R)) mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManager_block_23431 hstack h)
  exact ⟨_, k', C', h'⟩

/-- Automatically generated RD summary for bytecode block at pc 23504. -/
theorem poolManager_block_23504 {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23504) R mem aw rdata σ k C)
    : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 18722) R mem aw rdata σ (k + 3) (C + ((12))) := by
  let r0 := h
  have d0 := Benchmarks.UniswapV4PoolManager.Bytecode.decodes_code immWords (t := 23504) rfl
  have r1 := r0.jumpdest d0.head (by evm_ov)
  have d1 := d0.next 1 rfl
  have r2 := r1.push2 (UInt256.ofNat 18722) d1.head (by evm_ov)
  have d2 := d1.next 3 rfl
  have r3 := r2.jump d2.head (Benchmarks.UniswapV4PoolManager.Bytecode.jumpdest_code immWords (t := 18722) rfl rfl) (by evm_ov)
  exact RD.normalizeCounters r3 (by omega) (by omega)

/-- Packed RD summary for bytecode block with abstract final counters and active words. -/
theorem poolManager_block_23504_packed {immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}
    (hstack : R.length + 1 ≤ 1024)
    (h : RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 23504) R mem aw rdata σ k C)
    : ∃ (aw' : UInt256) (k' C' : ℕ), RD fork (Benchmarks.UniswapV4PoolManager.immutableLayout.runtime Benchmarks.UniswapV4PoolManager.poolManagerBytecode immWords) ee g s0 (UInt256.ofNat 18722) R mem aw' rdata σ k' C' := by
  obtain ⟨k', C', h'⟩ := RD.pack (poolManager_block_23504 hstack h)
  exact ⟨_, k', C', h'⟩

end poolManagerBlocks
