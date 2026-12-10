import Reasoning.StorageLoops
import Reasoning.WordArithmetic
import Benchmarks.WETH9.Bytecode
import Benchmarks.WETH9.CreationBytecode
import Benchmarks.WETH9.ConstructorTrusted
import Reasoning.Reach

variable {fork : Ethereum.Fork}

/-!
# WETH9 constructor — the symbolic keccak-data clear loop (creation.hex pc 254–276)

The compact-string store subroutine ends by zeroing the `oldWords = ⌈oldLen/32⌉` keccak-data
words `keccak(slot)+0 .. keccak(slot)+oldWords-1`, then runs a small return dance back to the
caller's return address leaving `[slot]` on the stack.  This file discharges that loop with
`RD.whileLoopCarryFull` (variant = words remaining) and the `⟨244⟩→⟨274⟩→⟨244⟩→retAddr` dance.
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace Benchmarks.WETH9

set_option maxRecDepth 4000000
set_option maxHeartbeats 4000000

/-! ## Cursor arithmetic (`keccak(slot) + i`) -/


/-! ## The clear loop + return dance -/

/-- From the loop head `⟨254⟩` (carrying cursor `keccak(slot)+0`, bound `keccak(slot)+oldWords`,
    the two return-dance addresses, `slot`, `retAddr`, and post-short-store storage `σ'`), run the
    `SSTORE 0` loop to completion and the return dance, reaching `retAddr` with `[slot]` and the
    storage `clearDataWordsForwardFrom … keccak(slot) 0 oldWords`. -/
theorem weth9ClearLoopAndReturn
    {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray} {aw : UInt256}
    {rdata : ByteArray} {σ' : AccountMap} {k C : ℕ}
    (K : UInt256) (oldWords : Nat) (slot retAddr : UInt256)
    (hK : K.toNat + oldWords < UInt256.size)
    (hperm : ee.perm = true)
    (hRA : (D_J weth9CreationBytecode 0).contains retAddr = true)
    (h : RD fork weth9CreationBytecode ee g s0 ⟨254⟩
          [K, K + UInt256.ofNat oldWords, ⟨274⟩, ⟨244⟩, slot, retAddr]
          mem aw rdata σ' k C) :
    ∃ k' C', RD fork weth9CreationBytecode ee g s0 retAddr [slot] mem aw rdata
          (clearDataWordsForwardFrom ee.codeOwner σ' K ⟨0⟩ oldWords) k' C' := by
  -- Package the loop into `RD.whileLoopCarryFull`.
  have hexit : ∀ a : ℕ, a + 0 = oldWords → ∀ k C,
      RD fork weth9CreationBytecode ee g s0 ⟨254⟩
        [K + UInt256.ofNat a, K + UInt256.ofNat oldWords, ⟨274⟩, ⟨244⟩, slot, retAddr]
        mem aw rdata (clearDataWordsForwardFrom ee.codeOwner σ' K ⟨0⟩ a) k C →
      ∃ k' C', RD fork weth9CreationBytecode ee g s0 ⟨244⟩
        [K + UInt256.ofNat a, K + UInt256.ofNat oldWords, ⟨274⟩, ⟨244⟩, slot, retAddr]
        mem aw rdata (clearDataWordsForwardFrom ee.codeOwner σ' K ⟨0⟩ a) k' C' := by
    intro a hInv k C hrd
    have ha : a = oldWords := by omega
    subst ha
    have hcond :
        UInt256.isZero (UInt256.gt (K + UInt256.ofNat a) (K + UInt256.ofNat a)) ≠ ⟨0⟩ := by
      rw [ugt_zero (le_refl _)]; decide
    exact ⟨_, _, evm_run hrd with [
      jumpdest, dup1, dup3, gt, iszero, push2 ⟨244⟩, jumpiT hcond (by jump_dest)]⟩
  have hbody : ∀ (v : ℕ) (a : ℕ), a + (v + 1) = oldWords → ∀ k C,
      RD fork weth9CreationBytecode ee g s0 ⟨254⟩
        [K + UInt256.ofNat a, K + UInt256.ofNat oldWords, ⟨274⟩, ⟨244⟩, slot, retAddr]
        mem aw rdata (clearDataWordsForwardFrom ee.codeOwner σ' K ⟨0⟩ a) k C →
      ∃ a' k' C', a' + v = oldWords ∧
        RD fork weth9CreationBytecode ee g s0 ⟨254⟩
          [K + UInt256.ofNat a', K + UInt256.ofNat oldWords, ⟨274⟩, ⟨244⟩, slot, retAddr]
          mem aw rdata (clearDataWordsForwardFrom ee.codeOwner σ' K ⟨0⟩ a') k' C' := by
    intro v a hInv k C hrd
    have halt : a < oldWords := by omega
    have hcond :
        UInt256.isZero (UInt256.gt (K + UInt256.ofNat oldWords) (K + UInt256.ofNat a)) = ⟨0⟩ := by
      rw [ugt_one (by
        rw [clearCursor_toNat K oldWords a hK (by omega),
          clearCursor_toNat K oldWords oldWords hK (le_refl _)]
        omega)]
      decide
    have hbefore := evm_run hrd with [
      jumpdest, dup1, dup3, gt, iszero, push2 ⟨244⟩, jumpiNT hcond,
      push1 ⟨0⟩, dup2]
    obtain ⟨k', C', hafter⟩ := hbefore.sstore hperm (by native_decide) (by evm_ov)
    have hnext := evm_run hafter with [push1 ⟨1⟩, add, push2 ⟨254⟩, jump (by jump_dest)]
    rw [clearCursor_succ K a, ← clearDataWordsForwardFrom_append ee.codeOwner σ' K a] at hnext
    exact ⟨a + 1, _, _, by omega, hnext⟩
  -- Feed the initial cursor state and run the loop to exhaustion.
  have h0 : RD fork weth9CreationBytecode ee g s0 ⟨254⟩
      [K + UInt256.ofNat 0, K + UInt256.ofNat oldWords, ⟨274⟩, ⟨244⟩, slot, retAddr]
      mem aw rdata (clearDataWordsForwardFrom ee.codeOwner σ' K ⟨0⟩ 0) k C := by
    rw [show K + UInt256.ofNat 0 = K from by
      rw [show (UInt256.ofNat 0 : UInt256) = ⟨0⟩ from rfl]; exact u256_add_zero K]
    exact h
  obtain ⟨a', k', C', hInv0, hexitRD⟩ :=
    RD.whileLoopCarryFull ⟨254⟩ ⟨244⟩ (fun v i => i + v = oldWords)
      (fun i => [K + UInt256.ofNat i, K + UInt256.ofNat oldWords, ⟨274⟩, ⟨244⟩, slot, retAddr])
      (fun _ => mem) (fun _ => aw)
      (fun i => (clearDataWordsForwardFrom ee.codeOwner σ' K ⟨0⟩ i))
      (fun i => [K + UInt256.ofNat i, K + UInt256.ofNat oldWords, ⟨274⟩, ⟨244⟩, slot, retAddr])
      hexit hbody oldWords 0 (by omega) k C h0
  have ha' : a' = oldWords := by omega
  subst ha'
  -- Return dance ⟨244⟩ → ⟨274⟩ → ⟨244⟩ → retAddr, leaving `[slot]`.
  exact ⟨_, _, evm_run hexitRD with [
    jumpdest, pop, swap1, jump (by jump_dest),
    jumpdest, swap1, jump (by jump_dest),
    jumpdest, pop, swap1, jump hRA]⟩

/-! ## Reconciling the EVM store-then-clear order with the Stele clear-then-store order -/


/-- For `name`/`symbol` slots, every cleared cursor `keccak(slot)+i` (`i < oldWords`) differs from
    the small `slot` itself. -/
theorem weth9ClearSlotDisjoint (slot : UInt256) (hslot : slot = ⟨0⟩ ∨ slot = ⟨1⟩) (ow i : Nat)
    (hK : (Stele.solidityBytesDataBaseSlot slot).toNat + ow < UInt256.size) (hi : i < ow) :
    slot ≠ Stele.solidityBytesDataBaseSlot slot + UInt256.ofNat i := by
  intro heq
  have hval := clearCursor_toNat (Stele.solidityBytesDataBaseSlot slot) ow i hK (by omega)
  have hslotval := congrArg UInt256.toNat heq
  rw [hval] at hslotval
  rcases hslot with h | h <;> subst h
  · rw [weth9DataBaseSlot0] at hslotval
    simp only [show (⟨0⟩ : UInt256).toNat = 0 from rfl,
      show (⟨0x290decd9548b62a8d60345a988386fc84ba6bc95484008f6362f93160ef3e563⟩ : UInt256).toNat
        = 0x290decd9548b62a8d60345a988386fc84ba6bc95484008f6362f93160ef3e563 from rfl] at hslotval
    omega
  · rw [weth9DataBaseSlot1] at hslotval
    simp only [show (⟨1⟩ : UInt256).toNat = 1 from rfl,
      show (⟨0xb10e2d527612073b26eecdfd717e6a320cf44b4afac2b0732d9fcbe2b7fa0cf6⟩ : UInt256).toNat
        = 0xb10e2d527612073b26eecdfd717e6a320cf44b4afac2b0732d9fcbe2b7fa0cf6 from rfl] at hslotval
    omega

/-- Combined reconciliation for `name`/`symbol`: the EVM's clear-after-store map equals the
    Stele's store-after-clear map. -/
theorem weth9ClearStoreCommEquiv (cO : AccountAddress) (σ : AccountMap) (slot sw : UInt256)
    (hslot : slot = ⟨0⟩ ∨ slot = ⟨1⟩) (ow : Nat)
    (hK : (Stele.solidityBytesDataBaseSlot slot).toNat + ow < UInt256.size) :
    clearDataWordsForwardFrom cO (sstoreAccountMap cO σ slot sw)
        (Stele.solidityBytesDataBaseSlot slot) ⟨0⟩ ow =
      sstoreAccountMap cO
        (clearDataWordsForwardFrom cO σ (Stele.solidityBytesDataBaseSlot slot) ⟨0⟩ ow) slot sw :=
  clearDataWordsForwardFrom_sstore_comm cO (Stele.solidityBytesDataBaseSlot slot) slot sw ow σ
    (fun i hi => weth9ClearSlotDisjoint slot hslot ow i hK hi)

end Benchmarks.WETH9
