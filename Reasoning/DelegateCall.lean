import Reasoning.Reach

open Ethereum Ethereum.EVM

namespace Reasoning.Reach

open Reasoning.Theory

/-- Advance a reached `DELEGATECALL` cursor, or report out of gas for the whole run.
The child uses the target's executable code but retains the current storage owner,
message source, transaction origin, apparent value and write permission. The charged
cost includes memory expansion and the actual call charge net of the child's gas refund. -/
theorem RD.delegatecall {fork : Fork} {code : ByteArray} {ee : ExecutionEnv} {g : Sat256}
    {s0 : State} {pc aw : UInt256} {mem rdata : ByteArray} {σ : AccountMap} {k C : Nat}
    {gasArg target inOffset inSize outOffset outSize : UInt256} {t : List UInt256}
    (h : RD fork code ee g s0 pc (gasArg :: target :: inOffset :: inSize :: outOffset :: outSize :: t)
      mem aw rdata σ k C)
    (hdec : decode code pc = some (.DELEGATECALL, .none))
    (hdepth : ee.depth.val < 1024) (hov : t.length + 1 ≤ 1024) :
    X fork (g.toNat + 1) (D_J code 0) s0 = .error .OutOfGass ∨
    ∃ (s : State) (σ' : AccountMap) (gasLeft : UInt256) (A' : Substate) (z : Bool)
        (o : ByteArray),
      let tAddr := AccountAddress.ofUInt256 target
      let mc := memoryExpansionCost s .DELEGATECALL
      let μ := {s.machineState with gasAvailable := s.machineState.gasAvailable.subNat mc}
      let gc := Ccall fork tAddr ee.codeOwner ⟨0⟩ gasArg σ μ s.substate
      let G := Ccallgas fork tAddr ee.codeOwner ⟨0⟩ gasArg σ
        {μ with execLength := μ.execLength + 1} s.substate
      X fork (g.toNat + 1) (D_J code 0) s0 = X fork (g.toNat + 1 - k) (D_J code 0) s ∧
      (σ', gasLeft, A', z, o) =
        Θ fork σ s0.σ₀ (callSubstate fork σ tAddr s.substate) ee.source ee.sender ee.codeOwner
          (toExecute fork σ tAddr) (UInt256.ofNat G) (UInt256.ofNat ee.gasPrice) ⟨0⟩ ee.weiValue
          (mem.readWithPadding inOffset.toNat inSize.toNat) (ee.depth + 1) ee.header
          ee.blobVersionedHashes ee.blocks ee.perm ∧
      (∃ next : State, Xstep fork (D_J code 0) s = .ok (next, .none) ∧
        next.substate = A' ∧
        X fork (g.toNat + 1) (D_J code 0) s0 = X fork (g.toNat + 1 - (k + 1)) (D_J code 0) next) ∧
      RD fork code ee g s0 (pc + ⟨1⟩) ((if z then ⟨1⟩ else ⟨0⟩) :: t)
        (o.write 0 mem outOffset.toNat (min outSize (UInt256.ofNat o.size)).toNat)
        (UInt256.ofNat (MachineState.M (MachineState.M aw.toNat inOffset.toNat inSize.toNat)
          outOffset.toNat outSize.toNat)) o σ' (k + 1) (C + (mc + (gc - gasLeft.toNat))) ∧
      o.size < UInt256.size := by
  rcases h with oog | ⟨s, hX, hcode, hpc, hstk, hgas, hk, hC, hmem, haw, _, hacc, hee, hσ₀⟩
  · exact Or.inl oog
  · have decoded : decode s.executionEnv.code s.machineState.pc = some (.DELEGATECALL, .none) := by
      rwa [hcode, hpc]
    have depth : s.executionEnv.depth.val < 1024 := hee ▸ hdepth
    have depthLt : s.executionEnv.depth < 1024 := depth
    have depthNe : (s.executionEnv.depth == 1024) = false :=
      beq_eq_false_iff_ne.mpr (ne_of_lt depthLt)
    have fits : ¬ (gasArg :: target :: inOffset :: inSize :: outOffset :: outSize :: t).length - 6 + 1 > 1024 := by
      simp only [List.length_cons]
      omega
    let tAddr := AccountAddress.ofUInt256 target
    let mc := memoryExpansionCost s .DELEGATECALL
    let μ := {s.machineState with gasAvailable := s.machineState.gasAvailable.subNat mc}
    let gc := Ccall fork tAddr s.executionEnv.codeOwner ⟨0⟩ gasArg s.accountMap μ s.substate
    let G := Ccallgas fork tAddr s.executionEnv.codeOwner ⟨0⟩ gasArg s.accountMap
      {μ with execLength := μ.execLength + 1} s.substate
    let ce := Cextra fork tAddr s.executionEnv.codeOwner ⟨0⟩ s.accountMap s.substate
    let A := callSubstate fork s.accountMap tAddr s.substate
    let d := s.machineState.memory.readWithPadding inOffset.toNat inSize.toNat
    let child := Θ fork s.accountMap s.σ₀ A s.executionEnv.source s.executionEnv.sender
      s.executionEnv.codeOwner (toExecute fork s.accountMap tAddr) (UInt256.ofNat G)
      (UInt256.ofNat s.executionEnv.gasPrice) ⟨0⟩ s.executionEnv.weiValue d
      (s.executionEnv.depth + 1) s.executionEnv.header s.executionEnv.blobVersionedHashes
      s.executionEnv.blocks s.executionEnv.perm
    let gasLeft := child.2.1
    let z := child.2.2.2.1
    let o := child.2.2.2.2
    let charge := mc + (gc - gasLeft.toNat)
    let next : State := { s with
      accountMap := child.1
      substate := child.2.2.1
      machineState := { s.machineState with
        stack := (if z then ⟨1⟩ else ⟨0⟩) :: t
        pc := s.machineState.pc + ⟨1⟩
        memory := o.write 0 s.machineState.memory outOffset.toNat
          (min outSize (UInt256.ofNat o.size)).toNat
        returnData := o
        gasAvailable := μ.gasAvailable.subNat (gc - gasLeft.toNat)
        execLength := s.machineState.execLength + 1
        activeWords := UInt256.ofNat (MachineState.M
          (MachineState.M s.machineState.activeWords.toNat inOffset.toNat inSize.toNat)
          outOffset.toNat outSize.toNat) } }
    have step : Xstep fork (D_J code 0) s =
        if s.machineState.gasAvailable.toNat < mc + gc then .error .OutOfGass else .ok (next, .none) := by
      rw [← hcode, step_delegatecall s decoded]
      have zeroLe : ∀ b : UInt256, (⟨0⟩ : UInt256) ≤ b := fun _ => Fin.zero_le _
      have notLtZero : ∀ b : UInt256, ¬ b < (⟨0⟩ : UInt256) := fun _ => Fin.not_lt_zero _
      simp only [hstk, fits, zeroLe, notLtZero, depthLt, depthNe, and_true, if_true, if_false,
        decide_false, Bool.or_false, AccountAddress.ofUInt256_ofNat]
      rw [collapse_two_stage]
      simp only [← hstk]
      change (if s.machineState.gasAvailable.toNat < mc + gc then
          Except.error ExecutionException.OutOfGass
        else Except.ok ({next with machineState.stack := (if !z then ⟨0⟩ else ⟨1⟩) :: t}, none)) = _
      cases hz : z <;> simp [next, hz]
    by_cases enough : C + (mc + gc) ≤ g.toNat
    · have hcharge : charge ≤ mc + gc := Nat.add_le_add_left (Nat.sub_le _ _) _
      have hret : gasLeft.toNat ≤ (UInt256.ofNat G).toNat := by
        exact Theta_returnedGas_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      have hword : (UInt256.ofNat G).toNat ≤ G := Nat.mod_le _ _
      have hcost : gc = G + ce := rfl
      have hce : 1 ≤ ce := by
        have access : 1 ≤ Caccess tAddr s.substate := by unfold Caccess; split <;> decide
        change 1 ≤ Caccess tAddr s.substate + _ + _ + _
        omega
      have hpos : 1 ≤ charge := by dsimp only [charge]; omega
      have hnextGas : next.machineState.gasAvailable = g.subNat (C + charge) := by
        change (s.machineState.gasAvailable.subNat mc).subNat (gc - gasLeft.toNat) = _
        rw [hgas, Sat256.subNat_sub_add_of_sub_sub, Sat256.subNat_sub_add_of_sub_sub]
      have htrace := hX.trans (stepContinue hgas step hk enough)
      have hRD : RD fork code ee g s0 (pc + ⟨1⟩) ((if z then ⟨1⟩ else ⟨0⟩) :: t)
          (o.write 0 mem outOffset.toNat (min outSize (UInt256.ofNat o.size)).toNat)
          (UInt256.ofNat (MachineState.M (MachineState.M aw.toNat inOffset.toNat inSize.toNat)
            outOffset.toNat outSize.toNat)) o child.1 (k + 1) (C + charge) := by
        refine RD.startWith (s := next) hcode ?_ rfl hnextGas (by omega) (by omega)
          htrace ?_ ?_ rfl rfl hee hσ₀
        · change s.machineState.pc + _ = _
          rw [hpc]
        · change o.write 0 s.machineState.memory _ _ = _
          rw [hmem]
        · change UInt256.ofNat (MachineState.M (MachineState.M s.machineState.activeWords.toNat
            inOffset.toNat inSize.toNat) outOffset.toNat outSize.toNat) = _
          rw [haw]
      refine Or.inr ⟨s, child.1, gasLeft, child.2.2.1, z, o, hX, ?_, ?_, ?_, ?_⟩
      · simpa only [← hacc, ← hee, ← hmem, ← hσ₀] using (show
          (child.1, gasLeft, child.2.2.1, z, o) = child from rfl)
      · have funded : ¬ s.machineState.gasAvailable.toNat < mc + gc := by
          rw [hgas, Sat256.subNat_toNat]
          omega
        exact ⟨next, by simpa only [if_neg funded] using step, rfl, htrace⟩
      · simpa only [← hacc, ← hee] using hRD
      · exact Theta_returnData_size_lt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          (readWithPadding_size_lt_uint256_of_word _ inOffset inSize)
    · exact Or.inl (hX.trans (stepOOG hgas step hk hC (by omega)))

end Reasoning.Reach
