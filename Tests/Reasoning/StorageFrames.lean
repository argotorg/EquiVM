import Reasoning.Reach
import Reasoning.TransientStorage

namespace Tests.Reasoning.StorageFrames

open Ethereum Ethereum.EVM Reasoning.Reach Reasoning.Theory

private def owner : AccountAddress := .ofNat 256
private def other : AccountAddress := .ofNat 512
private def slot : UInt256 := ⟨7⟩
private def tstoreCode : ByteArray := ⟨#[0x5d]⟩

private def ownerAccount : Account :=
  { (default : Account) with
    balance := ⟨1000⟩
    code := tstoreCode
    storage := (∅ : Storage).insert slot ⟨11⟩
    tstorage := (∅ : Storage).insert slot ⟨13⟩ }

private def otherAccount : Account :=
  { (default : Account) with
    balance := ⟨2000⟩
    storage := (∅ : Storage).insert slot ⟨17⟩
    tstorage := (∅ : Storage).insert slot ⟨19⟩ }

private def world : AccountMap :=
  ((∅ : AccountMap).insert owner ownerAccount).insert other otherAccount

private theorem worldHasOwner : world.get? owner = some ownerAccount := rfl
private theorem otherNeOwner : other ≠ owner := by decide

private def afterS (value : UInt256) : AccountMap := sstoreAccountMap owner world slot value
private def afterT (value : UInt256) : AccountMap := tstoreAccountMap owner world slot value

private def persistentEntry (accounts : AccountMap) : Option UInt256 :=
  (accounts.get? owner).bind (fun a => a.storage.get? slot)

private def transientEntry (accounts : AccountMap) : Option UInt256 :=
  (accounts.get? owner).bind (fun a => a.tstorage.get? slot)

private def persistentWord (accounts : AccountMap) : UInt256 :=
  (accounts.get? owner).option ⟨0⟩ (Account.lookupStorage (k := slot))

private def transientWord (accounts : AccountMap) : UInt256 :=
  (accounts.get? owner).option ⟨0⟩ (fun a => a.tstorage.getD slot ⟨0⟩)

private def snapshot (accounts : AccountMap) : Option UInt256 × Option UInt256 × Option Account :=
  (persistentEntry accounts, transientEntry accounts, accounts.get? other)

-- Frozen values are independent of the store helpers, including the absent entry on deletion.
#guard snapshot (afterS ⟨29⟩) == (some ⟨29⟩, some ⟨13⟩, some otherAccount)
#guard snapshot (afterT ⟨31⟩) == (some ⟨11⟩, some ⟨31⟩, some otherAccount)
#guard snapshot (afterS ⟨0⟩) == (none, some ⟨13⟩, some otherAccount)
#guard snapshot (afterT ⟨0⟩) == (some ⟨11⟩, none, some otherAccount)

private theorem otherAfterS (value : UInt256) : (afterS value).get? other = some otherAccount :=
  (sstoreAccountMap_get?_ne world other owner slot value otherNeOwner).trans rfl

private theorem otherAfterT (value : UInt256) : (afterT value).get? other = some otherAccount := by
  unfold afterT tstoreAccountMap
  rw [worldHasOwner]
  exact (accountMap_get?_insert_ne world other owner _ otherNeOwner).trans rfl

theorem persistentWrite :
    persistentWord (afterS ⟨29⟩) = ⟨29⟩ ∧ transientWord (afterS ⟨29⟩) = ⟨13⟩ ∧
      (afterS ⟨29⟩).get? other = some otherAccount :=
  ⟨sstoreAccountMap_storage_getD_self_present world owner worldHasOwner slot ⟨29⟩,
    (sstoreAccountMap_preserves_tstorage world owner owner slot ⟨29⟩ slot).trans rfl,
    otherAfterS ⟨29⟩⟩

theorem transientWrite :
    transientWord (afterT ⟨31⟩) = ⟨31⟩ ∧ persistentWord (afterT ⟨31⟩) = ⟨11⟩ ∧
      (afterT ⟨31⟩).get? other = some otherAccount :=
  ⟨tstoreAccountMap_tstorage_getD_self_present world owner worldHasOwner slot ⟨31⟩,
    (tstoreAccountMap_preserves_storage world owner owner slot ⟨31⟩ slot).trans rfl,
    otherAfterT ⟨31⟩⟩

theorem persistentDeletion :
    persistentEntry (afterS ⟨0⟩) = none ∧ transientWord (afterS ⟨0⟩) = ⟨13⟩ ∧
      (afterS ⟨0⟩).get? other = some otherAccount :=
  ⟨rfl, (sstoreAccountMap_preserves_tstorage world owner owner slot ⟨0⟩ slot).trans rfl,
    otherAfterS ⟨0⟩⟩

theorem transientDeletion :
    transientEntry (afterT ⟨0⟩) = none ∧ persistentWord (afterT ⟨0⟩) = ⟨11⟩ ∧
      (afterT ⟨0⟩).get? other = some otherAccount :=
  ⟨rfl, (tstoreAccountMap_preserves_storage world owner owner slot ⟨0⟩ slot).trans rfl,
    otherAfterT ⟨0⟩⟩

-- Supplied Cancun cursor: the two valid operands are already on the stack, so gas is measured at
-- TSTORE rather than before the operand setup. The owner exists and has a positive balance.
private def staticEnv : ExecutionEnv :=
  { (default : ExecutionEnv) with codeOwner := owner, code := tstoreCode, perm := false, tx.σ₀ := world }

private def staticState (gas : Sat256) : State :=
  { initState world gas (A0 .cancun) staticEnv with
    machineState.pc := ⟨0⟩
    machineState.stack := [slot, ⟨31⟩] }

private theorem tstoreDecodes : decode tstoreCode ⟨0⟩ = some (.TSTORE, .none) := rfl

private theorem staticTerminal (gas : Sat256) :
    RDstatic .cancun tstoreCode gas (staticState gas) := by
  let s := staticState gas
  have reached : RD .cancun tstoreCode staticEnv gas s ⟨0⟩ [slot, ⟨31⟩]
      s.machineState.memory s.machineState.activeWords s.machineState.returnData world 0 0 :=
    RD.start (s := s) rfl rfl rfl (Sat256.subNat_zero gas).symm (Nat.le_refl _) (Nat.zero_le _)
      (by simp only [Nat.sub_zero])
  exact reached.tstoreStatic rfl tstoreDecodes (Nat.zero_le _)

private theorem staticStep (gas : Sat256) :
    Xstep .cancun (D_J tstoreCode 0) (staticState gas) =
      if gas.toNat < Ctstore then .error .OutOfGass else .error .StaticModeViolation := by
  simpa [staticState, initState, staticEnv] using
    (step_tstore (fork := .cancun) (staticState gas) tstoreDecodes)

theorem staticTstoreBelowCost :
    RDstatic .cancun tstoreCode 99 (staticState 99) ∧
      X .cancun 100 (D_J tstoreCode 0) (staticState 99) = .error .OutOfGass := by
  refine ⟨staticTerminal 99, Xstep_X_X_except 99 _ _ _ ?_⟩
  simpa only [ite_eq_left (show (99 : Sat256).toNat < Ctstore by decide)] using staticStep 99

theorem staticTstoreAtCost :
    RDstatic .cancun tstoreCode 100 (staticState 100) ∧
      X .cancun 101 (D_J tstoreCode 0) (staticState 100) = .error .StaticModeViolation := by
  refine ⟨staticTerminal 100, Xstep_X_X_except 100 _ _ _ ?_⟩
  simpa only [ite_eq_right (show ¬ (100 : Sat256).toNat < Ctstore by decide)] using staticStep 100

#guard (match X .cancun 100 (D_J tstoreCode 0) (staticState 99) with
  | .error .OutOfGass => true
  | _ => false)

#guard (match X .cancun 101 (D_J tstoreCode 0) (staticState 100) with
  | .error .StaticModeViolation => true
  | _ => false)

-- Changing only permission allows that same step at 100 gas to commit its transient write.
#guard (match Xstep .cancun (D_J tstoreCode 0)
    { staticState 100 with executionEnv.perm := true } with
  | .ok (s, .none) =>
    s.machineState.gasAvailable.toNat == 0 &&
      snapshot s.accountMap == (some ⟨11⟩, some ⟨31⟩, some otherAccount)
  | _ => false)

end Tests.Reasoning.StorageFrames
