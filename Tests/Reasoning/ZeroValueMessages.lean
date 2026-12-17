import Reasoning.ZeroValueMessage

namespace Tests.Reasoning.ZeroValueMessages

open Ethereum Ethereum.EVM

private def sourceAddr : AccountAddress := .ofNat 0x11
private def originAddr : AccountAddress := .ofNat 0x22
private def ownerAddr : AccountAddress := .ofNat 0x33
private def gas : UInt256 := .ofNat 30000

private def owner : Account :=
  { (default : Account) with
    balance := .ofNat 0x77
    storage := (∅ : Storage).insert ⟨0⟩ ⟨0x44⟩
    tstorage := (∅ : Storage).insert ⟨0⟩ ⟨0x88⟩ }

private def world : AccountMap :=
  (∅ : AccountMap)
    |>.insert sourceAddr { (default : Account) with balance := .ofNat 0x55 }
    |>.insert originAddr { (default : Account) with balance := .ofNat 0x66 }
    |>.insert ownerAddr owner

private def accrued : Substate :=
  { (default : Substate) with logSeries := #[{ address := sourceAddr, topics := #[], data := ⟨#[0x12]⟩ }] }

private def transaction (accounts : AccountMap) : TransactionEnv :=
  { (default : TransactionEnv) with origin := originAddr, σ₀ := accounts }

private def call (accounts : AccountMap) (code : ByteArray) :=
  Θ .cancun accounts accrued sourceAddr ownerAddr (.Code code)
    gas ⟨0⟩ (.ofNat 7) .empty 1 default (transaction accounts) true

-- The raw fixture fixes the intended field bindings independently of the bridge helper.
private def rawCall (accounts : AccountMap) (code : ByteArray) :=
  Ξ .cancun accounts gas accrued
    { (default : ExecutionEnv) with
      codeOwner := ownerAddr
      tx.origin := originAddr
      tx.σ₀ := accounts
      source := sourceAddr
      weiValue := .ofNat 7
      depth := 1
      code := code
      perm := true }

private def callValueCode : ByteArray := ⟨#[0x34, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3]⟩

private def sevenBytes : ByteArray := ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7]⟩

private def matchesCall (result : AccountMap × UInt256 × Substate × Bool × ByteArray)
    (accounts : AccountMap) (gasLeft : Nat) (substate : Substate) (ok : Bool)
    (output : ByteArray) : Bool :=
  let (post, left, postSubstate, flag, bytes) := result
  post == accounts && left.toNat == gasLeft && postSubstate == substate && flag == ok && bytes == output

#guard (match rawCall world callValueCode with
  | .ok (.success (post, left, substate) output) =>
    !post.isEmpty && matchesCall (post, left, substate, true, output) world 29985 accrued true sevenBytes
  | _ => false)
#guard matchesCall (call world callValueCode) world 29985 accrued true sevenBytes

/-- The nonempty funded fixture consumes the reverse bridge. The exact raw execution
is checked separately above, not introduced into the kernel as an axiom. -/
theorem fundedCallValue_of_raw_success
    (success : Ξ .cancun world gas accrued
        (codeMessageEnv sourceAddr ownerAddr callValueCode (.ofNat 7)
          .empty 1 default (transaction world) true) =
      .ok (.success (world, .ofNat 29985, accrued) sevenBytes)) :
    call world callValueCode = (world, .ofNat 29985, accrued, true, sevenBytes) :=
  theta_zero_value_code_of_success success (by
    apply Std.ExtTreeMap.isEmpty_eq_false_iff.mpr
    intro empty
    have missing := congrArg (fun accounts : AccountMap => accounts[ownerAddr]?) empty
    simp [world] at missing)

-- Supplied-state sentinel: this empty input map is not claimed to be a reachable
-- funded call frame. Ξ still succeeds, but Θ reports failure and retains gas/bytes.
#guard (match rawCall ∅ callValueCode with
  | .ok (.success (post, left, substate) output) =>
    post.isEmpty && matchesCall (post, left, substate, true, output) ∅ 29985 accrued true sevenBytes
  | _ => false)
#guard matchesCall (call ∅ callValueCode) ∅ 29985 accrued false sevenBytes

-- CALLER, ORIGIN, SLOAD(0) under the owner, and BALANCE(0x22), in that order.
private def identityCode : ByteArray := ⟨#[
  0x33, 0x5f, 0x52, 0x32, 0x60, 0x20, 0x52, 0x5f, 0x54, 0x60, 0x40, 0x52,
  0x60, 0x22, 0x31, 0x60, 0x60, 0x52, 0x60, 0x80, 0x5f, 0xf3]⟩

-- Frozen independently of codeMessageEnv, world lookups, and word serialization.
private def identityBytes : ByteArray := ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x11,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x22,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x44,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x66]⟩

#guard (match rawCall world identityCode with
  | .ok (.success (post, left, _) output) => post == world && left.toNat == 25251 && output == identityBytes
  | _ => false)
-- Coupled source/origin mutation hook: leave identityBytes and this call unchanged.
#guard (let (post, left, _, ok, output) := call world identityCode
  post == world && left.toNat == 25251 && ok && output == identityBytes)

-- Clear persistent slot 0, replace transient slot 0 (88 → 33), and log AB.
-- Only the final instruction differs: RETURN witnesses both writes and the log
-- that REVERT must discard, while both halts return the same byte and gas.
private def statefulCode (halt : UInt8) : ByteArray := ⟨#[
  0x5f, 0x5f, 0x55, 0x60, 0x33, 0x5f, 0x5d,
  0x60, 0xab, 0x5f, 0x53, 0x60, 0x01, 0x5f, 0xa0,
  0x60, 0x01, 0x5f, halt]⟩

private def abByte : ByteArray := ⟨#[0xab]⟩

private def committedSubstate : Substate :=
  { accrued with
    refundBalance := .ofNat 4800
    accessedStorageKeys := accrued.accessedStorageKeys.insert (ownerAddr, ⟨0⟩)
    logSeries := accrued.logSeries.push { address := ownerAddr, topics := #[], data := abByte } }

#guard matchesCall (call world (statefulCode 0xf3))
  (world.insert ownerAddr { owner with storage := ∅, tstorage := (∅ : Storage).insert ⟨0⟩ ⟨0x33⟩ })
  24487 committedSubstate true abByte
#guard (match rawCall world (statefulCode 0xfd) with
  | .ok (.revert left output) => left.toNat == 24487 && output == abByte
  | _ => false)
#guard matchesCall (call world (statefulCode 0xfd)) world 24487 accrued false abByte

end Tests.Reasoning.ZeroValueMessages
