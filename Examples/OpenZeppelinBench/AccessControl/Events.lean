import Examples.OpenZeppelinBench.AccessControl.Spec
import Reasoning.Solc

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace OpenZeppelinBench.AccessControl

/-! ## AccessControlBench events -/

/-- `keccak("RoleGranted(bytes32,address,address)")`. -/
def roleGrantedTopic : UInt256 :=
  ⟨0x2f8788117e7eff1d82e926ec794901d17c78024a50270940304540a733656f0d⟩

/-- `keccak("RoleRevoked(bytes32,address,address)")`. -/
def roleRevokedTopic : UInt256 :=
  ⟨0xf6391f5c32d9c69d2a47ea670b442974b53935d1edc7fd64eb21e047a839171b⟩

theorem roleGrantedEventTopic :
    eventSignatureTopic ⟨"RoleGranted", [.elem (.bytes bytes32Width), .elem .address,
      .elem .address]⟩ = roleGrantedTopic := by
  event_topic

theorem roleRevokedEventTopic :
    eventSignatureTopic ⟨"RoleRevoked", [.elem (.bytes bytes32Width), .elem .address,
      .elem .address]⟩ = roleRevokedTopic := by
  event_topic

/-- The log of `RoleGranted(role, account, sender)` emitted by `emitter`. -/
def roleGrantedLog (emitter : AccountAddress) (role account sender : UInt256) : LogEntry :=
  ⟨emitter, #[roleGrantedTopic, role, account, sender], ByteArray.empty⟩

/-- The log of `RoleRevoked(role, account, sender)` emitted by `emitter`. -/
def roleRevokedLog (emitter : AccountAddress) (role account sender : UInt256) : LogEntry :=
  ⟨emitter, #[roleRevokedTopic, role, account, sender], ByteArray.empty⟩

theorem emitLog?_roleGranted (emitter : AccountAddress) (role : UInt256) (a b : AccountAddress) :
    emitLog? contract emitter "RoleGranted"
        [.fixedBytes bytes32Width (EVM.Word.toBytesBE role), .address a, .address b] =
      some (roleGrantedLog emitter role (UInt256.ofNat a.val) (UInt256.ofNat b.val)) :=
  emitLog?_words emitter
    [(.bytes bytes32Width, true, .fixedBytes bytes32Width (EVM.Word.toBytesBE role), role),
      (.address, true, .address a, UInt256.ofNat a.val),
      (.address, true, .address b, UInt256.ofNat b.val)]
    roleGrantedEventTopic
    ⟨encodeABIValue_bytes32 role, encodeABIValue_address a, encodeABIValue_address b⟩

theorem emitLog?_roleRevoked (emitter : AccountAddress) (role : UInt256) (a b : AccountAddress) :
    emitLog? contract emitter "RoleRevoked"
        [.fixedBytes bytes32Width (EVM.Word.toBytesBE role), .address a, .address b] =
      some (roleRevokedLog emitter role (UInt256.ofNat a.val) (UInt256.ofNat b.val)) :=
  emitLog?_words emitter
    [(.bytes bytes32Width, true, .fixedBytes bytes32Width (EVM.Word.toBytesBE role), role),
      (.address, true, .address a, UInt256.ofNat a.val),
      (.address, true, .address b, UInt256.ofNat b.val)]
    roleRevokedEventTopic
    ⟨encodeABIValue_bytes32 role, encodeABIValue_address a, encodeABIValue_address b⟩

theorem roleGrantedLog_eq_logEntry (ee : ExecutionEnv) (role account sender : UInt256)
    (mem : ByteArray) (a : UInt256) :
    roleGrantedLog ee.codeOwner role account sender =
      logEntry ee #[roleGrantedTopic, role, account, sender] mem a ⟨0⟩ :=
  (logEntry_words [] trivial).symm

theorem roleRevokedLog_eq_logEntry (ee : ExecutionEnv) (role account sender : UInt256)
    (mem : ByteArray) (a : UInt256) :
    roleRevokedLog ee.codeOwner role account sender =
      logEntry ee #[roleRevokedTopic, role, account, sender] mem a ⟨0⟩ :=
  (logEntry_words [] trivial).symm

end OpenZeppelinBench.AccessControl
