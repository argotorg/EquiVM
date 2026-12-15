import Examples.OpenZeppelinBench.AccessControl.Spec
import Stele.Notation

/-!
# AccessControl spec in the Solidity-faithful Stele frontend

The OpenZeppelin `AccessControlBench` spec written with `solidity%` and proven definitionally
equal to the AST spec in `Examples/OpenZeppelinBench/AccessControl/Spec.lean`.

The AST constructor has no callvalue guard, so the surface constructor is marked `payable`.
`bytes32(0)` is the `DEFAULT_ADMIN_ROLE` fixed-bytes literal (defeq to `List.replicate 32 0`).
Transition order matches `contract.transitions` (selector order).
-/

open Stele Stele.Notation

namespace OpenZeppelinBench.AccessControl.Syntax

def contractSyntax : ContractDecl := solidity% contract AccessControlBench {
  struct RoleData {
    mapping(address => bool) hasRole;
    bytes32 adminRole;
  }

  mapping(bytes32 => RoleData) _roles;

  event RoleGranted(bytes32 indexed role, address indexed account, address indexed sender);
  event RoleRevoked(bytes32 indexed role, address indexed account, address indexed sender);

  constructor() payable {
    if (!_roles[bytes32(0)].hasRole[msg.sender]) {
      _roles[bytes32(0)].hasRole[msg.sender] = true;
      emit RoleGranted(bytes32(0), msg.sender, msg.sender);
    }
  }

  function DEFAULT_ADMIN_ROLE() external returns (bytes32) {
    return bytes32(0);
  }

  function getRoleAdmin(bytes32 role) external returns (bytes32) {
    return _roles[role].adminRole;
  }

  function grantRole(bytes32 role, address account) external {
    bytes32 adminRole = _roles[role].adminRole;
    require(_roles[adminRole].hasRole[msg.sender]);
    if (!_roles[role].hasRole[account]) {
      _roles[role].hasRole[account] = true;
      emit RoleGranted(role, account, msg.sender);
    }
  }

  function hasRole(bytes32 role, address account) external returns (bool) {
    return _roles[role].hasRole[account];
  }

  function renounceRole(bytes32 role, address callerConfirmation) external {
    require(callerConfirmation == msg.sender);
    if (_roles[role].hasRole[callerConfirmation]) {
      _roles[role].hasRole[callerConfirmation] = false;
      emit RoleRevoked(role, callerConfirmation, msg.sender);
    }
  }

  function revokeRole(bytes32 role, address account) external {
    bytes32 adminRole = _roles[role].adminRole;
    require(_roles[adminRole].hasRole[msg.sender]);
    if (_roles[role].hasRole[account]) {
      _roles[role].hasRole[account] = false;
      emit RoleRevoked(role, account, msg.sender);
    }
  }

  function supportsInterface(bytes4 interfaceId) external returns (bool) {
    return interfaceId == bytes4(0x7965db0b) || interfaceId == bytes4(0x01ffc9a7);
  }
}

theorem contractSyntax_eq : contractSyntax = OpenZeppelinBench.AccessControl.contract := by rfl

end OpenZeppelinBench.AccessControl.Syntax
