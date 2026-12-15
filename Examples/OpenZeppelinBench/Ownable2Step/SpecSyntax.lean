import Examples.OpenZeppelinBench.Ownable2Step.Spec
import Stele.Notation

/-!
# Ownable2Step spec in the Solidity-faithful Stele frontend

The `Ownable2StepBench` spec written with `solidity%`, proven definitionally equal to the AST spec
in `Examples/OpenZeppelinBench/Ownable2Step/Spec.lean`.

The AST constructor has no callvalue guard, so the surface constructor is marked `payable`.
Transition order matches `contract.transitions` (selector order).
-/

open Stele Stele.Notation

namespace OpenZeppelinBench.Ownable2Step.Syntax

def contractSyntax : ContractDecl := solidity% contract Ownable2StepBench {
  address _owner;
  address _pendingOwner;

  event OwnershipTransferred(address indexed previousOwner, address indexed newOwner);
  event OwnershipTransferStarted(address indexed previousOwner, address indexed newOwner);

  constructor(address initialOwner) payable {
    require(initialOwner != address(0));
    address oldOwner = _owner;
    _owner = initialOwner;
    emit OwnershipTransferred(oldOwner, initialOwner);
  }

  function acceptOwnership() external {
    require(_pendingOwner == msg.sender);
    _pendingOwner = address(0);
    address oldOwner = _owner;
    _owner = msg.sender;
    emit OwnershipTransferred(oldOwner, msg.sender);
  }

  function owner() external returns (address) {
    return _owner;
  }

  function pendingOwner() external returns (address) {
    return _pendingOwner;
  }

  function renounceOwnership() external {
    require(_owner == msg.sender);
    _pendingOwner = address(0);
    address oldOwner = _owner;
    _owner = address(0);
    emit OwnershipTransferred(oldOwner, address(0));
  }

  function transferOwnership(address newOwner) external {
    require(_owner == msg.sender);
    _pendingOwner = newOwner;
    emit OwnershipTransferStarted(_owner, newOwner);
  }
}

theorem contractSyntax_eq : contractSyntax = OpenZeppelinBench.Ownable2Step.contract := by rfl

end OpenZeppelinBench.Ownable2Step.Syntax
