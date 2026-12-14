import Examples.VyperERC20.Spec
import Stele.Notation

/-!
# Vyper ERC20 spec in the Solidity-faithful Stele frontend

The Vyper ERC20 behavior spec keeps its existing explicit local bindings and Vyper storage
layout. It is written here with `solidity%` and proven definitionally equal to
`VyperERC20.erc20Contract`, independently of the Solidity example's presentation.

`from`/`to` are Lean keywords, so those parameter names are guillemet-escaped.
Transition order matches `erc20Contract.transitions` exactly.
-/

open Stele Stele.Notation

namespace VyperERC20.Syntax

def contractSyntax : ContractDecl := solidity% contract ERC20 {
  mapping(address => uint256) balanceOf;
  mapping(address => mapping(address => uint256)) allowance;
  uint256 totalSupply;

  event Transfer(address indexed «from», address indexed «to», uint256 value);
  event Approval(address indexed owner, address indexed spender, uint256 value);

  constructor(uint256 initialSupply) {
    balanceOf[msg.sender] = initialSupply;
    totalSupply = initialSupply;
    emit Transfer(address(0), msg.sender, initialSupply);
  }

  function approve(address spender, uint256 value) external returns (bool) {
    allowance[msg.sender][spender] = value;
    emit Approval(msg.sender, spender, value);
    return true;
  }

  function totalSupply() external returns (uint256) {
    return totalSupply;
  }

  function transferFrom(address «from», address «to», uint256 value) external returns (bool) {
    uint256 currentAllowance = allowance[«from»][msg.sender];
    require(currentAllowance >= value);
    uint256 fromBalance = balanceOf[«from»];
    require(fromBalance >= value);
    allowance[«from»][msg.sender] = currentAllowance - value;
    balanceOf[«from»] = (balanceOf[«from»] - value) as uint256;
    uint256 toBalance = balanceOf[«to»];
    uint256 newToBalance = (toBalance + value) as uint256;
    balanceOf[«to»] = newToBalance;
    emit Transfer(«from», «to», value);
    return true;
  }

  function balanceOf(address owner) external returns (uint256) {
    return balanceOf[owner];
  }

  function transfer(address «to», uint256 value) external returns (bool) {
    uint256 fromBalance = balanceOf[msg.sender];
    require(fromBalance >= value);
    balanceOf[msg.sender] = fromBalance - value;
    uint256 toBalance = balanceOf[«to»];
    uint256 newToBalance = (toBalance + value) as uint256;
    balanceOf[«to»] = newToBalance;
    emit Transfer(msg.sender, «to», value);
    return true;
  }

  function allowance(address owner, address spender) external returns (uint256) {
    return allowance[owner][spender];
  }
}

theorem contractSyntax_eq : contractSyntax = VyperERC20.erc20Contract := by rfl

end VyperERC20.Syntax
