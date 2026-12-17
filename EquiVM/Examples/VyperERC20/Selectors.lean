import EquiVM.Examples.VyperERC20.Spec
import EquiVM.Examples.ERC20.Selectors
import Stele.Semantics
import Ethereum.Semantics

/-! Selector facts (keccak of each function signature). -/

open Stele Ethereum Ethereum.EVM

theorem vyperERC20ApproveSelectorBytes :
    (KEC (String.toByteArray (Stele.transitionSigStr ERC20.approveTransition))).extract 0 4
      = ⟨#[0x09, 0x5e, 0xa7, 0xb3]⟩ := erc20ApproveSelectorBytes

theorem vyperERC20TotalSupplySelectorBytes :
    (KEC (String.toByteArray (Stele.transitionSigStr ERC20.totalSupplyTransition))).extract 0 4
      = ⟨#[0x18, 0x16, 0x0d, 0xdd]⟩ := erc20TotalSupplySelectorBytes

theorem vyperERC20TransferFromSelectorBytes :
    (KEC (String.toByteArray (Stele.transitionSigStr VyperERC20.transferFromTransition))).extract 0 4
      = ⟨#[0x23, 0xb8, 0x72, 0xdd]⟩ := erc20TransferFromSelectorBytes

theorem vyperERC20BalanceOfSelectorBytes :
    (KEC (String.toByteArray (Stele.transitionSigStr ERC20.balanceOfTransition))).extract 0 4
      = ⟨#[0x70, 0xa0, 0x82, 0x31]⟩ := erc20BalanceOfSelectorBytes

theorem vyperERC20TransferSelectorBytes :
    (KEC (String.toByteArray (Stele.transitionSigStr VyperERC20.transferTransition))).extract 0 4
      = ⟨#[0xa9, 0x05, 0x9c, 0xbb]⟩ := erc20TransferSelectorBytes

theorem vyperERC20AllowanceSelectorBytes :
    (KEC (String.toByteArray (Stele.transitionSigStr ERC20.allowanceTransition))).extract 0 4
      = ⟨#[0xdd, 0x62, 0xed, 0x3e]⟩ := erc20AllowanceSelectorBytes
