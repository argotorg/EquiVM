import Examples.UniswapV2Pair.Spec
import Stele.Semantics
import Ethereum.Semantics

/-! Selector facts (keccak of each function signature). -/

open Stele Ethereum Ethereum.EVM

set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace UniswapV2Pair

/-! ## Selector facts

The Stele dispatcher computes selectors with `KEC`. The facts below tie the ABI signatures to
the selector bytes in the runtime dispatcher.
-/

/-- `keccak("swap(uint256,uint256,address,bytes)")[0:4] = 0x022c0d9f`. -/
theorem uniswapSwapSelectorBytes :
    (KEC (String.toByteArray (transitionSigStr UniswapV2Pair.swapTransition))).extract 0 4
      = ⟨#[0x02, 0x2c, 0x0d, 0x9f]⟩ := by
  have hsig : transitionSigStr UniswapV2Pair.swapTransition = "swap(uint256,uint256,address,bytes)" := by
    simp [Stele.transitionSigStr, ABI.printSignature, transitionSignature,
      UniswapV2Pair.swapTransition, legacyAddr, addr, uint256, uint256Int, ABI.abiToSigStr, ABI.elemToSigStr, ABI.intTypeToSigStr, show Nat.repr 256 = "256" by decide +kernel]
    decide +kernel
  rw [hsig]
  decide +kernel

/-- `keccak("name()")[0:4] = 0x06fdde03`. -/
theorem uniswapNameSelectorBytes :
    (KEC (String.toByteArray (transitionSigStr UniswapV2Pair.nameTransition))).extract 0 4
      = ⟨#[0x06, 0xfd, 0xde, 0x03]⟩ := by decide +kernel

/-- `keccak("getReserves()")[0:4] = 0x0902f1ac`. -/
theorem uniswapGetReservesSelectorBytes :
    (KEC (String.toByteArray (transitionSigStr UniswapV2Pair.getReservesTransition))).extract 0 4
      = ⟨#[0x09, 0x02, 0xf1, 0xac]⟩ := by decide +kernel

/-- `keccak("approve(address,uint256)")[0:4] = 0x095ea7b3`. -/
theorem uniswapApproveSelectorBytes :
    (KEC (String.toByteArray (transitionSigStr UniswapV2Pair.approveTransition))).extract 0 4
      = ⟨#[0x09, 0x5e, 0xa7, 0xb3]⟩ := by
  have hsig : transitionSigStr UniswapV2Pair.approveTransition = "approve(address,uint256)" := by
    simp [Stele.transitionSigStr, ABI.printSignature, transitionSignature,
      UniswapV2Pair.approveTransition, legacyAddr, addr, uint256, uint256Int, ABI.abiToSigStr, ABI.elemToSigStr, ABI.intTypeToSigStr, show Nat.repr 256 = "256" by decide +kernel]
    decide +kernel
  rw [hsig]
  decide +kernel

/-- `keccak("token0()")[0:4] = 0x0dfe1681`. -/
theorem uniswapToken0SelectorBytes :
    (KEC (String.toByteArray (transitionSigStr UniswapV2Pair.token0Transition))).extract 0 4
      = ⟨#[0x0d, 0xfe, 0x16, 0x81]⟩ := by decide +kernel

/-- `keccak("totalSupply()")[0:4] = 0x18160ddd`. -/
theorem uniswapTotalSupplySelectorBytes :
    (KEC (String.toByteArray (transitionSigStr UniswapV2Pair.totalSupplyTransition))).extract 0 4
      = ⟨#[0x18, 0x16, 0x0d, 0xdd]⟩ := by decide +kernel

/-- `keccak("transferFrom(address,address,uint256)")[0:4] = 0x23b872dd`. -/
theorem uniswapTransferFromSelectorBytes :
    (KEC (String.toByteArray (transitionSigStr UniswapV2Pair.transferFromTransition))).extract 0 4
      = ⟨#[0x23, 0xb8, 0x72, 0xdd]⟩ := by
  have hsig : transitionSigStr UniswapV2Pair.transferFromTransition = "transferFrom(address,address,uint256)" := by
    simp [Stele.transitionSigStr, ABI.printSignature, transitionSignature,
      UniswapV2Pair.transferFromTransition, legacyAddr, addr, uint256, uint256Int, ABI.abiToSigStr, ABI.elemToSigStr, ABI.intTypeToSigStr, show Nat.repr 256 = "256" by decide +kernel]
    decide +kernel
  rw [hsig]
  decide +kernel

/-- `keccak("PERMIT_TYPEHASH()")[0:4] = 0x30adf81f`. -/
theorem uniswapPermitTypehashSelectorBytes :
    (KEC (String.toByteArray (transitionSigStr UniswapV2Pair.permitTypehashTransition))).extract 0 4
      = ⟨#[0x30, 0xad, 0xf8, 0x1f]⟩ := by decide +kernel

/-- `keccak("decimals()")[0:4] = 0x313ce567`. -/
theorem uniswapDecimalsSelectorBytes :
    (KEC (String.toByteArray (transitionSigStr UniswapV2Pair.decimalsTransition))).extract 0 4
      = ⟨#[0x31, 0x3c, 0xe5, 0x67]⟩ := by decide +kernel

/-- `keccak("DOMAIN_SEPARATOR()")[0:4] = 0x3644e515`. -/
theorem uniswapDomainSeparatorSelectorBytes :
    (KEC (String.toByteArray (transitionSigStr UniswapV2Pair.domainSeparatorTransition))).extract 0 4
      = ⟨#[0x36, 0x44, 0xe5, 0x15]⟩ := by decide +kernel

/-- `keccak("initialize(address,address)")[0:4] = 0x485cc955`. -/
theorem uniswapInitializeSelectorBytes :
    (KEC (String.toByteArray (transitionSigStr UniswapV2Pair.initializeTransition))).extract 0 4
      = ⟨#[0x48, 0x5c, 0xc9, 0x55]⟩ := by
  have hsig : transitionSigStr UniswapV2Pair.initializeTransition = "initialize(address,address)" := by
    simp [Stele.transitionSigStr, ABI.printSignature, transitionSignature,
      UniswapV2Pair.initializeTransition, legacyAddr, addr, ABI.abiToSigStr, ABI.elemToSigStr]
    decide +kernel
  rw [hsig]
  decide +kernel

/-- `keccak("price0CumulativeLast()")[0:4] = 0x5909c0d5`. -/
theorem uniswapPrice0CumulativeLastSelectorBytes :
    (KEC (String.toByteArray (transitionSigStr UniswapV2Pair.price0CumulativeLastTransition))).extract 0 4
      = ⟨#[0x59, 0x09, 0xc0, 0xd5]⟩ := by decide +kernel

/-- `keccak("price1CumulativeLast()")[0:4] = 0x5a3d5493`. -/
theorem uniswapPrice1CumulativeLastSelectorBytes :
    (KEC (String.toByteArray (transitionSigStr UniswapV2Pair.price1CumulativeLastTransition))).extract 0 4
      = ⟨#[0x5a, 0x3d, 0x54, 0x93]⟩ := by decide +kernel

/-- `keccak("mint(address)")[0:4] = 0x6a627842`. -/
theorem uniswapMintSelectorBytes :
    (KEC (String.toByteArray (transitionSigStr UniswapV2Pair.mintTransition))).extract 0 4
      = ⟨#[0x6a, 0x62, 0x78, 0x42]⟩ := by
  have hsig : transitionSigStr UniswapV2Pair.mintTransition = "mint(address)" := by
    simp [Stele.transitionSigStr, ABI.printSignature, transitionSignature,
      UniswapV2Pair.mintTransition, legacyAddr, addr, ABI.abiToSigStr, ABI.elemToSigStr]
    decide +kernel
  rw [hsig]
  decide +kernel

/-- `keccak("balanceOf(address)")[0:4] = 0x70a08231`. -/
theorem uniswapBalanceOfSelectorBytes :
    (KEC (String.toByteArray (transitionSigStr UniswapV2Pair.balanceOfTransition))).extract 0 4
      = ⟨#[0x70, 0xa0, 0x82, 0x31]⟩ := by
  have hsig : transitionSigStr UniswapV2Pair.balanceOfTransition = "balanceOf(address)" := by
    simp [Stele.transitionSigStr, ABI.printSignature, transitionSignature,
      UniswapV2Pair.balanceOfTransition, legacyAddr, addr, ABI.abiToSigStr, ABI.elemToSigStr]
    decide +kernel
  rw [hsig]
  decide +kernel

/-- `keccak("kLast()")[0:4] = 0x7464fc3d`. -/
theorem uniswapKLastSelectorBytes :
    (KEC (String.toByteArray (transitionSigStr UniswapV2Pair.kLastTransition))).extract 0 4
      = ⟨#[0x74, 0x64, 0xfc, 0x3d]⟩ := by decide +kernel

/-- `keccak("nonces(address)")[0:4] = 0x7ecebe00`. -/
theorem uniswapNoncesSelectorBytes :
    (KEC (String.toByteArray (transitionSigStr UniswapV2Pair.noncesTransition))).extract 0 4
      = ⟨#[0x7e, 0xce, 0xbe, 0x00]⟩ := by
  have hsig : transitionSigStr UniswapV2Pair.noncesTransition = "nonces(address)" := by
    simp [Stele.transitionSigStr, ABI.printSignature, transitionSignature,
      UniswapV2Pair.noncesTransition, legacyAddr, addr, ABI.abiToSigStr, ABI.elemToSigStr]
    decide +kernel
  rw [hsig]
  decide +kernel

/-- `keccak("burn(address)")[0:4] = 0x89afcb44`. -/
theorem uniswapBurnSelectorBytes :
    (KEC (String.toByteArray (transitionSigStr UniswapV2Pair.burnTransition))).extract 0 4
      = ⟨#[0x89, 0xaf, 0xcb, 0x44]⟩ := by
  have hsig : transitionSigStr UniswapV2Pair.burnTransition = "burn(address)" := by
    simp [Stele.transitionSigStr, ABI.printSignature, transitionSignature,
      UniswapV2Pair.burnTransition, legacyAddr, addr, ABI.abiToSigStr, ABI.elemToSigStr]
    decide +kernel
  rw [hsig]
  decide +kernel

/-- `keccak("symbol()")[0:4] = 0x95d89b41`. -/
theorem uniswapSymbolSelectorBytes :
    (KEC (String.toByteArray (transitionSigStr UniswapV2Pair.symbolTransition))).extract 0 4
      = ⟨#[0x95, 0xd8, 0x9b, 0x41]⟩ := by decide +kernel

/-- `keccak("transfer(address,uint256)")[0:4] = 0xa9059cbb`. -/
theorem uniswapTransferSelectorBytes :
    (KEC (String.toByteArray (transitionSigStr UniswapV2Pair.transferTransition))).extract 0 4
      = ⟨#[0xa9, 0x05, 0x9c, 0xbb]⟩ := by
  have hsig : transitionSigStr UniswapV2Pair.transferTransition = "transfer(address,uint256)" := by
    simp [Stele.transitionSigStr, ABI.printSignature, transitionSignature,
      UniswapV2Pair.transferTransition, legacyAddr, addr, uint256, uint256Int, ABI.abiToSigStr, ABI.elemToSigStr, ABI.intTypeToSigStr, show Nat.repr 256 = "256" by decide +kernel]
    decide +kernel
  rw [hsig]
  decide +kernel

/-- `keccak("MINIMUM_LIQUIDITY()")[0:4] = 0xba9a7a56`. -/
theorem uniswapMinimumLiquiditySelectorBytes :
    (KEC (String.toByteArray (transitionSigStr UniswapV2Pair.minimumLiquidityTransition))).extract 0 4
      = ⟨#[0xba, 0x9a, 0x7a, 0x56]⟩ := by decide +kernel

/-- `keccak("skim(address)")[0:4] = 0xbc25cf77`. -/
theorem uniswapSkimSelectorBytes :
    (KEC (String.toByteArray (transitionSigStr UniswapV2Pair.skimTransition))).extract 0 4
      = ⟨#[0xbc, 0x25, 0xcf, 0x77]⟩ := by
  have hsig : transitionSigStr UniswapV2Pair.skimTransition = "skim(address)" := by
    simp [Stele.transitionSigStr, ABI.printSignature, transitionSignature,
      UniswapV2Pair.skimTransition, legacyAddr, addr, ABI.abiToSigStr, ABI.elemToSigStr]
    decide +kernel
  rw [hsig]
  decide +kernel

/-- `keccak("factory()")[0:4] = 0xc45a0155`. -/
theorem uniswapFactorySelectorBytes :
    (KEC (String.toByteArray (transitionSigStr UniswapV2Pair.factoryTransition))).extract 0 4
      = ⟨#[0xc4, 0x5a, 0x01, 0x55]⟩ := by decide +kernel

/-- `keccak("token1()")[0:4] = 0xd21220a7`. -/
theorem uniswapToken1SelectorBytes :
    (KEC (String.toByteArray (transitionSigStr UniswapV2Pair.token1Transition))).extract 0 4
      = ⟨#[0xd2, 0x12, 0x20, 0xa7]⟩ := by decide +kernel

/-- `keccak("permit(address,address,uint256,uint256,uint8,bytes32,bytes32)")[0:4] = 0xd505accf`. -/
theorem uniswapPermitSelectorBytes :
    (KEC (String.toByteArray (transitionSigStr UniswapV2Pair.permitTransition))).extract 0 4
      = ⟨#[0xd5, 0x05, 0xac, 0xcf]⟩ := by
  have hsig : transitionSigStr UniswapV2Pair.permitTransition = "permit(address,address,uint256,uint256,uint8,bytes32,bytes32)" := by
    simp [Stele.transitionSigStr, ABI.printSignature, transitionSignature,
      UniswapV2Pair.permitTransition, legacyAddr, addr, uint256, uint256Int, uint8, uint8Int, bytes32, bytes32Width, ABI.abiToSigStr, ABI.elemToSigStr, ABI.intTypeToSigStr, show Nat.repr 8 = "8" by decide +kernel, show Nat.repr 32 = "32" by decide +kernel, show Nat.repr 256 = "256" by decide +kernel]
    decide +kernel
  rw [hsig]
  decide +kernel

/-- `keccak("allowance(address,address)")[0:4] = 0xdd62ed3e`. -/
theorem uniswapAllowanceSelectorBytes :
    (KEC (String.toByteArray (transitionSigStr UniswapV2Pair.allowanceTransition))).extract 0 4
      = ⟨#[0xdd, 0x62, 0xed, 0x3e]⟩ := by
  have hsig : transitionSigStr UniswapV2Pair.allowanceTransition = "allowance(address,address)" := by
    simp [Stele.transitionSigStr, ABI.printSignature, transitionSignature,
      UniswapV2Pair.allowanceTransition, legacyAddr, addr, ABI.abiToSigStr, ABI.elemToSigStr]
    decide +kernel
  rw [hsig]
  decide +kernel

/-- `keccak("sync()")[0:4] = 0xfff6cae9`. -/
theorem uniswapSyncSelectorBytes :
    (KEC (String.toByteArray (transitionSigStr UniswapV2Pair.syncTransition))).extract 0 4
      = ⟨#[0xff, 0xf6, 0xca, 0xe9]⟩ := by decide +kernel

end UniswapV2Pair
