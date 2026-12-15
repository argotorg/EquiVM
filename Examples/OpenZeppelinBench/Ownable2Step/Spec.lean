import Stele.Semantics
import Stele.SolidityLayout
import Stele.MetaSolidityLayout

/-!
# OpenZeppelin Ownable2Step benchmark spec

Stele specification for the concrete `Ownable2StepBench` wrapper.  The deployed runtime has the
OpenZeppelin `Ownable2Step` storage shape: `_owner` in slot 0 and `_pendingOwner` in slot 1.
-/

open Stele ABI

namespace OpenZeppelinBench.Ownable2Step

def addr : ABIType := .elem .address
def addrSt : StorageType := .elem .address

def sender : Expr := .env .caller
def zeroAddr : Expr := .cast (.intLit 0) addrSt

def ownerRef : StorageRef := { base := "_owner" }
def pendingOwnerRef : StorageRef := { base := "_pendingOwner" }

def storageDecls : List StorageDecl :=
  [ { name := "_owner", ty := addrSt },
    { name := "_pendingOwner", ty := addrSt } ]

def addrLoc (slot : Ethereum.UInt256) : StorageLoc :=
  { slot := slot, offset := 0, size := 20, hbound := by decide, type := .address }

def storageLayout : StorageLayout :=
  solidityLayout! [([] : List StructDecl)] [storageDecls]

def ownerTransition : TransitionDecl :=
  { name := "owner"
    params := []
    returnType := [addr]
    body :=
      [ .require (.binary .eq (.env .callvalue) (.intLit 0)),
        .return [(.storage ownerRef)] ] }

def pendingOwnerTransition : TransitionDecl :=
  { name := "pendingOwner"
    params := []
    returnType := [addr]
    body :=
      [ .require (.binary .eq (.env .callvalue) (.intLit 0)),
        .return [(.storage pendingOwnerRef)] ] }

def transferOwnershipTransition : TransitionDecl :=
  { name := "transferOwnership"
    params := [{ name := "newOwner", ty := addr }]
    returnType := []
    body :=
      [ .require (.binary .eq (.env .callvalue) (.intLit 0)),
        .require (.binary .eq (.storage ownerRef) sender),
        .assign .storage pendingOwnerRef (.var "newOwner"),
        .emit "OwnershipTransferStarted" [.storage ownerRef, .var "newOwner"] ] }

def acceptOwnershipTransition : TransitionDecl :=
  { name := "acceptOwnership"
    params := []
    returnType := []
    body :=
      [ .require (.binary .eq (.env .callvalue) (.intLit 0)),
        .require (.binary .eq (.storage pendingOwnerRef) sender),
        .assign .storage pendingOwnerRef zeroAddr,
        .letDecl "oldOwner" (some addr) (.storage ownerRef),
        .assign .storage ownerRef sender,
        .emit "OwnershipTransferred" [.var "oldOwner", sender] ] }

def renounceOwnershipTransition : TransitionDecl :=
  { name := "renounceOwnership"
    params := []
    returnType := []
    body :=
      [ .require (.binary .eq (.env .callvalue) (.intLit 0)),
        .require (.binary .eq (.storage ownerRef) sender),
        .assign .storage pendingOwnerRef zeroAddr,
        .letDecl "oldOwner" (some addr) (.storage ownerRef),
        .assign .storage ownerRef zeroAddr,
        .emit "OwnershipTransferred" [.var "oldOwner", zeroAddr] ] }

def constructorDecl : ConstructorDecl :=
  { params := [{ name := "initialOwner", ty := addr }]
    body :=
      [ .require (.binary .ne (.var "initialOwner") zeroAddr),
        .letDecl "oldOwner" (some addr) (.storage ownerRef),
        .assign .storage ownerRef (.var "initialOwner"),
        .emit "OwnershipTransferred" [.var "oldOwner", .var "initialOwner"] ] }

/-- The events of `Ownable.sol` and `Ownable2Step.sol`. -/
def events : List EventDecl :=
  [ { name := "OwnershipTransferred"
      params := [ { name := "previousOwner", ty := addr, indexed := true },
                  { name := "newOwner", ty := addr, indexed := true } ] },
    { name := "OwnershipTransferStarted"
      params := [ { name := "previousOwner", ty := addr, indexed := true },
                  { name := "newOwner", ty := addr, indexed := true } ] } ]

def contract : ContractDecl :=
  { name := "Ownable2StepBench"
    storage := storageDecls
    ctor := constructorDecl
    transitions :=
      [ acceptOwnershipTransition,
        ownerTransition,
        pendingOwnerTransition,
        renounceOwnershipTransition,
        transferOwnershipTransition ]
    events := events }

def config : Config :=
  { storageBackend := solidityStorageBackend storageLayout
    externalABI := defaultExternalCallABI
    selfDeployment := genSolidityConstructorDeployment contract.ctor.params }

end OpenZeppelinBench.Ownable2Step
