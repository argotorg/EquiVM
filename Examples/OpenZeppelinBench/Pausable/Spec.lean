import Stele.Semantics
import Stele.SolidityLayout
import Stele.MetaSolidityLayout

/-!
# OpenZeppelin Pausable benchmark spec

Stele specification for `PausableBench`, a concrete wrapper around the abstract OpenZeppelin
`Pausable` utility.
-/

open Stele ABI

namespace OpenZeppelinBench.Pausable

def addr : ABIType := .elem .address
def boolTy : ABIType := .elem .bool
def boolSt : StorageType := .elem .bool

def sender : Expr := .env .caller

def pausedRef : StorageRef := { base := "_paused" }

def storageDecls : List StorageDecl :=
  [ { name := "_paused", ty := boolSt } ]

def boolLoc (slot : Ethereum.UInt256) : StorageLoc :=
  { slot := slot, offset := 0, size := 1, hbound := by decide, type := .bool }

def storageLayout : StorageLayout :=
  solidityLayout! [([] : List StructDecl)] [storageDecls]

def pausedTransition : TransitionDecl :=
  { name := "paused"
    params := []
    returnType := [boolTy]
    body :=
      [ .require (.binary .eq (.env .callvalue) (.intLit 0)),
        .return [(.storage pausedRef)] ] }

def pauseTransition : TransitionDecl :=
  { name := "pause"
    params := []
    returnType := []
    body :=
      [ .require (.binary .eq (.env .callvalue) (.intLit 0)),
        .require (.unary .not (.storage pausedRef)),
        .assign .storage pausedRef (.boolLit true),
        .emit "Paused" [sender] ] }

def unpauseTransition : TransitionDecl :=
  { name := "unpause"
    params := []
    returnType := []
    body :=
      [ .require (.binary .eq (.env .callvalue) (.intLit 0)),
        .require (.storage pausedRef),
        .assign .storage pausedRef (.boolLit false),
        .emit "Unpaused" [sender] ] }

def guardedWhenNotPausedTransition : TransitionDecl :=
  { name := "guardedWhenNotPaused"
    params := []
    returnType := [boolTy]
    body :=
      [ .require (.binary .eq (.env .callvalue) (.intLit 0)),
        .require (.unary .not (.storage pausedRef)),
        .return [(.boolLit true)] ] }

def guardedWhenPausedTransition : TransitionDecl :=
  { name := "guardedWhenPaused"
    params := []
    returnType := [boolTy]
    body :=
      [ .require (.binary .eq (.env .callvalue) (.intLit 0)),
        .require (.storage pausedRef),
        .return [(.boolLit true)] ] }

def constructorDecl : ConstructorDecl :=
  { params := []
    body := [ .assign .storage pausedRef (.boolLit false) ] }

/-- The events of `Pausable.sol`. -/
def events : List EventDecl :=
  [ { name := "Paused", params := [{ name := "account", ty := addr }] },
    { name := "Unpaused", params := [{ name := "account", ty := addr }] } ]

def contract : ContractDecl :=
  { name := "PausableBench"
    storage := storageDecls
    ctor := constructorDecl
    transitions :=
      [ guardedWhenNotPausedTransition,
        guardedWhenPausedTransition,
        pauseTransition,
        pausedTransition,
        unpauseTransition ]
    events := events }

def config : Config :=
  { storageBackend := solidityStorageBackend storageLayout
    externalABI := defaultExternalCallABI
    selfDeployment := genSolidityConstructorDeployment contract.ctor.params }

end OpenZeppelinBench.Pausable
