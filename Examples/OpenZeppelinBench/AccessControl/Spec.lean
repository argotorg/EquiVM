import Stele.Semantics
import Stele.SolidityLayout
import Stele.MetaSolidityLayout

/-!
# OpenZeppelin AccessControl benchmark spec

Stele specification for the concrete `AccessControlBench` wrapper.  The wrapper grants
`DEFAULT_ADMIN_ROLE` to `msg.sender` in its constructor.  Custom-error payloads are omitted;
storage effects, events, and return values are modelled.
-/

open Stele ABI Ethereum

namespace OpenZeppelinBench.AccessControl

def uint256Int : IntType := .uint ⟨256, by decide⟩
def bytes4Width : Fin 32 := ⟨3, by decide⟩
def bytes32Width : Fin 32 := ⟨31, by decide⟩

def addr : ABIType := .elem .address
def boolTy : ABIType := .elem .bool
def bytes4 : ABIType := .elem (.bytes bytes4Width)
def bytes32 : ABIType := .elem (.bytes bytes32Width)

def boolSt : StorageType := .elem .bool
def bytes32St : StorageType := .elem (.bytes bytes32Width)

def sender : Expr := .env .caller
def defaultAdminRole : Expr := .fixedBytesLit bytes32Width (List.replicate 32 0)
def ierc165Id : Expr := .fixedBytesLit bytes4Width [0x01, 0xff, 0xc9, 0xa7]
def iaccessControlId : Expr := .fixedBytesLit bytes4Width [0x79, 0x65, 0xdb, 0x0b]

def roleHasRoleRef (role account : Expr) : StorageRef :=
  { base := "_roles", steps := [.mindex role, .field "hasRole", .mindex account] }

def roleAdminRef (role : Expr) : StorageRef :=
  { base := "_roles", steps := [.mindex role, .field "adminRole"] }

def roleDataSt : StorageType :=
  .struct "RoleData" [("hasRole", .mapping .address boolSt), ("adminRole", bytes32St)]

def storageDecls : List StorageDecl :=
  [ { name := "_roles", ty := .mapping (.bytes bytes32Width) roleDataSt } ]

def roleDataStruct : StructDecl :=
  { name := "RoleData"
    fields :=
      [ { name := "hasRole", ty := .mapping .address boolSt },
        { name := "adminRole", ty := bytes32St } ] }

def mapSlot (key baseSlot : Ethereum.UInt256) : Ethereum.UInt256 :=
  Ethereum.uInt256OfByteArray (KEC (key.toByteArray ++ baseSlot.toByteArray))

def addSlot (slot : Ethereum.UInt256) (offset : Nat) : Ethereum.UInt256 :=
  EVM.word (slot.toNat + offset)

def roleDataSlot (role : KeyValue) : Ethereum.UInt256 :=
  mapSlot (keyValueToWord role) ⟨0⟩

def roleHasRoleSlot (role account : KeyValue) : Ethereum.UInt256 :=
  mapSlot (keyValueToWord account) (roleDataSlot role)

def roleAdminSlot (role : KeyValue) : Ethereum.UInt256 :=
  addSlot (roleDataSlot role) 1

def boolLoc (slot : Ethereum.UInt256) : StorageLoc :=
  { slot := slot, offset := 0, size := 1, hbound := by decide, type := .bool }

def bytes32Loc (slot : Ethereum.UInt256) : StorageLoc :=
  { slot := slot, offset := 0, size := 32, hbound := by decide, type := .bytes bytes32Width }

def storageLayout : StorageLayout :=
  solidityLayout! [[roleDataStruct]] [storageDecls]

@[simp] theorem storageLayout_hasRole (role account : KeyValue) :
    storageLayout { base := "_roles", steps := [.mindex role, .field "hasRole", .mindex account] }
      = some (.leaf (boolLoc (roleHasRoleSlot role account))) := by
  rfl

@[simp] theorem storageLayout_adminRole (role : KeyValue) :
    storageLayout { base := "_roles", steps := [.mindex role, .field "adminRole"] } =
      some (.leaf (bytes32Loc (roleAdminSlot role))) := by
  rfl

def defaultAdminRoleTransition : TransitionDecl :=
  { name := "DEFAULT_ADMIN_ROLE"
    params := []
    returnType := [bytes32]
    body :=
      [ .require (.binary .eq (.env .callvalue) (.intLit 0)),
        .return [defaultAdminRole] ] }

def supportsInterfaceTransition : TransitionDecl :=
  { name := "supportsInterface"
    params := [{ name := "interfaceId", ty := bytes4 }]
    returnType := [boolTy]
    body :=
      [ .require (.binary .eq (.env .callvalue) (.intLit 0)),
        .return [
          (.binary .or
            (.binary .eq (.var "interfaceId") iaccessControlId)
            (.binary .eq (.var "interfaceId") ierc165Id))] ] }

def hasRoleTransition : TransitionDecl :=
  { name := "hasRole"
    params := [{ name := "role", ty := bytes32 }, { name := "account", ty := addr }]
    returnType := [boolTy]
    body :=
      [ .require (.binary .eq (.env .callvalue) (.intLit 0)),
        .return [(.storage (roleHasRoleRef (.var "role") (.var "account")))] ] }

def getRoleAdminTransition : TransitionDecl :=
  { name := "getRoleAdmin"
    params := [{ name := "role", ty := bytes32 }]
    returnType := [bytes32]
    body :=
      [ .require (.binary .eq (.env .callvalue) (.intLit 0)),
        .return [(.storage (roleAdminRef (.var "role")))] ] }

def grantRoleTransition : TransitionDecl :=
  { name := "grantRole"
    params := [{ name := "role", ty := bytes32 }, { name := "account", ty := addr }]
    returnType := []
    body :=
      [ .require (.binary .eq (.env .callvalue) (.intLit 0)),
        .letDecl "adminRole" (some bytes32) (.storage (roleAdminRef (.var "role"))),
        .require (.storage (roleHasRoleRef (.var "adminRole") sender)),
        .ite
          (.unary .not (.storage (roleHasRoleRef (.var "role") (.var "account"))))
          [ .assign .storage (roleHasRoleRef (.var "role") (.var "account")) (.boolLit true),
            .emit "RoleGranted" [.var "role", .var "account", sender] ]
          [] ] }

def revokeRoleTransition : TransitionDecl :=
  { name := "revokeRole"
    params := [{ name := "role", ty := bytes32 }, { name := "account", ty := addr }]
    returnType := []
    body :=
      [ .require (.binary .eq (.env .callvalue) (.intLit 0)),
        .letDecl "adminRole" (some bytes32) (.storage (roleAdminRef (.var "role"))),
        .require (.storage (roleHasRoleRef (.var "adminRole") sender)),
        .ite
          (.storage (roleHasRoleRef (.var "role") (.var "account")))
          [ .assign .storage (roleHasRoleRef (.var "role") (.var "account")) (.boolLit false),
            .emit "RoleRevoked" [.var "role", .var "account", sender] ]
          [] ] }

def renounceRoleTransition : TransitionDecl :=
  { name := "renounceRole"
    params := [{ name := "role", ty := bytes32 }, { name := "callerConfirmation", ty := addr }]
    returnType := []
    body :=
      [ .require (.binary .eq (.env .callvalue) (.intLit 0)),
        .require (.binary .eq (.var "callerConfirmation") sender),
        .ite
          (.storage (roleHasRoleRef (.var "role") (.var "callerConfirmation")))
          [ .assign .storage (roleHasRoleRef (.var "role") (.var "callerConfirmation"))
              (.boolLit false),
            .emit "RoleRevoked" [.var "role", .var "callerConfirmation", sender] ]
          [] ] }

def constructorDecl : ConstructorDecl :=
  { params := []
    body :=
      [ .ite
          (.unary .not (.storage (roleHasRoleRef defaultAdminRole sender)))
          [ .assign .storage (roleHasRoleRef defaultAdminRole sender) (.boolLit true),
            .emit "RoleGranted" [defaultAdminRole, sender, sender] ]
          [] ] }

def events : List EventDecl :=
  [ { name := "RoleGranted"
      params := [⟨"role", bytes32, true⟩, ⟨"account", addr, true⟩, ⟨"sender", addr, true⟩] },
    { name := "RoleRevoked"
      params := [⟨"role", bytes32, true⟩, ⟨"account", addr, true⟩, ⟨"sender", addr, true⟩] } ]

def contract : ContractDecl :=
  { name := "AccessControlBench"
    storage := storageDecls
    ctor := constructorDecl
    structs := [roleDataStruct]
    events := events
    transitions :=
      [ defaultAdminRoleTransition,
        getRoleAdminTransition,
        grantRoleTransition,
        hasRoleTransition,
        renounceRoleTransition,
        revokeRoleTransition,
        supportsInterfaceTransition ] }

def config : Config :=
  { storageBackend := solidityStorageBackend storageLayout
    externalABI := defaultExternalCallABI
    selfDeployment := genSolidityConstructorDeployment contract.ctor.params }

end OpenZeppelinBench.AccessControl
