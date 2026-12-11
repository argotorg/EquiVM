import EVM.Types
import ABI.Types
import ABI.Encode
import Stele.Value
import Stele.Storage

namespace Stele
open ABI

/-! Shared Solidity storage-layout primitives. Compile-time layout generation lives in `Stele.MetaSolidityLayout`. -/

def elemTypeSoliditySize (t : ElemType) : Fin 33 :=
  match t with
  | .bool => 1
  | .address => 20
  | .int it => intTypeSize it
  | .fixed ft => fixedTypeSize ft
  | .bytes n => ⟨n+1, by omega⟩
  | .function => 24

def checkBytesPacked (slot : EVM.Word) (state : EVM.State) : Bool :=
  let slot := EVM.storageLoad state state.executionEnv.codeOwner slot
  (slot.val % 2) == 0

def solidityBytesDataBaseSlot (baseSlot : EVM.Word) : EVM.Word :=
  Ethereum.uInt256OfByteArray (Ethereum.KEC baseSlot.toByteArray)

def solidityBytesDataSlot (baseSlot : EVM.Word) (wordIndex : Nat) : EVM.Word :=
  solidityBytesDataBaseSlot baseSlot + Ethereum.UInt256.ofNat wordIndex

/-- Observe Solidity's short or long byte storage image without validating the header. -/
def solidityStorageBytesUnchecked (load : EVM.Word → EVM.Word) (slot : EVM.Word) : ByteArray :=
  let word := load slot
  if word.toNat % 2 = 0 then
    word.toByteArray.extract 0 (word.toNat % 256 / 2)
  else
    let length := (word.toNat - 1) / 2
    let start := solidityBytesDataBaseSlot slot
    let words := (List.range ((length + 31) / 32)).map fun k =>
      (load (start + Ethereum.UInt256.ofNat k)).toByteArray
    (words.foldl (· ++ ·) ByteArray.empty).extract 0 length

/-- ABI-encode constructor arguments and append them to the pure initialization bytecode. -/
def genSolidityConstructorDeployment (params : List Param) (pureInit : EVM.Bytes) (values : List Value) : Option EVM.Bytes := do
  let args ← ABI.encodeABIValues? (params.map Param.ty) values
  pureInit ++ args.toByteArray

end Stele
