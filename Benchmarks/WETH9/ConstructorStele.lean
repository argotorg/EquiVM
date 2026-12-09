import Benchmarks.WETH9.ScalarStorage
import Reasoning.WordArithmetic
import Benchmarks.WETH9.ConstructorClear
import Reasoning.SteleBody
import Reasoning.Constructor
import Stele.Refine


/-!
# WETH9 constructor — Stele side

The Stele constructor body is `nonpayable ++ [assign name, assign symbol, assign decimals]`.  On a
zero-value call it stores the two compact short strings (`name`/`symbol`) and the `decimals` byte;
on a nonzero-value call the leading `require(msg.value == 0)` reverts the whole body.
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory

section
set_option maxRecDepth 2000000
set_option maxHeartbeats 2000000
open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

namespace Benchmarks.WETH9

theorem weth9DecimalsStoreWord (w : UInt256) :
    UInt256.lor (UInt256.land w (UInt256.lnot ⟨255⟩)) ⟨18⟩ =
      UInt256.ofNat (18 + 256 * (w.toNat / 256)) := by
  apply u256_inj
  unfold UInt256.lor UInt256.land UInt256.toNat Fin.lor Fin.land
  change (Nat.lor ((Nat.land w.val.val (UInt256.lnot (⟨255⟩ : UInt256)).toNat) % UInt256.size) 18) %
      UInt256.size = (18 + 256 * (w.toNat / 256)) % UInt256.size
  have hlnot : (UInt256.lnot (⟨255⟩ : UInt256)).toNat = 2 ^ 256 - 2 ^ 8 := by decide
  rw [hlnot]
  change (Nat.lor ((Nat.land w.toNat (2 ^ 256 - 2 ^ 8)) % UInt256.size) 18) % UInt256.size =
      (18 + 256 * (w.toNat / 256)) % UInt256.size
  have hwlt : w.toNat < 2 ^ 256 := w.val.isLt
  have hland_lt : Nat.land w.toNat (2 ^ 256 - 2 ^ 8) < UInt256.size := by
    rw [natLandClearLow8 w.toNat hwlt]
    exact lt_of_le_of_lt (Nat.div_mul_le_self _ _) w.val.isLt
  rw [Nat.mod_eq_of_lt hland_lt, natLandClearLow8 w.toNat hwlt, show (256 : Nat) = 2 ^ 8 by
    norm_num,
    nat_lor_comm, nat_lor_shift_add 18 (w.toNat / 2 ^ 8) 8 (by norm_num),
    Nat.mul_comm (w.toNat / 2 ^ 8) (2 ^ 8)]

theorem weth9DecimalsStoreWord_toNat (w : UInt256) :
    (UInt256.lor (UInt256.land w (UInt256.lnot ⟨255⟩)) ⟨18⟩).toNat = 18 + 256 * (w.toNat / 256) :=
      by
  rw [weth9DecimalsStoreWord]
  refine ulit_toNat' _ ?_
  have hlt : w.toNat < 2 ^ 256 := w.val.isLt
  have hsz : UInt256.size = 2 ^ 256 := rfl
  have hdiv : w.toNat / 256 < 2 ^ 248 := by
    apply Nat.div_lt_of_lt_mul; rw [show 256 * 2 ^ 248 = 2 ^ 256 by norm_num]; omega
  omega

end Benchmarks.WETH9

end

namespace Benchmarks.WETH9

set_option maxRecDepth 4000000
set_option maxHeartbeats 4000000

/-! ## The `decimals` byte-0 store word -/


/-- The slot map after the `decimals` byte-0 store. -/
def weth9DecimalsSlots (s : SlotMap) : SlotMap :=
  s.store ⟨2⟩
    (UInt256.lor (UInt256.land (s.load ⟨2⟩) (UInt256.lnot ⟨255⟩)) ⟨18⟩)

theorem weth9DecimalsStore (s : SlotMap) :
    storageLocStore s (uint8Loc ⟨2⟩) (.int 18) = some (weth9DecimalsSlots s) := by
  unfold storageLocStore storageLocWriteWord uint8Loc weth9DecimalsSlots
  simp only [valueToWord, wordOfInt_nonneg 18 (by norm_num), bind, Option.bind, pure]
  have hslen := (EVM.Word.toBytesLEWithSizeProof (s.load ⟨2⟩)).2
  congr 2
  apply u256_inj
  show fromBytes'
      (List.take (0 : Fin 32).val _ ++ List.take (1 : Fin 33).val _
        ++ List.drop ((0 : Fin 32).val + (1 : Fin 33).val) _) =
        (UInt256.lor
          (UInt256.land (s.load ⟨2⟩)
            (UInt256.lnot ⟨255⟩)) ⟨18⟩).toNat
  rw [show (0 : Fin 32).val = 0 from rfl, show (1 : Fin 33).val = 1 from rfl,
    List.take_zero, List.nil_append]
  rw [show List.take 1 (EVM.Word.toBytesLEWithSizeProof (EVM.word (18 : Int).toNat)).1 = [18] by
    native_decide]
  rw [fromBytes'_append, fromBytes'_drop_wordLE]
  simp only [fromBytes']
  rw [weth9DecimalsStoreWord_toNat]
  simp only [List.length_cons, List.length_nil, Nat.zero_add, pow_one, Nat.mul_zero, Nat.add_zero,
    show (8 * 1 : Nat) = 8 from rfl, show (↑(UInt8.toFin 18) : Nat) = 18 from rfl,
    show (2 : Nat) ^ 8 = 256 from rfl]

/-! ## The compact-string (`bytes`/`string`) assignment -/

/-- A `bytes`/`string` storage assignment at a top-level slot resolves through the WETH9 write hook
    to the 0.5.16 clear-then-store on `slotIdx`. -/
theorem weth9SteleAssignBytes (evm : EVM.State) (frame : Frame) (slotRef : StorageRef)
    (slotIdx : UInt256) (bs : ByteArray)
    (hbase : frame.locals.get? slotRef.base = none)
    (her : evalStorageRef config frame evm slotRef = .ok { base := slotRef.base, steps := [] })
    (hty : storageTypeAt? frame.contract.storage { base := slotRef.base, steps := [] } = some .string)
    (hlen : storageLayoutRaw { base := slotRef.base, steps := [.length] } =
      some (.anchor slotIdx))
    (hsize : bs.size < 32) :
    assignStorageRef? config frame evm .storage slotRef (.bytes bs) =
      .ok (frame,
        evm.setStorage
          ((clearSolidityBytesDataWordsFrom evm.storage slotIdx 0
              (solidityBytesDataWordCount
                (weth9DecodeLenWord (evm.storage.load slotIdx)).toNat)).store
            slotIdx (solidityShortBytesWord bs))) := by
  have hbsl : weth9BytesBaseSlotAndLength? storageLayoutRaw { base := slotRef.base, steps := [] }
      evm.storage =
      .ok (slotIdx,
        (weth9DecodeLenWord (evm.storage.load slotIdx)).toNat) := by
    simp [weth9BytesBaseSlotAndLength?, hlen, weth9DecodeBytesLengthHeader_eq]
  have hbytes : weth9WriteBytesValue? storageLayoutRaw { base := slotRef.base, steps := [] } bs
      evm.storage =
      .ok ((clearSolidityBytesDataWordsFrom evm.storage slotIdx 0
          (solidityBytesDataWordCount
            (weth9DecodeLenWord (evm.storage.load slotIdx)).toNat)).store
        slotIdx (solidityShortBytesWord bs)) := by
    rw [weth9WriteBytesValue?, hbsl]
    simp only [hsize, ↓reduceIte]
  have hwrite : config.storageBackend.write { base := slotRef.base, steps := [] }
      .string (.bytes bs) evm.storage =
      .ok ((clearSolidityBytesDataWordsFrom evm.storage slotIdx 0
          (solidityBytesDataWordCount
            (weth9DecodeLenWord (evm.storage.load slotIdx)).toNat)).store
        slotIdx (solidityShortBytesWord bs)) := by
    simpa [config, storageLayout, weth9StorageBackend,
      solidityStateResultToEval] using congrArg solidityStateResultToEval hbytes
  rw [assignStorageRef?]
  simp only [resolveStorageRef?_ok hbase her hty, bind, EvalResult.bind, pure, hwrite]

/-! ## The Stele constructor final state -/

/-- The slot map after a compact-string write at `slotIdx`: clear the old data words, then store
    the short word. -/
def weth9StringSlots (s : SlotMap) (slotIdx : UInt256) (bs : ByteArray) : SlotMap :=
  (clearSolidityBytesDataWordsFrom s slotIdx 0
      (solidityBytesDataWordCount (weth9DecodeLenWord (s.load slotIdx)).toNat)).store
    slotIdx (solidityShortBytesWord bs)

/-- The same assignment on a threaded state. -/
theorem weth9SteleAssignBytesT {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (frame : Frame) (slotRef : StorageRef)
    (slotIdx : UInt256) (bs : ByteArray)
    (hbase : frame.locals.get? slotRef.base = none)
    (her : evalStorageRef config frame (evm₀.setStorage s) slotRef =
      .ok { base := slotRef.base, steps := [] })
    (hty : storageTypeAt? frame.contract.storage { base := slotRef.base, steps := [] } = some .string)
    (hlen : storageLayoutRaw { base := slotRef.base, steps := [.length] } =
      some (.anchor slotIdx))
    (hsize : bs.size < 32) :
    assignStorageRef? config frame (evm₀.setStorage s) .storage slotRef (.bytes bs) =
      .ok (frame,
        evm₀.setStorage (weth9StringSlots s slotIdx bs)) := by
  rw [weth9SteleAssignBytes _ frame slotRef slotIdx bs hbase her hty hlen hsize,
    storage_setStorage hex, setStorage_setStorage]
  rfl

/-- The slot map after `name = "Wrapped Ether"`. -/
def weth9NameSlots (s : SlotMap) : SlotMap :=
  weth9StringSlots s ⟨0⟩ (String.toByteArray "Wrapped Ether")

/-- The slot map after `symbol = "WETH"`. -/
def weth9SymbolSlots (s : SlotMap) : SlotMap :=
  weth9StringSlots s ⟨1⟩ (String.toByteArray "WETH")

/-- The slot map after the whole constructor body. -/
def weth9CtorSlots (s : SlotMap) : SlotMap :=
  weth9DecimalsSlots (weth9SymbolSlots (weth9NameSlots s))

/-! ## The constructor body executes / reverts -/

theorem weth9SteleCtorBodyReturns {evm₀ : EVM.State} (hex : CodeOwnerExists evm₀) (s : SlotMap)
    (hwv : evm₀.executionEnv.weiValue = ⟨0⟩) (hperm : evm₀.executionEnv.perm = true) :
    ExecTransitionBody config contract (evm₀.setStorage s) (∅ : Store)
      contract.ctor.body
      (.returned { contract := contract, locals := ∅ }
        (evm₀.setStorage (weth9CtorSlots s)) none) := by
  have hpT : ∀ s', (evm₀.setStorage s').executionEnv.perm = true := fun s' => by
    rw [setStorage_executionEnv]; exact hperm
  refine ExecFuncBody.execBlockOK ?_
  change ExecBlock config { contract := contract, locals := ∅ } (evm₀.setStorage s)
    (Stmt.require (.binary .eq (.env .callvalue) (.intLit 0)) ::
      Stmt.assign .storage nameRef (.bytesLit (String.toByteArray "Wrapped Ether")) ::
      Stmt.assign .storage symbolRef (.bytesLit (String.toByteArray "WETH")) ::
      Stmt.assign .storage decimalsRef (.intLit 18) :: []) _
  refine ExecBlock.consNormal
    (ExecStmt.requireTrue (evalCallvalueEq_true (by rw [setStorage_executionEnv]; exact hwv))) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (hpT s)) (value := .bytes (String.toByteArray "Wrapped Ether")) (by unfold evalExpr?; rfl)
      (weth9SteleAssignBytesT hex s { contract := contract, locals := ∅ } nameRef ⟨0⟩
        (String.toByteArray "Wrapped Ether")
        (by simp) (by simp [evalStorageRef, nameRef, EvalResult.bind, bind, pure])
        (by simp [storageTypeAt?, contract, storageDecls, nameRef]) rfl (by native_decide))) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (hpT _)) (value := .bytes (String.toByteArray "WETH")) (by unfold evalExpr?; rfl)
      (weth9SteleAssignBytesT hex (weth9NameSlots s)
        { contract := contract, locals := ∅ }
        symbolRef ⟨1⟩ (String.toByteArray "WETH")
        (by simp) (by simp [evalStorageRef, symbolRef, EvalResult.bind, bind, pure])
        (by simp [storageTypeAt?, contract, storageDecls, symbolRef]) rfl (by native_decide))) ?_
  refine ExecBlock.consNormal
    (ExecStmt.assign (hperm := Or.inr (hpT _)) (value := .int 18) (by unfold evalExpr?; rfl)
      (assignStorageRef_storage_scalar (hleaf := by simp [uint256St, uint8St]) (er := { base := "decimals", steps := [] })
        (ty := uint8St) (loc := uint8Loc ⟨2⟩)
        (by simp) (by simp [evalStorageRef, decimalsRef, EvalResult.bind, bind, pure])
        (by simp [storageTypeAt?, contract, storageDecls, uint8St]) rfl
        (storageLocStore_threaded hex (weth9DecimalsStore _)))) ?_
  exact ExecBlock.nil

theorem weth9SteleCtorExecSuccess

    {σ σ₀ : AccountMap} {g : UInt256} {A : Substate} {I : ExecutionEnv} {acc : Account}
    (hacc : σ.get? I.codeOwner = some acc)
    (hwv : I.weiValue = ⟨0⟩)
    (hperm : I.perm = true) :
    steleCtorExec config contract [] σ σ₀ g A I
      (.returned { contract := contract, locals := ∅ }
        ((initState σ σ₀ (Sat256.ofUInt256 g) A I).setStorage
          (weth9CtorSlots acc.storage)) none) := by
  refine steleCtorExec.intro
    (evmState := initState σ σ₀ (Sat256.ofUInt256 g) A I) (argsStore := ∅)
    rfl rfl ?_ ?_
  · simp [contract, constructorDecl]
  · have hb := weth9SteleCtorBodyReturns
      (codeOwnerExists_initState (σ₀ := σ₀) (g := Sat256.ofUInt256 g) (A := A) hacc)
      acc.storage (by simp only [initState]; exact hwv) (by simpa [initState] using hperm)
    rw [setStorage_initState_self hacc] at hb
    exact hb

theorem weth9SteleCtorExecReverts

    {σ σ₀ : AccountMap} {g : UInt256} {A : Substate} {I : ExecutionEnv}
    (hwv : I.weiValue ≠ ⟨0⟩) :
    steleCtorExec config contract [] σ σ₀ g A I .reverted := by
  refine steleCtorExec.intro
    (evmState := initState σ σ₀ (Sat256.ofUInt256 g) A I) (argsStore := ∅)
    rfl rfl ?_ ?_
  · simp [contract, constructorDecl]
  · exact bodyReverts_nonPayable (by simp only [initState]; exact hwv)

end Benchmarks.WETH9
