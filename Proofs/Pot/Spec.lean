import Proofs.CallDepth.Stele
import Proofs.Pot.Invariant
import Benchmarks.Dss.Pot.Correct

/-!
# Pot — every run of the specification preserves `Pie = Σ pie[u]`

`pot_spec_preserves`: whatever the Stele dispatcher returns for a call to the Pot, the returned
account map satisfies the invariant if the initial one did — provided the external calls the body
makes (`vat.move`, `vat.suck`) preserve it (`CallDepth.SpecPreserves`).  The code of `vat` is not
known: it may call back into the Pot.  `Proofs.Pot.Bytecode` discharges that proviso by induction
on the call depth.

How each function is handled:

* `join` and `exit` write `pie[msg.sender]` and `Pie`.  Their bodies are taken apart statement by
  statement up to the second write (`join_block`, `exit_block`); the two written values differ from
  the old ones by the same amount, so the invariant holds again before `vat.move` is called.
* `rely` and `deny` write `wards[guy]`, which is not a `pie` slot.
* Every other function assigns only `dsr`, `chi`, `vow`, `rho` and `live`, or nothing.  They are
  covered by one rule (`CallDepth.ExecFuncBody.effects`): those slots are not `pie` slots, and the
  external call preserves the invariant by hypothesis.

`pot_ctor_establishes`: the constructor writes `wards[msg.sender]`, `vat`, `dsr`, `chi`, `rho` and
`live`, so it keeps the invariant of the storage it starts from (an empty one, at deployment).
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory CallDepth

namespace Benchmarks.Dss.Pot

variable {fork : Ethereum.Fork}

/-- The invariant as a property of the storage of the Pot account. -/
def PotInv (st : Storage) : Prop :=
  SlotsInv (fun k => st.getD k ⟨0⟩)

/-- The names of the storage variables. No local variable of the specification has one. -/
def storageNames : List Ident :=
  ["wards", "pie", "Pie", "dsr", "chi", "vat", "vow", "rho", "live"]

/-- The storage variables other than `pie`, `Pie` and `wards`: an assignment to one of them is a
write to one of the fixed slots `3 … 8`. -/
def OtherRef (ref : StorageRef) : Prop :=
  ref = dsrRef ∨ ref = chiRef ∨ ref = vowRef ∨ ref = rhoRef ∨ ref = liveRef ∨ ref = vatRef

section Rules

variable {a : AccountAddress} {code : ByteArray} {I : ExecutionEnv}

/-- The state of a run of the Pot in the account `a`: the environment is that of the call, and the
account map satisfies the invariant. -/
def Ok (a : AccountAddress) (code : ByteArray) (I : ExecutionEnv) (evm : EVM.State) : Prop :=
  evm.executionEnv = I ∧ Holds a code PotInv evm.accountMap

theorem Ok.slotsInv {evm : EVM.State} (h : Ok a code I evm) :
    SlotsInv (slotsOf evm.accountMap a) :=
  h.2.2

/-- `Ok` after a write to one slot of the Pot. -/
theorem Ok.storageStore (hcode0 : code.size ≠ 0) (howner : I.codeOwner = a) {evm : EVM.State}
    (h : Ok a code I evm) (k w : UInt256)
    (hinv : SlotsInv (Function.update (slotsOf evm.accountMap a) k w)) :
    Ok a code I (Stele.EVM.storageStore evm evm.executionEnv.codeOwner k w) := by
  have hco : evm.executionEnv.codeOwner = a := by rw [h.1, howner]
  rw [hco]
  exact ⟨(storageStore_executionEnv evm a k w).trans h.1,
    holds_storageStore (S := SlotsInv) hcode0 k w h.2 hinv⟩

/-- An assignment to `dsr`, `chi`, `vow`, `rho`, `live` or `vat` is a write to a fixed slot. -/
theorem assign_otherRef {stele stele' : Frame} {evm evm' : EVM.State} {ref : StorageRef}
    {value : Value} (hc : stele.contract = contract) (hns : NoShadow storageNames stele.locals)
    (href : OtherRef ref)
    (h : assignStorageRef? config stele evm .storage ref value = .ok (stele', evm')) :
    ∃ k w : UInt256, k.toNat ≤ 8 ∧ k ≠ (⟨2⟩ : UInt256) ∧
      evm' = Stele.EVM.storageStore evm evm.executionEnv.codeOwner k w := by
  have hty : ∀ {er : EvaledStorageRef} {ty : StorageType},
      storageTypeAt? contract.storage er = some ty →
        storageTypeAt? stele.contract.storage er = some ty := fun h => by rw [hc]; exact h
  rcases href with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨-, w, rfl⟩ := assignStorageRef_storage_scalar_inv (layout := storageLayout)
      (er := ({ base := "dsr", steps := [] } : EvaledStorageRef)) (ty := uint256St)
      (loc := wordLoc ⟨3⟩) (hns "dsr" (by simp [storageNames]))
      (by simp [dsrRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
      (hty (by simp [storageTypeAt?, contract, storageDecls, uint256St])) rfl rfl
      (Or.inl ⟨_, rfl⟩) h
    exact ⟨⟨3⟩, w, by decide, by decide, rfl⟩
  · obtain ⟨-, w, rfl⟩ := assignStorageRef_storage_scalar_inv (layout := storageLayout)
      (er := ({ base := "chi", steps := [] } : EvaledStorageRef)) (ty := uint256St)
      (loc := wordLoc ⟨4⟩) (hns "chi" (by simp [storageNames]))
      (by simp [chiRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
      (hty (by simp [storageTypeAt?, contract, storageDecls, uint256St])) rfl rfl
      (Or.inl ⟨_, rfl⟩) h
    exact ⟨⟨4⟩, w, by decide, by decide, rfl⟩
  · obtain ⟨-, w, rfl⟩ := assignStorageRef_storage_scalar_inv (layout := storageLayout)
      (er := ({ base := "vow", steps := [] } : EvaledStorageRef)) (ty := addrSt)
      (loc := addrLoc ⟨6⟩) (hns "vow" (by simp [storageNames]))
      (by simp [vowRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
      (hty (by simp [storageTypeAt?, contract, storageDecls, addrSt])) rfl rfl
      (Or.inl ⟨_, rfl⟩) h
    exact ⟨⟨6⟩, w, by decide, by decide, rfl⟩
  · obtain ⟨-, w, rfl⟩ := assignStorageRef_storage_scalar_inv (layout := storageLayout)
      (er := ({ base := "rho", steps := [] } : EvaledStorageRef)) (ty := uint256St)
      (loc := wordLoc ⟨7⟩) (hns "rho" (by simp [storageNames]))
      (by simp [rhoRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
      (hty (by simp [storageTypeAt?, contract, storageDecls, uint256St])) rfl rfl
      (Or.inl ⟨_, rfl⟩) h
    exact ⟨⟨7⟩, w, by decide, by decide, rfl⟩
  · obtain ⟨-, w, rfl⟩ := assignStorageRef_storage_scalar_inv (layout := storageLayout)
      (er := ({ base := "live", steps := [] } : EvaledStorageRef)) (ty := uint256St)
      (loc := wordLoc ⟨8⟩) (hns "live" (by simp [storageNames]))
      (by simp [liveRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
      (hty (by simp [storageTypeAt?, contract, storageDecls, uint256St])) rfl rfl
      (Or.inl ⟨_, rfl⟩) h
    exact ⟨⟨8⟩, w, by decide, by decide, rfl⟩
  · obtain ⟨-, w, rfl⟩ := assignStorageRef_storage_scalar_inv (layout := storageLayout)
      (er := ({ base := "vat", steps := [] } : EvaledStorageRef)) (ty := addrSt)
      (loc := addrLoc ⟨5⟩) (hns "vat" (by simp [storageNames]))
      (by simp [vatRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
      (hty (by simp [storageTypeAt?, contract, storageDecls, addrSt])) rfl rfl
      (Or.inl ⟨_, rfl⟩) h
    exact ⟨⟨5⟩, w, by decide, by decide, rfl⟩

/-- The calldata of the Pot's external calls (`move`, `suck`) is 100 bytes long. -/
theorem encode_size {name : Ident} {args : List Value} {calldata : EVM.Bytes}
    (h : config.externalABI.encode? name args = some calldata) :
    calldata.size < UInt256.size := by
  have helems : ∀ ty ∈ [addr, addr, uint256], ∃ t, ty = ABIType.elem t := by
    intro ty hty
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hty
    rcases hty with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  have h' : potExternalABI.encode? name args = some calldata := h
  unfold potExternalABI at h'
  simp only at h'
  split at h'
  · have hsize := encodeCallWithSelector?_size helems h'
    have hsel : vatMoveSelector.size = 4 := rfl
    rw [hsize, hsel]
    decide
  · split at h'
    · have hsize := encodeCallWithSelector?_size helems h'
      have hsel : vatSuckSelector.size = 4 := rfl
      rw [hsize, hsel]
      decide
    · cases h'

/-- The rules of `CallDepth.ExecStmt.effects` for the Pot: a body that assigns only `dsr`, `chi`,
`vow`, `rho`, `live` and `vat` keeps `Ok`, if the calls one level deeper preserve the invariant. -/
theorem rules (ha : SlotAssumptions) (hcode0 : code.size ≠ 0) (howner : I.codeOwner = a)
    (hrely : CallsPreserve a code PotInv (I.depth.val + 1)) :
    EffectRules fork config contract storageNames OtherRef NoRaw
      (fun evm evm' => Ok a code I evm → Ok a code I evm') where
  refl _ h := h
  trans h₁ h₂ h := h₂ (h₁ h)
  assign hc hns href h hok := by
    obtain ⟨k, w, hk8, hk2, rfl⟩ := assign_otherRef hc hns href h
    exact hok.storageStore hcode0 howner k w (hok.slotsInv.update_fixed ha w hk8 hk2)
  typedCall := by
    intro evm target name value args z evm' out perm h hok
    have hrely' : CallsPreserve a code PotInv (evm.executionEnv.depth.val + 1) := by
      rw [hok.1]; exact hrely
    obtain ⟨hholds, henv⟩ :=
      typedCallViaEVM_preserves hrely' (fun _ henc => encode_size henc) hok.2 h
    exact ⟨henv.trans hok.1, hholds⟩
  rawCall := fun _ hD _ _ => hD.elim

end Rules

/-! ## Which bodies assign which storage variables

`Effects contract storageNames W NoRaw body`: the body assigns storage only through references in `W`,
and binds no local with the name of a storage variable.  The internal functions (`_add`, `_sub`,
`_mul`, `_rmul`, `_rpow`) assign no storage at all. -/

section Bodies

variable {W : StorageRef → Prop}

theorem lookup_add : lookupCallable? contract "_add" = some addFunction.toCallable := by
  simp [lookupCallable?, lookupFunction?, contract, functions, addFunction]

theorem lookup_sub : lookupCallable? contract "_sub" = some subFunction.toCallable := by
  simp [lookupCallable?, lookupFunction?, contract, functions, addFunction, subFunction]

theorem lookup_mul : lookupCallable? contract "_mul" = some mulFunction.toCallable := by
  simp [lookupCallable?, lookupFunction?, contract, functions, addFunction, subFunction,
    mulFunction]

theorem lookup_rmul : lookupCallable? contract "_rmul" = some rmulFunction.toCallable := by
  simp [lookupCallable?, lookupFunction?, contract, functions, addFunction, subFunction,
    mulFunction, rmulFunction]

theorem lookup_rpow : lookupCallable? contract "_rpow" = some rpowFunction.toCallable := by
  simp [lookupCallable?, lookupFunction?, contract, functions, addFunction, subFunction,
    mulFunction, rmulFunction, rpowFunction]

theorem effects_checkedAdd {name : Ident} {x y : Expr} (h : name ∉ storageNames) :
    EffectsBlock contract storageNames W NoRaw (checkedAddUintInto name x y) :=
  .cons (.letDecl h) (.cons .require .nil)

theorem effects_checkedSub {name : Ident} {x y : Expr} (h : name ∉ storageNames) :
    EffectsBlock contract storageNames W NoRaw (checkedSubUintInto name x y) :=
  .cons (.letDecl h) (.cons .require .nil)

theorem effects_checkedMul {name : Ident} {x y : Expr} (h : name ∉ storageNames) :
    EffectsBlock contract storageNames W NoRaw (checkedMulUintInto name x y) :=
  .cons (.letDecl h) (.cons .require .nil)

theorem effects_nonpayable : EffectsBlock contract storageNames W NoRaw nonpayable :=
  .cons .require .nil

theorem effects_auth : EffectsBlock contract storageNames W NoRaw auth :=
  .cons .require .nil

theorem effects_call_add {args : List Expr} {retVar : Ident} (hret : retVar ∉ storageNames) :
    Effects contract storageNames W NoRaw (.internalCall "_add" args retVar) :=
  .internalCall hret
    (fun callee h => by
      rw [lookup_add] at h; cases h
      simp [FunctionDecl.toCallable, addFunction, storageNames])
    (fun callee h => by
      rw [lookup_add] at h; cases h
      exact (effects_checkedAdd (by simp [storageNames])).append (.cons .return .nil))

theorem effects_call_sub {args : List Expr} {retVar : Ident} (hret : retVar ∉ storageNames) :
    Effects contract storageNames W NoRaw (.internalCall "_sub" args retVar) :=
  .internalCall hret
    (fun callee h => by
      rw [lookup_sub] at h; cases h
      simp [FunctionDecl.toCallable, subFunction, storageNames])
    (fun callee h => by
      rw [lookup_sub] at h; cases h
      exact (effects_checkedSub (by simp [storageNames])).append (.cons .return .nil))

theorem effects_call_mul {args : List Expr} {retVar : Ident} (hret : retVar ∉ storageNames) :
    Effects contract storageNames W NoRaw (.internalCall "_mul" args retVar) :=
  .internalCall hret
    (fun callee h => by
      rw [lookup_mul] at h; cases h
      simp [FunctionDecl.toCallable, mulFunction, storageNames])
    (fun callee h => by
      rw [lookup_mul] at h; cases h
      exact (effects_checkedMul (by simp [storageNames])).append (.cons .return .nil))

theorem effects_call_rmul {args : List Expr} {retVar : Ident} (hret : retVar ∉ storageNames) :
    Effects contract storageNames W NoRaw (.internalCall "_rmul" args retVar) :=
  .internalCall hret
    (fun callee h => by
      rw [lookup_rmul] at h; cases h
      simp [FunctionDecl.toCallable, rmulFunction, storageNames])
    (fun callee h => by
      rw [lookup_rmul] at h; cases h
      exact .cons (effects_call_mul (by simp [storageNames]))
        (.cons .assignLocal (.cons .return .nil)))

theorem effects_rpowLoopBody : EffectsBlock contract storageNames W NoRaw rpowLoopBody :=
  ((effects_checkedMul (by simp [storageNames])).append
    (effects_checkedAdd (by simp [storageNames]))).append
    (.cons .assignLocal
      (.cons
        (.ite
          (((effects_checkedMul (by simp [storageNames])).append
            (effects_checkedAdd (by simp [storageNames]))).append (.cons .assignLocal .nil))
          .nil)
        (.cons .assignLocal .nil)))

theorem effects_call_rpow {args : List Expr} {retVar : Ident} (hret : retVar ∉ storageNames) :
    Effects contract storageNames W NoRaw (.internalCall "_rpow" args retVar) :=
  .internalCall hret
    (fun callee h => by
      rw [lookup_rpow] at h; cases h
      simp [FunctionDecl.toCallable, rpowFunction, storageNames])
    (fun callee h => by
      rw [lookup_rpow] at h; cases h
      exact .cons
        (.ite (.cons (.ite (.cons .return .nil) (.cons .return .nil)) .nil)
          (.cons (.letDecl (by simp [storageNames]))
            (.cons (.letDecl (by simp [storageNames]))
              (.cons .assignLocal
                (.cons (.while effects_rpowLoopBody) (.cons .return .nil))))))
        .nil)

theorem effects_checkedExternalCall {receiver : Expr} {name : Ident} {eth : Expr}
    {args : List Expr} {retVar : Ident} {perm : Bool} (hret : retVar ∉ storageNames) :
    EffectsBlock contract storageNames W NoRaw
      (checkedExternalCallStmts receiver name eth args retVar perm) :=
  .cons .require (.cons (.externalCall hret) .nil)

/-- A getter: `require(msg.value == 0); return …`. -/
theorem effects_getter {e : Expr} :
    EffectsBlock contract storageNames W NoRaw (nonpayable ++ [ .return [e] ]) :=
  effects_nonpayable.append (.cons .return .nil)

theorem effects_cage : EffectsBlock contract storageNames OtherRef NoRaw cageTransition.body :=
  (effects_nonpayable.append effects_auth).append
    (.cons (.assignStorage (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      (.cons (.assignStorage (Or.inl rfl)) .nil))

theorem effects_fileDsr : EffectsBlock contract storageNames OtherRef NoRaw fileDsrTransition.body :=
  (effects_nonpayable.append effects_auth).append
    (.cons .require (.cons .require
      (.cons (.ite (.cons (.assignStorage (Or.inl rfl)) .nil) (.cons .require .nil)) .nil)))

theorem effects_fileVow : EffectsBlock contract storageNames OtherRef NoRaw fileVowTransition.body :=
  (effects_nonpayable.append effects_auth).append
    (.cons (.ite (.cons (.assignStorage (Or.inr (Or.inr (Or.inl rfl)))) .nil)
      (.cons .require .nil)) .nil)

theorem effects_drip : EffectsBlock contract storageNames OtherRef NoRaw dripTransition.body :=
  ((effects_nonpayable.append
    (.cons .require
      (.cons (effects_call_rpow (by simp [storageNames]))
        (.cons (effects_call_rmul (by simp [storageNames]))
          (.cons (effects_call_sub (by simp [storageNames]))
            (.cons (.assignStorage (Or.inr (Or.inl rfl)))
              (.cons (.assignStorage (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
                (.cons (effects_call_mul (by simp [storageNames])) .nil)))))))).append
    (effects_checkedExternalCall (by simp [storageNames]))).append
    (.cons .return .nil)

/-- The end of `join` and of `exit`, after the two writes: `rad = _mul(chi, wad)` and the call to
`vat.move`. -/
theorem effects_moveTail {args : List Expr} :
    EffectsBlock contract storageNames W NoRaw
      ([ .internalCall "_mul" [.storage chiRef, .var "wad"] "rad" ] ++
        checkedExternalCallStmts (.storage vatRef) "move" (.intLit 0) args "_moveRet") :=
  .cons (effects_call_mul (by simp [storageNames]))
    (effects_checkedExternalCall (by simp [storageNames]))

end Bodies

/-! ## `join` and `exit` -/

section JoinExit

/-- A variable evaluates to the value it is bound to. -/
theorem evalExpr_var_ok {fr : Frame} {evm : EVM.State} {name : Ident} {v : Value}
    (h : evalExpr? config fr evm (.var name) = .ok v) : fr.locals.get? name = some v := by
  rw [evalExpr?] at h
  unfold EvalResult.ofOption at h
  split at h
  · rename_i v' hget
    simp only [EvalResult.ok.injEq] at h
    subst h
    simpa [Std.HashMap.get?_eq_getElem?] using hget
  · cases h

/-- `(x + y) as uint256`, when it has a value: `y` is an integer and the sum is in range. -/
theorem add256_inv {fr : Frame} {evm : EVM.State} {x y : Expr} {p : ℤ} {v : Value}
    (hx : evalExpr? config fr evm x = .ok (.int p))
    (h : evalExpr? config fr evm (add256 x y) = .ok v) :
    ∃ b : ℤ, evalExpr? config fr evm y = .ok (.int b) ∧ v = .int (p + b) ∧
      0 ≤ p + b ∧ p + b < 2 ^ 256 := by
  cases hy : evalExpr? config fr evm y with
  | revert => simp [add256, u256, evalExpr?, hx, hy, bind, EvalResult.bind] at h
  | error e => simp [add256, u256, evalExpr?, hx, hy, bind, EvalResult.bind] at h
  | ok vy =>
    cases vy <;>
      simp [add256, u256, evalExpr?, hx, hy, bind, EvalResult.bind, evalBinaryOp?,
        uint256Int, pure] at h
    rename_i b
    refine ⟨b, rfl, ?_⟩
    split at h
    · cases h
    · rename_i hrange
      simp only [EvalResult.ok.injEq] at h
      refine ⟨h.symm, ?_⟩
      simp only [not_or, not_lt, not_le] at hrange
      exact hrange

/-- `(x - y) as uint256`, when it has a value: `y` is an integer and the difference is in range. -/
theorem sub256_inv {fr : Frame} {evm : EVM.State} {x y : Expr} {p : ℤ} {v : Value}
    (hx : evalExpr? config fr evm x = .ok (.int p))
    (h : evalExpr? config fr evm (sub256 x y) = .ok v) :
    ∃ b : ℤ, evalExpr? config fr evm y = .ok (.int b) ∧ v = .int (p - b) ∧
      0 ≤ p - b ∧ p - b < 2 ^ 256 := by
  cases hy : evalExpr? config fr evm y with
  | revert => simp [sub256, u256, evalExpr?, hx, hy, bind, EvalResult.bind] at h
  | error e => simp [sub256, u256, evalExpr?, hx, hy, bind, EvalResult.bind] at h
  | ok vy =>
    cases vy <;>
      simp [sub256, u256, evalExpr?, hx, hy, bind, EvalResult.bind, evalBinaryOp?,
        uint256Int, pure] at h
    rename_i b
    refine ⟨b, rfl, ?_⟩
    split at h
    · cases h
    · rename_i hrange
      simp only [EvalResult.ok.injEq] at h
      refine ⟨h.symm, ?_⟩
      simp only [not_or, not_lt, not_le] at hrange
      exact ⟨by omega, lt_of_lt_of_eq hrange.2 (by norm_num)⟩

end JoinExit

/-- A stored `uint256`: an integer in range is the value of a word. -/
theorem int_eq_ofNat_toNat {i : ℤ} (hlo : 0 ≤ i) (hhi : i < 2 ^ 256) :
    (Value.int i) = .int (Int.ofNat (UInt256.ofNat i.toNat).toNat) ∧
      ((UInt256.ofNat i.toNat).toNat : ℤ) = i := by
  have hlt : i.toNat < UInt256.size := by
    have : (i.toNat : ℤ) < 2 ^ 256 := by rw [Int.toNat_of_nonneg hlo]; exact hhi
    have h2 : ((2 ^ 256 : ℕ) : ℤ) = 2 ^ 256 := by norm_num
    rw [← h2] at this
    exact Int.ofNat_lt.mp this
  have hnat : (UInt256.ofNat i.toNat).toNat = i.toNat := UInt256.toNat_ofNat_of_lt hlt
  refine ⟨?_, ?_⟩
  · rw [hnat]
    show Value.int i = .int ((i.toNat : ℕ) : ℤ)
    rw [Int.toNat_of_nonneg hlo]
  · rw [hnat, Int.toNat_of_nonneg hlo]

section Blocks

variable {a : AccountAddress} {code : ByteArray} {I : ExecutionEnv}

/-- `Ok` after the two writes of `join` and `exit`: `pie[s]` and `Pie` change by the same
amount `δ`.  Between the two writes the invariant does not hold. -/
theorem Ok.after_writes (ha : SlotAssumptions) (hcode0 : code.size ≠ 0)
    {evm : EVM.State} (hok : Ok a code I evm) (s : AccountAddress)
    (w₁ w₂ : UInt256) (δ : ℤ)
    (h₁ : (w₁.toNat : ℤ) =
      (Stele.EVM.storageLoad evm a (pieSlot (.address s))).toNat + δ)
    (h₂ : (w₂.toNat : ℤ) =
      (Stele.EVM.storageLoad (Stele.EVM.storageStore evm a (pieSlot (.address s)) w₁) a
        ⟨2⟩).toNat + δ) :
    Ok a code I
      (Stele.EVM.storageStore (Stele.EVM.storageStore evm a (pieSlot (.address s)) w₁) a
        ⟨2⟩ w₂) := by
  have henv₁ := storageStore_executionEnv evm a (pieSlot (.address s)) w₁
  obtain ⟨acc, hacc⟩ := exists_account_of_holds hcode0 hok.2
  have hcode₁ : ((Stele.EVM.storageStore evm a (pieSlot (.address s)) w₁).accountMap.getD a
      default).code = code := (code_storageStore evm a _ w₁ a).trans hok.2.1
  obtain ⟨acc₁, hacc₁⟩ := exists_account_of_holds (P := fun _ => True) hcode0 ⟨hcode₁, trivial⟩
  have hslots₁ := slotsOf_storageStore hacc (pieSlot (.address s)) w₁
  have hslots₂ := slotsOf_storageStore hacc₁ ⟨2⟩ w₂
  refine ⟨(storageStore_executionEnv _ a ⟨2⟩ w₂).trans (henv₁.trans hok.1), ?_, ?_⟩
  · exact (code_storageStore _ a ⟨2⟩ w₂ a).trans hcode₁
  · show SlotsInv (slotsOf (Stele.EVM.storageStore
      (Stele.EVM.storageStore evm a (pieSlot (.address s)) w₁) a ⟨2⟩ w₂).accountMap a)
    rw [hslots₂, hslots₁]
    refine hok.slotsInv.update_pie_Pie ha s w₁ w₂ δ ?_ ?_
    · rw [h₁, storageLoad_eq_slotsOf]; rfl
    · rw [h₂, storageLoad_eq_slotsOf, hslots₁]; rfl

/-- **`join`**: whatever state the body reaches satisfies `Ok`, if the initial one does. -/
theorem join_block (ha : SlotAssumptions) (hcode0 : code.size ≠ 0) (howner : I.codeOwner = a)
    (hrely : CallsPreserve a code PotInv (I.depth.val + 1))
    {L : Store} (hns : NoShadow storageNames L) {evm : EVM.State} (hok : Ok a code I evm)
    {r : ExecResult}
    (h : ExecBlock fork config { contract := contract, locals := L } evm joinTransition.body r)
    {evm' : EVM.State} (hr : resultState? r = some evm') : Ok a code I evm' := by
  have hco : evm.executionEnv.codeOwner = a := by rw [hok.1, howner]
  subst hco
  -- require(msg.value == 0)
  rcases execBlock_require_cons h with rfl | ⟨-, h⟩
  · simp at hr
  -- require(now == rho)
  rcases execBlock_require_cons h with rfl | ⟨-, h⟩
  · simp at hr
  -- uint256 pieNew = (pie[msg.sender] + wad) as uint256
  rcases execBlock_letDecl_cons h with rfl | ⟨v₁, hv₁, h⟩
  · simp at hr
  obtain ⟨b, hwad, rfl, hlo₁, hhi₁⟩ :=
    add256_inv (evalExpr_joinPieMapOf (hns "pie" (by simp [storageNames]))) hv₁
  -- require(pieNew >= pie[msg.sender])
  rcases execBlock_require_cons h with rfl | ⟨-, h⟩
  · simp at hr
  -- pie[msg.sender] = pieNew
  rcases execBlock_assign_cons h with rfl | rfl | ⟨v, fr, evm₁, hv, hassign, h⟩
  · simp at hr
  · simp at hr
  have hv' := evalExpr_var_ok hv
  simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert_self,
    Option.some.injEq] at hv'
  subst hv'
  obtain ⟨hw₁, hw₁nat⟩ := int_eq_ofNat_toNat hlo₁ hhi₁
  rw [hw₁] at hassign
  cases (joinAssignPieMap evm _ ((hns.insert (name := "pieNew") (by simp [storageNames]) _)
    "pie" (by simp [storageNames]))).symm.trans hassign
  -- uint256 PieNew = (Pie + wad) as uint256
  rcases execBlock_letDecl_cons h with rfl | ⟨v₂, hv₂, h⟩
  · simp at hr
  obtain ⟨b', hwad', rfl, hlo₂, hhi₂⟩ :=
    add256_inv (evalExpr_joinPieScalarOf ((hns.insert (name := "pieNew")
      (by simp [storageNames]) _) "Pie" (by simp [storageNames]))) hv₂
  have hb : b' = b := by
    have h1 := evalExpr_var_ok hwad
    have h2 := evalExpr_var_ok hwad'
    simp only [Std.HashMap.get?_eq_getElem?] at h1 h2
    rw [Std.HashMap.getElem?_insert] at h2
    simp only [beq_iff_eq, String.reduceEq, if_false] at h2
    rw [h1] at h2
    simpa using h2.symm
  subst hb
  -- require(PieNew >= Pie)
  rcases execBlock_require_cons h with rfl | ⟨-, h⟩
  · simp at hr
  -- Pie = PieNew
  rcases execBlock_assign_cons h with rfl | rfl | ⟨v, fr, evm₂, hv, hassign, h⟩
  · simp at hr
  · simp at hr
  have hv' := evalExpr_var_ok hv
  simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert_self,
    Option.some.injEq] at hv'
  subst hv'
  obtain ⟨hw₂, hw₂nat⟩ := int_eq_ofNat_toNat hlo₂ hhi₂
  rw [hw₂] at hassign
  cases (joinAssignPieScalar _ _ (((hns.insert (name := "pieNew") (by simp [storageNames]) _).insert
    (name := "PieNew") (by simp [storageNames]) _) "Pie" (by simp [storageNames]))).symm.trans
    hassign
  -- the invariant holds again; `rad = _mul(chi, wad)`; `vat.move(msg.sender, this, rad)`
  rw [storageStore_executionEnv] at h hw₂nat
  have hok₂ := hok.after_writes ha hcode0 evm.executionEnv.source _ _ b'
    (by rw [hw₁nat]; rfl) (by rw [hw₂nat]; rfl)
  exact (ExecBlock.effects (rules ha hcode0 howner hrely) h rfl
    ((hns.insert (by simp [storageNames]) _).insert (by simp [storageNames]) _)
    effects_moveTail).of_resultState hr hok₂

/-- **`exit`**: whatever state the body reaches satisfies `Ok`, if the initial one does. -/
theorem exit_block (ha : SlotAssumptions) (hcode0 : code.size ≠ 0) (howner : I.codeOwner = a)
    (hrely : CallsPreserve a code PotInv (I.depth.val + 1))
    {L : Store} (hns : NoShadow storageNames L) {evm : EVM.State} (hok : Ok a code I evm)
    {r : ExecResult}
    (h : ExecBlock fork config { contract := contract, locals := L } evm exitTransition.body r)
    {evm' : EVM.State} (hr : resultState? r = some evm') : Ok a code I evm' := by
  have hco : evm.executionEnv.codeOwner = a := by rw [hok.1, howner]
  subst hco
  -- require(msg.value == 0)
  rcases execBlock_require_cons h with rfl | ⟨-, h⟩
  · simp at hr
  -- uint256 pieNew = (pie[msg.sender] - wad) as uint256
  rcases execBlock_letDecl_cons h with rfl | ⟨v₁, hv₁, h⟩
  · simp at hr
  obtain ⟨b, hwad, rfl, hlo₁, hhi₁⟩ :=
    sub256_inv (evalExpr_joinPieMapOf (hns "pie" (by simp [storageNames]))) hv₁
  -- require(pieNew <= pie[msg.sender])
  rcases execBlock_require_cons h with rfl | ⟨-, h⟩
  · simp at hr
  -- pie[msg.sender] = pieNew
  rcases execBlock_assign_cons h with rfl | rfl | ⟨v, fr, evm₁, hv, hassign, h⟩
  · simp at hr
  · simp at hr
  have hv' := evalExpr_var_ok hv
  simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert_self,
    Option.some.injEq] at hv'
  subst hv'
  obtain ⟨hw₁, hw₁nat⟩ := int_eq_ofNat_toNat hlo₁ hhi₁
  rw [hw₁] at hassign
  cases (joinAssignPieMap evm _ ((hns.insert (name := "pieNew") (by simp [storageNames]) _)
    "pie" (by simp [storageNames]))).symm.trans hassign
  -- uint256 PieNew = (Pie - wad) as uint256
  rcases execBlock_letDecl_cons h with rfl | ⟨v₂, hv₂, h⟩
  · simp at hr
  obtain ⟨b', hwad', rfl, hlo₂, hhi₂⟩ :=
    sub256_inv (evalExpr_joinPieScalarOf ((hns.insert (name := "pieNew")
      (by simp [storageNames]) _) "Pie" (by simp [storageNames]))) hv₂
  have hb : b' = b := by
    have h1 := evalExpr_var_ok hwad
    have h2 := evalExpr_var_ok hwad'
    simp only [Std.HashMap.get?_eq_getElem?] at h1 h2
    rw [Std.HashMap.getElem?_insert] at h2
    simp only [beq_iff_eq, String.reduceEq, if_false] at h2
    rw [h1] at h2
    simpa using h2.symm
  subst hb
  -- require(PieNew <= Pie)
  rcases execBlock_require_cons h with rfl | ⟨-, h⟩
  · simp at hr
  -- Pie = PieNew
  rcases execBlock_assign_cons h with rfl | rfl | ⟨v, fr, evm₂, hv, hassign, h⟩
  · simp at hr
  · simp at hr
  have hv' := evalExpr_var_ok hv
  simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert_self,
    Option.some.injEq] at hv'
  subst hv'
  obtain ⟨hw₂, hw₂nat⟩ := int_eq_ofNat_toNat hlo₂ hhi₂
  rw [hw₂] at hassign
  cases (joinAssignPieScalar _ _ (((hns.insert (name := "pieNew") (by simp [storageNames]) _).insert
    (name := "PieNew") (by simp [storageNames]) _) "Pie" (by simp [storageNames]))).symm.trans
    hassign
  -- the invariant holds again; `rad = _mul(chi, wad)`; `vat.move(this, msg.sender, rad)`
  rw [storageStore_executionEnv] at h hw₂nat
  have hok₂ := hok.after_writes ha hcode0 evm.executionEnv.source _ _ (-b')
    (by rw [hw₁nat, Int.sub_eq_add_neg]; rfl) (by rw [hw₂nat, Int.sub_eq_add_neg]; rfl)
  exact (ExecBlock.effects (rules ha hcode0 howner hrely) h rfl
    ((hns.insert (by simp [storageNames]) _).insert (by simp [storageNames]) _)
    effects_moveTail).of_resultState hr hok₂

/-- **`rely` and `deny`**: `wards[guy] = …`, a write to a `wards` slot. -/
theorem wards_block (ha : SlotAssumptions) (hcode0 : code.size ≠ 0) (howner : I.codeOwner = a)
    {J : ExecutionEnv} {evm : EVM.State} (hok : Ok a code I evm) {e : Expr} {r : ExecResult}
    (h : ExecBlock fork config { contract := contract, locals := relyStore J } evm
      (nonpayable ++ auth ++ [ .assign .storage (wardsRef (.var "guy")) e ]) r)
    {evm' : EVM.State} (hr : resultState? r = some evm') : Ok a code I evm' := by
  -- require(msg.value == 0)
  rcases execBlock_require_cons h with rfl | ⟨-, h⟩
  · simp at hr
  -- require(wards[msg.sender] == 1)
  rcases execBlock_require_cons h with rfl | ⟨-, h⟩
  · simp at hr
  -- wards[guy] = …
  rcases execBlock_assign_cons h with rfl | rfl | ⟨v, fr, evm₁, -, hassign, h⟩
  · simp at hr
  · simp at hr
  obtain ⟨rfl, w, rfl⟩ := assignStorageRef_storage_scalar_inv (layout := storageLayout)
    (er := relyGuyEvaledRef J) (ty := uint256St) (loc := wordLoc (relyGuyStorageSlot J))
    (relyStore_wards J) (evalStorageRef_rely_guy evm J)
    (by simp [storageTypeAt?, storageTypeStep?, contract, storageDecls, uint256St]) rfl rfl
    (Or.inl ⟨_, rfl⟩) hassign
  cases h
  simp only [resultState?_ok, Option.some.injEq] at hr
  subst hr
  exact hok.storageStore hcode0 howner _ w (hok.slotsInv.update_wards ha _ w)

end Blocks

/-! ## The whole ABI -/

/-- A transition whose calldata decodes has at least the four selector bytes. -/
theorem four_le_of_decode {names : List Ident} {types : List ABIType} {cd : ByteArray}
    {store : Store} (h : config.externalABI.decodeCalldata? names types cd = some store) :
    4 ≤ cd.size := by
  have h' : decodeCalldata names types cd .legacySolc05 = some store := h
  by_contra hlt
  have htlen : cd.toList.length = cd.size := by
    rw [byteArray_toList_eq, Array.length_toList]; rfl
  unfold decodeCalldata at h'
  rw [if_pos (by rw [htlen]; omega)] at h'
  cases h'

/-- The locals a transition starts with are its parameters: none has the name of a storage
variable. -/
theorem noShadow_callargs {t : TransitionDecl} (ht : t ∈ contract.transitions)
    {cd : ByteArray} {callargs : Store}
    (h : config.externalABI.decodeCalldata? (t.params.map Param.name)
      (transitionSignature t).paramTypes cd = some callargs) :
    NoShadow storageNames callargs := by
  intro b hb
  have h' : decodeCalldata (t.params.map Param.name) (transitionSignature t).paramTypes cd
      .legacySolc05 = some callargs := h
  refine decodeCalldata_get?_none h' ?_
  simp only [contract, transitions, List.mem_cons, List.not_mem_nil, or_false] at ht
  simp only [storageNames, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [PieTransition, cageTransition, chiTransition, denyTransition, dripTransition,
      dsrTransition, exitTransition, fileDsrTransition, fileVowTransition, joinTransition,
      liveTransition, pieTransition, relyTransition, rhoTransition, vatTransition,
      vowTransition, wardsTransition]

section Whole

variable {a : AccountAddress} {code : ByteArray} {I : ExecutionEnv}

/-- A transition whose body assigns only `dsr`, `chi`, `vow`, `rho`, `live` and `vat`. -/
theorem other_returned (ha : SlotAssumptions) (hcode0 : code.size ≠ 0)
    (howner : I.codeOwner = a) (hrely : CallsPreserve a code PotInv (I.depth.val + 1))
    {L : Store} (hns : NoShadow storageNames L) {evm : EVM.State} (hok : Ok a code I evm)
    {body : List Stmt} (heff : EffectsBlock contract storageNames OtherRef NoRaw body)
    {fr : Frame} {evm' : EVM.State} {ret : Option (List Value)}
    (h : ExecTransitionBody fork config contract evm L body (.returned fr evm' ret)) :
    Ok a code I evm' :=
  ExecFuncBody.effects_returned (rules ha hcode0 howner hrely) h rfl hns heff hok

end Whole

/-- **Every run of the Pot specification preserves `Pie = Σ pie[u]`**, provided the message calls
it makes do.  Whatever the Stele dispatcher returns for a call to the Pot in the account `a` — any
calldata, caller, value and state — the returned account map satisfies the invariant if the
initial one did. -/
theorem pot_spec_preserves (ha : SlotAssumptions) (a : AccountAddress) {code : ByteArray}
    (hcode0 : code.size ≠ 0) : SpecPreserves config contract ∅ a code PotInv := by
  intro fork σ σ₀ g A I frame final ret rc howner hσ hrely hexec
  suffices h : Ok a code I final from h.2
  cases hexec with
  | intro hsel hsig hdec hst hbody =>
    subst hsig hst
    rw [selectorDispatchMsg_eq_dispatchList] at hsel
    have hmem := dispatchList_some_mem hsel
    have hns := noShadow_callargs hmem hdec
    have hsz4 := four_le_of_decode hdec
    simp only [contract, transitions, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    · -- Pie()
      exact other_returned ha hcode0 howner hrely hns ⟨rfl, hσ⟩ effects_getter hbody
    · -- cage()
      exact other_returned ha hcode0 howner hrely hns ⟨rfl, hσ⟩ effects_cage hbody
    · -- chi()
      exact other_returned ha hcode0 howner hrely hns ⟨rfl, hσ⟩ effects_getter hbody
    · -- deny(address)
      by_cases hsz : 36 ≤ I.calldata.size
      · rw [potDecode_deny_ok hsz] at hdec
        cases hdec
        obtain ⟨r, hb, hr⟩ := execFuncBody_block hbody
        exact wards_block ha hcode0 howner ⟨rfl, hσ⟩ hb (hr.trans (resultState?_returned _ _ _))
      · rw [potDecode_deny_none_short hsz4 (by omega)] at hdec
        cases hdec
    · -- drip()
      exact other_returned ha hcode0 howner hrely hns ⟨rfl, hσ⟩ effects_drip hbody
    · -- dsr()
      exact other_returned ha hcode0 howner hrely hns ⟨rfl, hσ⟩ effects_getter hbody
    · -- exit(uint256)
      obtain ⟨r, hb, hr⟩ := execFuncBody_block hbody
      exact exit_block ha hcode0 howner hrely hns ⟨rfl, hσ⟩ hb
        (hr.trans (resultState?_returned _ _ _))
    · -- file(bytes32,uint256)
      exact other_returned ha hcode0 howner hrely hns ⟨rfl, hσ⟩ effects_fileDsr hbody
    · -- file(bytes32,address)
      exact other_returned ha hcode0 howner hrely hns ⟨rfl, hσ⟩ effects_fileVow hbody
    · -- join(uint256)
      obtain ⟨r, hb, hr⟩ := execFuncBody_block hbody
      exact join_block ha hcode0 howner hrely hns ⟨rfl, hσ⟩ hb
        (hr.trans (resultState?_returned _ _ _))
    · -- live()
      exact other_returned ha hcode0 howner hrely hns ⟨rfl, hσ⟩ effects_getter hbody
    · -- pie(address)
      exact other_returned ha hcode0 howner hrely hns ⟨rfl, hσ⟩ effects_getter hbody
    · -- rely(address)
      by_cases hsz : 36 ≤ I.calldata.size
      · rw [potDecode_rely_ok hsz] at hdec
        cases hdec
        obtain ⟨r, hb, hr⟩ := execFuncBody_block hbody
        exact wards_block ha hcode0 howner ⟨rfl, hσ⟩ hb (hr.trans (resultState?_returned _ _ _))
      · rw [potDecode_rely_none_short hsz4 (by omega)] at hdec
        cases hdec
    · -- rho()
      exact other_returned ha hcode0 howner hrely hns ⟨rfl, hσ⟩ effects_getter hbody
    · -- vat()
      exact other_returned ha hcode0 howner hrely hns ⟨rfl, hσ⟩ effects_getter hbody
    · -- vow()
      exact other_returned ha hcode0 howner hrely hns ⟨rfl, hσ⟩ effects_getter hbody
    · -- wards(address)
      exact other_returned ha hcode0 howner hrely hns ⟨rfl, hσ⟩ effects_getter hbody
  | fallback _ _ hfb _ _ _ _ =>
    rw [show contract.fallback = none from rfl] at hfb
    cases hfb
  | receive hrecv _ _ _ _ =>
    have hnone : receiveDispatchMsg contract I.calldata = none := by
      unfold receiveDispatchMsg; split <;> rfl
    rw [hnone] at hrecv
    cases hrecv

/-! ## The constructor -/

section Constructor

variable {I : ExecutionEnv}

/-- The state of a run in the account of the environment `I`: the slots of that account satisfy
the invariant.  Unlike `Ok`, it does not ask for the Pot code: the constructor runs before the
code is deployed. -/
def SlotsOk (I : ExecutionEnv) (evm : EVM.State) : Prop :=
  evm.executionEnv = I ∧ SlotsInv (slotsOf evm.accountMap I.codeOwner)

/-- `SlotsOk` after a write to one slot of the executing account. -/
theorem SlotsOk.storageStore {evm : EVM.State} (h : SlotsOk I evm) (k w : UInt256)
    (hinv : SlotsInv (Function.update (slotsOf evm.accountMap I.codeOwner) k w)) :
    SlotsOk I (Stele.EVM.storageStore evm evm.executionEnv.codeOwner k w) := by
  have hco : evm.executionEnv.codeOwner = I.codeOwner := by rw [h.1]
  rw [hco]
  refine ⟨(storageStore_executionEnv evm I.codeOwner k w).trans h.1, ?_⟩
  cases hacc : evm.accountMap.get? I.codeOwner with
  | none => rw [storageStore_absent evm I.codeOwner hacc k w]; exact h.2
  | some acc => rw [slotsOf_storageStore hacc k w]; exact hinv

/-- `wards[msg.sender] = …` is a write to a `wards` slot. -/
theorem assign_wards_sender {stele stele' : Frame} {evm evm' : EVM.State} {value : Value}
    (hc : stele.contract = contract) (hns : NoShadow storageNames stele.locals)
    (h : assignStorageRef? config stele evm .storage (wardsRef sender) value =
      .ok (stele', evm')) :
    ∃ w : UInt256, evm' = Stele.EVM.storageStore evm evm.executionEnv.codeOwner
      (wardsSlot (.address evm.executionEnv.source)) w := by
  obtain ⟨-, w, rfl⟩ := assignStorageRef_storage_scalar_inv (layout := storageLayout)
    (er := ({ base := "wards",
              steps := [.mindex (.address evm.executionEnv.source)] } : EvaledStorageRef))
    (ty := uint256St) (loc := wordLoc (wardsSlot (.address evm.executionEnv.source)))
    (hns "wards" (by simp [storageNames]))
    (by simp [wardsRef, sender, evalStorageRef, evalStorageRefSteps, evalStorageRefStep,
      evalExpr?, envValue, valueToKey?, EvalResult.ofOption, EvalResult.bind, pure, bind])
    (by rw [hc]; simp [storageTypeAt?, storageTypeStep?, contract, storageDecls, uint256St])
    rfl rfl (Or.inl ⟨_, rfl⟩) h
  exact ⟨w, rfl⟩

/-- One assignment of the constructor to a fixed slot keeps `SlotsOk`. -/
theorem SlotsOk.assign_otherRef (ha : SlotAssumptions) {stele stele' : Frame}
    {evm evm' : EVM.State} {ref : StorageRef} {value : Value} (hok : SlotsOk I evm)
    (hc : stele.contract = contract) (hns : NoShadow storageNames stele.locals)
    (href : OtherRef ref)
    (h : assignStorageRef? config stele evm .storage ref value = .ok (stele', evm')) :
    stele' = stele ∧ SlotsOk I evm' := by
  obtain ⟨k, w, hk8, hk2, rfl⟩ := Benchmarks.Dss.Pot.assign_otherRef hc hns href h
  exact ⟨assignStorage_frame h, hok.storageStore k w (hok.2.update_fixed ha w hk8 hk2)⟩

/-- **The constructor** keeps the invariant of the storage it starts from: it writes
`wards[msg.sender]`, `vat`, `dsr`, `chi`, `rho` and `live`. -/
theorem ctor_block (ha : SlotAssumptions) {fr : Frame} (hc : fr.contract = contract)
    (hns : NoShadow storageNames fr.locals) {evm : EVM.State} (hok : SlotsOk I evm)
    {r : ExecResult} (h : ExecBlock fork config fr evm contract.ctor.body r)
    {evm' : EVM.State} (hr : resultState? r = some evm') : SlotsOk I evm' := by
  -- require(msg.value == 0)
  rcases execBlock_require_cons h with rfl | ⟨-, h₁⟩
  · simp at hr
  clear h
  -- wards[msg.sender] = 1
  rcases execBlock_assign_cons h₁ with rfl | rfl | ⟨v₁, fr₁, evm₁, -, hassign₁, h₂⟩
  · simp at hr
  · simp at hr
  clear h₁
  obtain rfl := assignStorage_frame hassign₁
  obtain ⟨w, rfl⟩ := assign_wards_sender hc hns hassign₁
  clear hassign₁
  have hok := hok.storageStore (wardsSlot (.address evm.executionEnv.source)) w
    (hok.2.update_wards ha evm.executionEnv.source w)
  -- vat = vat_
  rcases execBlock_assign_cons h₂ with rfl | rfl | ⟨v₂, fr₂, evm₂, -, hassign₂, h₃⟩
  · simp at hr
  · simp at hr
  clear h₂
  obtain ⟨hfr, hok⟩ := hok.assign_otherRef ha hc hns (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) hassign₂
  subst hfr
  clear hassign₂
  -- dsr = ONE
  rcases execBlock_assign_cons h₃ with rfl | rfl | ⟨v₃, fr₃, evm₃, -, hassign₃, h₄⟩
  · simp at hr
  · simp at hr
  clear h₃
  obtain ⟨hfr, hok⟩ := hok.assign_otherRef ha hc hns (Or.inl rfl) hassign₃
  subst hfr
  clear hassign₃
  -- chi = ONE
  rcases execBlock_assign_cons h₄ with rfl | rfl | ⟨v₄, fr₄, evm₄, -, hassign₄, h₅⟩
  · simp at hr
  · simp at hr
  clear h₄
  obtain ⟨hfr, hok⟩ := hok.assign_otherRef ha hc hns (Or.inr (Or.inl rfl)) hassign₄
  subst hfr
  clear hassign₄
  -- rho = now
  rcases execBlock_assign_cons h₅ with rfl | rfl | ⟨v₅, fr₅, evm₅, -, hassign₅, h₆⟩
  · simp at hr
  · simp at hr
  clear h₅
  obtain ⟨hfr, hok⟩ := hok.assign_otherRef ha hc hns (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hassign₅
  subst hfr
  clear hassign₅
  -- live = 1
  rcases execBlock_assign_cons h₆ with rfl | rfl | ⟨v₆, fr₆, evm₆, -, hassign₆, h₇⟩
  · simp at hr
  · simp at hr
  clear h₆
  obtain ⟨hfr, hok⟩ := hok.assign_otherRef ha hc hns (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hassign₆
  subst hfr
  clear hassign₆
  cases h₇
  simp only [resultState?_ok, Option.some.injEq] at hr
  subst hr
  exact hok

/-- **Whatever the Pot constructor returns satisfies the invariant**, if the storage it starts from
does. -/
theorem pot_ctor_establishes (ha : SlotAssumptions) {fork : Ethereum.Fork}
    {σ σ₀ : AccountMap} {g : UInt256} {A : Substate} {I : ExecutionEnv} {vat : AccountAddress}
    {frame : Frame} {final : EVM.State} {ret : Option (List Value)}
    (hinit : SlotsInv (slotsOf σ I.codeOwner))
    (hexec : steleCtorExec fork config contract [.address vat] σ σ₀ g A I
      (.returned frame final ret)) :
    SlotsInv (slotsOf final.accountMap I.codeOwner) := by
  cases hexec with
  | intro hst _ hargs hbody =>
    subst hst hargs
    obtain ⟨r, hb, hr⟩ := execFuncBody_block hbody
    refine (ctor_block (I := I) ha rfl ?_ ⟨rfl, hinit⟩ hb
      (hr.trans (resultState?_returned _ _ _))).2
    intro b hb
    simp only [storageNames, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [contract, constructorDecl, Std.HashMap.ofList_singleton]

end Constructor

end Benchmarks.Dss.Pot
