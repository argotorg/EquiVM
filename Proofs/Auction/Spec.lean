import Proofs.CallDepth.Stele
import Proofs.CallDepth.Blocks
import Proofs.Auction.Storage
import Benchmarks.Auction.Correct

/-!
# Nouns auction house — the specification keeps the invariants

Stele-side facts about the auction house specification (`Auction.auctionContract`):

* which slot each storage assignment writes (`assign_plainRef`, `assign_statusRef`);
* the calldata of its external calls is short (`encode_size`, `rawData_size`);
* which storage variables each body assigns (`effects_*`);
* `initialize` reverts once the contract is initialized (`initialize_block`).

From these: every run of the specification keeps the fixed parameters
(`auction_spec_preserves_fixed`) and the state of the reentrancy guard
(`auction_spec_preserves_guard`), provided the message calls it makes do.  The contract calls the
previous bidder, the owner, `nouns` and `weth`; their code is not known and may call back.
`Proofs.Auction.Bytecode` discharges that proviso by induction on the call depth.
-/

open Stele ABI Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach CallDepth

namespace Auction

variable {fork : Ethereum.Fork}

/-- The names of the storage variables.  No local variable of the specification has one. -/
def storageNames : List Ident :=
  ["_initialized", "_initializing", "__contextGap", "_paused", "__pausableGap", "_status",
    "__reentrancyGuardGap", "_owner", "__ownableGap", "nouns", "weth", "timeBuffer",
    "reservePrice", "minBidIncrementPercentage", "duration", "auction"]

/-- The calldata expressions of the two low-level calls of the contract: the empty calldata of
the ETH transfer and the encoded `transfer(to, amount)` sent to `weth`. -/
def RawData (e : Expr) : Prop :=
  e = .newBytes (.intLit 0) ∨ e = .abiEncodeCall "transfer" [.var "to", .var "amount"]

/-- The storage variables other than the initializer flags, `_status`, `nouns`, `weth` and
`duration`. -/
def PlainRef (ref : StorageRef) : Prop :=
  ref = pausedRef ∨ ref = ownerRef ∨ ref = timeBufferRef ∨ ref = reservePriceRef ∨
    ref = minBidIncRef ∨ ref = aField "nounId" ∨ ref = aField "amount" ∨
    ref = aField "startTime" ∨ ref = aField "endTime" ∨ ref = aField "bidder" ∨
    ref = aField "settled"

/-- The slot word the benchmark proofs read is the slot value. -/
theorem solcSlotWord_eq_slotsOf (σ : AccountMap) (I : ExecutionEnv) (k : UInt256) :
    solcSlotWord σ I k = slotsOf σ I.codeOwner k := by
  unfold slotsOf
  cases hget : σ.get? I.codeOwner with
  | none =>
    simp [solcSlotWord, hget, Std.ExtTreeMap.getD_eq_getD_getElem?,
      ← Std.ExtTreeMap.get?_eq_getElem?]
    rfl
  | some acc =>
    simp [solcSlotWord, hget, Std.ExtTreeMap.getD_eq_getD_getElem?,
      ← Std.ExtTreeMap.get?_eq_getElem?]
    rfl

/-! ## Storage assignments -/

section Assign

variable {stele stele' : Frame} {evm evm' : EVM.State} {value : Value}

/-- An assignment to a storage variable of elementary type is one slot write. -/
theorem assign_scalar {name : Ident} {ty : StorageType} {loc : StorageLoc}
    (hc : stele.contract = auctionContract) (hbase : stele.locals.get? name = none)
    (hty : storageTypeAt? auctionContract.storage { base := name } = some ty)
    (hloc : auctionStorageLayout { base := name } = some (.leaf loc))
    (hleaf : (∃ t, ty = .elem t) ∨ (∃ n, ty = .contract n))
    (h : assignStorageRef? auctionConfig stele evm .storage { base := name } value =
      .ok (stele', evm')) :
    stele' = stele ∧
      ∃ w, evm' = Stele.EVM.storageStore evm evm.executionEnv.codeOwner loc.slot w :=
  assignStorageRef_storage_scalar_inv (layout := auctionStorageLayout)
    (er := ({ base := name } : EvaledStorageRef)) hbase
    (by simp [evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
    (by rw [hc]; exact hty) rfl hloc hleaf h

/-- An assignment to a field of `auction` is one slot write. -/
theorem assign_field {name : Ident} {ty : StorageType} {loc : StorageLoc}
    (hc : stele.contract = auctionContract) (hbase : stele.locals.get? "auction" = none)
    (hty : storageTypeAt? auctionContract.storage
      { base := "auction", steps := [.field name] } = some ty)
    (hloc : auctionStorageLayout { base := "auction", steps := [.field name] } =
      some (.leaf loc))
    (hleaf : (∃ t, ty = .elem t) ∨ (∃ n, ty = .contract n))
    (h : assignStorageRef? auctionConfig stele evm .storage (aField name) value =
      .ok (stele', evm')) :
    stele' = stele ∧
      ∃ w, evm' = Stele.EVM.storageStore evm evm.executionEnv.codeOwner loc.slot w :=
  assignStorageRef_storage_scalar_inv (layout := auctionStorageLayout)
    (er := ({ base := "auction", steps := [.field name] } : EvaledStorageRef)) hbase
    (by simp [aField, evalStorageRef, evalStorageRefSteps, evalStorageRefStep, EvalResult.bind,
      pure, bind])
    (by rw [hc]; exact hty) rfl hloc hleaf h

/-- An assignment to a plain storage variable writes a plain slot. -/
theorem assign_plainRef {ref : StorageRef} (hc : stele.contract = auctionContract)
    (hns : NoShadow storageNames stele.locals) (href : PlainRef ref)
    (h : assignStorageRef? auctionConfig stele evm .storage ref value = .ok (stele', evm')) :
    ∃ k w : UInt256, PlainSlot k ∧
      evm' = Stele.EVM.storageStore evm evm.executionEnv.codeOwner k w := by
  have hauction := hns "auction" (by simp [storageNames])
  rcases href with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨-, w, rfl⟩ := assign_scalar (ty := boolSt) (loc := auctionBoolLoc ⟨51⟩) hc
      (hns "_paused" (by simp [storageNames])) (by decide) rfl (Or.inl ⟨_, rfl⟩) h
    exact ⟨⟨51⟩, w, by simp [PlainSlot], rfl⟩
  · obtain ⟨-, w, rfl⟩ := assign_scalar (ty := addrSt) (loc := auctionAddrLoc ⟨151⟩) hc
      (hns "_owner" (by simp [storageNames])) (by decide) rfl (Or.inl ⟨_, rfl⟩) h
    exact ⟨⟨151⟩, w, by simp [PlainSlot], rfl⟩
  · obtain ⟨-, w, rfl⟩ := assign_scalar (ty := uint256St) (loc := auctionUint256Loc ⟨203⟩) hc
      (hns "timeBuffer" (by simp [storageNames])) (by decide) rfl (Or.inl ⟨_, rfl⟩) h
    exact ⟨⟨203⟩, w, by simp [PlainSlot], rfl⟩
  · obtain ⟨-, w, rfl⟩ := assign_scalar (ty := uint256St) (loc := auctionUint256Loc ⟨204⟩) hc
      (hns "reservePrice" (by simp [storageNames])) (by decide) rfl (Or.inl ⟨_, rfl⟩) h
    exact ⟨⟨204⟩, w, by simp [PlainSlot], rfl⟩
  · obtain ⟨-, w, rfl⟩ := assign_scalar (ty := uint8St) (loc := auctionUint8LocAt ⟨205⟩ 0) hc
      (hns "minBidIncrementPercentage" (by simp [storageNames])) (by decide) rfl
      (Or.inl ⟨_, rfl⟩) h
    exact ⟨⟨205⟩, w, by simp [PlainSlot], rfl⟩
  · obtain ⟨-, w, rfl⟩ := assign_field (ty := uint256St) (loc := auctionUint256Loc ⟨207⟩) hc
      hauction (by decide) rfl (Or.inl ⟨_, rfl⟩) h
    exact ⟨⟨207⟩, w, by simp [PlainSlot], rfl⟩
  · obtain ⟨-, w, rfl⟩ := assign_field (ty := uint256St) (loc := auctionUint256Loc ⟨208⟩) hc
      hauction (by decide) rfl (Or.inl ⟨_, rfl⟩) h
    exact ⟨⟨208⟩, w, by simp [PlainSlot], rfl⟩
  · obtain ⟨-, w, rfl⟩ := assign_field (ty := uint256St) (loc := auctionUint256Loc ⟨209⟩) hc
      hauction (by decide) rfl (Or.inl ⟨_, rfl⟩) h
    exact ⟨⟨209⟩, w, by simp [PlainSlot], rfl⟩
  · obtain ⟨-, w, rfl⟩ := assign_field (ty := uint256St) (loc := auctionUint256Loc ⟨210⟩) hc
      hauction (by decide) rfl (Or.inl ⟨_, rfl⟩) h
    exact ⟨⟨210⟩, w, by simp [PlainSlot], rfl⟩
  · obtain ⟨-, w, rfl⟩ := assign_field (ty := addrSt) (loc := auctionAddrLoc ⟨211⟩) hc
      hauction (by decide) rfl (Or.inl ⟨_, rfl⟩) h
    exact ⟨⟨211⟩, w, by simp [PlainSlot], rfl⟩
  · obtain ⟨-, w, rfl⟩ := assign_field (ty := boolSt) (loc := auctionBoolLocAt ⟨211⟩ 20) hc
      hauction (by decide) rfl (Or.inl ⟨_, rfl⟩) h
    exact ⟨⟨211⟩, w, by simp [PlainSlot], rfl⟩

/-- An assignment to `_status` writes slot 101. -/
theorem assign_statusRef (hc : stele.contract = auctionContract)
    (hns : NoShadow storageNames stele.locals)
    (h : assignStorageRef? auctionConfig stele evm .storage statusRef value =
      .ok (stele', evm')) :
    stele' = stele ∧
      ∃ w, evm' = Stele.EVM.storageStore evm evm.executionEnv.codeOwner ⟨101⟩ w :=
  assign_scalar (ty := uint256St) (loc := auctionUint256Loc ⟨101⟩) hc
    (hns "_status" (by simp [storageNames])) (by decide) rfl (Or.inl ⟨_, rfl⟩) h

end Assign

/-- An assignment to a plain storage variable or to `_status`. -/
theorem assign_plainOrStatus {stele stele' : Frame} {evm evm' : EVM.State} {value : Value}
    {ref : StorageRef} (hc : stele.contract = auctionContract)
    (hns : NoShadow storageNames stele.locals) (href : PlainRef ref ∨ ref = statusRef)
    (h : assignStorageRef? auctionConfig stele evm .storage ref value = .ok (stele', evm')) :
    ∃ k w : UInt256, (PlainSlot k ∨ k = ⟨101⟩) ∧
      evm' = Stele.EVM.storageStore evm evm.executionEnv.codeOwner k w := by
  rcases href with href | rfl
  · obtain ⟨k, w, hk, rfl⟩ := assign_plainRef hc hns href h
    exact ⟨k, w, Or.inl hk, rfl⟩
  · obtain ⟨-, w, rfl⟩ := assign_statusRef hc hns h
    exact ⟨⟨101⟩, w, Or.inr rfl, rfl⟩

/-! ## Calldata -/

/-- The calldata of a call whose arguments are all elementary. -/
theorem encodeCall_size {sel : ByteArray} {tys : List ABIType}
    (helems : ∀ ty ∈ tys, ∃ t, ty = ABIType.elem t) {args : List Value} {calldata : EVM.Bytes}
    (h : Auction.encodeCallWithSelector? sel tys args = some calldata) :
    calldata.size = sel.size + 32 * tys.length :=
  CallDepth.encodeCallWithSelector?_size helems h

/-- The calldata of the typed external calls (`mint`, `burn`, `transferFrom`, `deposit`,
`transfer`) is at most 100 bytes long. -/
theorem encode_size {name : Ident} {args : List Value} {calldata : EVM.Bytes}
    (h : auctionConfig.externalABI.encode? name args = some calldata) :
    calldata.size < UInt256.size := by
  have h' : auctionExternalABI.encode? name args = some calldata := h
  unfold auctionExternalABI at h'
  simp only at h'
  split at h'
  · split at h'
    · cases h'; decide
    · cases h'
  · split at h'
    · rw [encodeCall_size (by simp [uint256]) h']; decide
    · split at h'
      · rw [encodeCall_size (by simp [uint256, addr]) h']; decide
      · split at h'
        · split at h'
          · cases h'; decide
          · cases h'
        · split at h'
          · rw [encodeCall_size (by simp [uint256, addr]) h']; decide
          · cases h'

/-- The calldata of the two low-level calls is short. -/
theorem rawData_size {stele : Frame} {evm : EVM.State} {cdata : Expr} {calldata : EVM.Bytes}
    (hD : RawData cdata)
    (h : evalExpr? auctionConfig stele evm cdata = .ok (.bytes calldata)) :
    calldata.size < UInt256.size := by
  rcases hD with rfl | rfl
  · simp only [evalExpr?, pure, bind, EvalResult.bind] at h
    simp at h
    subst h
    decide
  · simp only [evalExpr?, pure, bind, EvalResult.bind] at h
    cases hargs : evalExprList? auctionConfig stele evm [.var "to", .var "amount"] with
    | ok values =>
      rw [hargs] at h
      simp only at h
      cases henc : auctionConfig.externalABI.encode? "transfer" values with
      | none => simp [henc, EvalResult.ofOption] at h
      | some bytes =>
        simp only [henc, EvalResult.ofOption, EvalResult.ok.injEq, Value.bytes.injEq] at h
        subst h
        exact encode_size henc
    | revert => rw [hargs] at h; cases h
    | error e => rw [hargs] at h; cases h

/-! ## The state of a run -/

section Rules

variable {a : AccountAddress} {code : ByteArray} {I : ExecutionEnv} {S S' : Slots → Prop}

/-- A property of the slot values, as a property of the storage of an account. -/
def slotProp (S : Slots → Prop) (st : Storage) : Prop :=
  S (fun k => st.getD k ⟨0⟩)

/-- The state of a run of the auction house in the account `a`: the environment is that of the
call, the account holds `code`, and its slots satisfy `S`. -/
def Ok (a : AccountAddress) (code : ByteArray) (S : Slots → Prop) (I : ExecutionEnv)
    (evm : EVM.State) : Prop :=
  evm.executionEnv = I ∧ Holds a code (slotProp S) evm.accountMap

theorem Ok.slots {evm : EVM.State} (h : Ok a code S I evm) : S (slotsOf evm.accountMap a) :=
  h.2.2

/-- `Ok` after a write to one slot of the contract. -/
theorem Ok.storageStore (hcode0 : code.size ≠ 0) (howner : I.codeOwner = a) {evm : EVM.State}
    (h : Ok a code S I evm) (k w : UInt256)
    (hS : S' (Function.update (slotsOf evm.accountMap a) k w)) :
    Ok a code S' I (Stele.EVM.storageStore evm evm.executionEnv.codeOwner k w) := by
  have hco : evm.executionEnv.codeOwner = a := by rw [h.1, howner]
  rw [hco]
  refine ⟨(storageStore_executionEnv evm a k w).trans h.1, ?_⟩
  obtain ⟨acc, hacc⟩ := exists_account_of_holds hcode0 h.2
  refine ⟨(code_storageStore evm a k w a).trans h.2.1, ?_⟩
  have hslots := slotsOf_storageStore hacc k w
  unfold slotsOf at hslots
  show S' (fun k' =>
    ((Stele.EVM.storageStore evm a k w).accountMap.getD a default).storage.getD k' ⟨0⟩)
  rw [hslots]
  exact hS

/-- The rules of `CallDepth.ExecStmt.effects` for the auction house.  If the assignments to the
references in `W` write slots in `K`, and a write to a slot in `K` keeps `S`, then a body that
assigns only references in `W` keeps `Ok … S`, provided the message calls one level deeper keep
`S`. -/
theorem rules {W : StorageRef → Prop} {K : UInt256 → Prop}
    (hW : ∀ {stele stele' : Frame} {evm evm' : EVM.State} {ref : StorageRef} {value : Value},
      stele.contract = auctionContract → NoShadow storageNames stele.locals → W ref →
      assignStorageRef? auctionConfig stele evm .storage ref value = .ok (stele', evm') →
      ∃ k w : UInt256, K k ∧ evm' = Stele.EVM.storageStore evm evm.executionEnv.codeOwner k w)
    (hS : ∀ (f : Slots) (k w : UInt256), K k → S f → S (Function.update f k w))
    (hcode0 : code.size ≠ 0) (howner : I.codeOwner = a)
    (hrely : CallsPreserve a code (slotProp S) (I.depth.val + 1)) :
    EffectRules fork auctionConfig auctionContract storageNames W RawData
      (fun evm evm' => Ok a code S I evm → Ok a code S I evm') where
  refl _ h := h
  trans h₁ h₂ h := h₂ (h₁ h)
  assign hc hns href h hok := by
    obtain ⟨k, w, hk, rfl⟩ := hW hc hns href h
    exact hok.storageStore hcode0 howner k w (hS _ k w hk hok.slots)
  typedCall := by
    intro evm target name value args z evm' out perm h hok
    have hrely' : CallsPreserve a code (slotProp S) (evm.executionEnv.depth.val + 1) := by
      rw [hok.1]; exact hrely
    obtain ⟨hholds, henv⟩ :=
      typedCallViaEVM_preserves hrely' (fun _ henc => encode_size henc) hok.2 h
    exact ⟨henv.trans hok.1, hholds⟩
  rawCall := by
    intro stele evm cdata target value calldata z evm' out perm hc hD heval h hok
    have hrely' : CallsPreserve a code (slotProp S) (evm.executionEnv.depth.val + 1) := by
      rw [hok.1]; exact hrely
    obtain ⟨hholds, henv⟩ :=
      callViaEVM_preserves hrely' (fun _ => rawData_size hD heval) hok.2 h
    exact ⟨henv.trans hok.1, hholds⟩

end Rules

/-! ## Which bodies assign which storage variables

`EffectsBlock auctionContract storageNames W RawData body`: the body assigns storage only through
references in `W`, its low-level calls have one of the two calldata expressions of `RawData`, and
it binds no local with the name of a storage variable. -/

section Bodies

variable {W : StorageRef → Prop}

/-- Close a goal `PlainRef ref` for a concrete reference. -/
macro "plain_ref" : tactic =>
  `(tactic| (unfold PlainRef; (repeat (first | exact Or.inl rfl | apply Or.inr)); all_goals rfl))

theorem lookup_safeTransfer :
    lookupCallable? auctionContract "_safeTransferETHWithFallback" =
      some safeTransferETHWithFallback.toCallable := by
  simp [lookupCallable?, lookupFunction?, auctionContract, safeTransferETHWithFallback]

theorem lookup_settle :
    lookupCallable? auctionContract "_settleAuction" = some settleAuctionFn.toCallable := by
  simp [lookupCallable?, lookupFunction?, auctionContract, safeTransferETHWithFallback,
    settleAuctionFn]

theorem lookup_create :
    lookupCallable? auctionContract "_createAuction" = some createAuctionFn.toCallable := by
  simp [lookupCallable?, lookupFunction?, auctionContract, safeTransferETHWithFallback,
    settleAuctionFn, createAuctionFn]

/-- `_safeTransferETHWithFallback` assigns no storage. -/
theorem effects_safeTransferBody :
    EffectsBlock auctionContract storageNames W RawData safeTransferETHWithFallback.body :=
  .cons .assignLocal
    (.cons (.lowLevelCall (by simp [storageNames]) (by simp [storageNames]) (Or.inl rfl))
      (.cons (.ite (.cons .assignLocal .nil) .nil)
        (.cons
          (.ite
            (.cons .require
              (.cons (.externalCall (by simp [storageNames]))
                (.cons
                  (.lowLevelCall (by simp [storageNames]) (by simp [storageNames]) (Or.inr rfl))
                  (.cons .require
                    (.cons .assignLocal (.cons (.letDecl (by simp [storageNames])) .nil))))))
            .nil)
          (.cons .return .nil))))

theorem effects_call_safeTransfer {args : List Expr} {retVar : Ident}
    (hret : retVar ∉ storageNames) :
    Effects auctionContract storageNames W RawData
      (.internalCall "_safeTransferETHWithFallback" args retVar) :=
  .internalCall hret
    (fun callee h => by
      rw [lookup_safeTransfer] at h; cases h
      simp [FunctionDecl.toCallable, safeTransferETHWithFallback, storageNames])
    (fun callee h => by
      rw [lookup_safeTransfer] at h; cases h
      exact effects_safeTransferBody)

section Plain

variable (hW : ∀ r, PlainRef r → W r)
include hW

/-- `_settleAuction` assigns `auction.settled`. -/
theorem effects_settleBody :
    EffectsBlock auctionContract storageNames W RawData settleAuctionFn.body :=
  .cons (.letDecl (by simp [storageNames]))
    (.cons .assignLocal
      (.cons .require (.cons .require (.cons .require
        (.cons (.assignStorage (hW _ (by plain_ref)))
          (.cons
            (.ite (.cons .require (.cons (.externalCall (by simp [storageNames])) .nil))
              (.cons .require (.cons (.externalCall (by simp [storageNames])) .nil)))
            (.cons
              (.ite (.cons (effects_call_safeTransfer (by simp [storageNames])) .nil) .nil)
              (.cons .return .nil))))))))

theorem effects_call_settle {args : List Expr} {retVar : Ident}
    (hret : retVar ∉ storageNames) :
    Effects auctionContract storageNames W RawData (.internalCall "_settleAuction" args retVar) :=
  .internalCall hret
    (fun callee h => by
      rw [lookup_settle] at h; cases h
      simp [FunctionDecl.toCallable, settleAuctionFn, storageNames])
    (fun callee h => by
      rw [lookup_settle] at h; cases h
      exact effects_settleBody hW)

/-- `_createAuction` assigns the fields of `auction`, or `_paused` when `nouns.mint()` fails. -/
theorem effects_createBody :
    EffectsBlock auctionContract storageNames W RawData createAuctionFn.body :=
  .cons
    (.checkedCall (by simp [storageNames]) (by simp [storageNames])
      (.cons (.letDecl (by simp [storageNames]))
        (.cons (.letDecl (by simp [storageNames]))
          (.cons (.assignStorage (hW _ (by plain_ref)))
            (.cons (.assignStorage (hW _ (by plain_ref)))
              (.cons (.assignStorage (hW _ (by plain_ref)))
                (.cons (.assignStorage (hW _ (by plain_ref)))
                  (.cons (.assignStorage (hW _ (by plain_ref)))
                    (.cons (.assignStorage (hW _ (by plain_ref))) .nil))))))))
      (.cons
        (.ite
          (.cons .require
            (.cons (.letDecl (by simp [storageNames]))
              (.cons .require
                (.cons .require
                  (.cons (.letDecl (by simp [storageNames]))
                    (.cons .require
                      (.cons .require
                        (.cons .require
                          (.cons .require
                            (.cons (.letDecl (by simp [storageNames]))
                              (.cons .require
                                (.cons (.assignStorage (hW _ (by plain_ref))) .nil))))))))))))
          (.cons .require .nil))
        .nil))
    .nil

theorem effects_call_create {args : List Expr} {retVar : Ident}
    (hret : retVar ∉ storageNames) :
    Effects auctionContract storageNames W RawData (.internalCall "_createAuction" args retVar) :=
  .internalCall hret
    (fun callee h => by
      rw [lookup_create] at h; cases h
      simp [FunctionDecl.toCallable, createAuctionFn, storageNames])
    (fun callee h => by
      rw [lookup_create] at h; cases h
      exact effects_createBody hW)

/-- The statements of `createBid` between taking the guard and releasing it. -/
def createBidMid : List Stmt :=
  (createBidTransition.body.drop 2).take 11

/-- The statements of `settleCurrentAndCreateNewAuction` between taking the guard and releasing
it. -/
def settleAndCreateMid : List Stmt :=
  (settleAndCreateTransition.body.drop 3).take 3

/-- The statements of `settleAuction` between taking the guard and releasing it. -/
def settleAuctionMid : List Stmt :=
  (settleAuctionTransition.body.drop 4).take 1

theorem effects_createBidMid :
    EffectsBlock auctionContract storageNames W RawData createBidMid :=
  .cons (.letDecl (by simp [storageNames]))
    (.cons .require (.cons .require (.cons .require (.cons .require
      (.cons (.letDecl (by simp [storageNames]))
        (.cons (.ite (.cons (effects_call_safeTransfer (by simp [storageNames])) .nil) .nil)
          (.cons (.assignStorage (hW _ (by plain_ref)))
            (.cons (.assignStorage (hW _ (by plain_ref)))
              (.cons (.letDecl (by simp [storageNames]))
                (.cons (.ite (.cons (.assignStorage (hW _ (by plain_ref))) .nil) .nil)
                  .nil))))))))))

theorem effects_settleAndCreateMid :
    EffectsBlock auctionContract storageNames W RawData settleAndCreateMid :=
  .cons .require
    (.cons (effects_call_settle hW (by simp [storageNames]))
      (.cons (effects_call_create hW (by simp [storageNames])) .nil))

theorem effects_settleAuctionMid :
    EffectsBlock auctionContract storageNames W RawData settleAuctionMid :=
  .cons (effects_call_settle hW (by simp [storageNames])) .nil

/-- Every transition other than `initialize` and the three guarded ones assigns only plain
storage variables. -/
theorem effects_plain_transition {t : TransitionDecl} (ht : t ∈ auctionContract.transitions) :
    t = initializeTransition ∨ t = createBidTransition ∨ t = settleAndCreateTransition ∨
      t = settleAuctionTransition ∨
      EffectsBlock auctionContract storageNames W RawData t.body := by
  simp only [auctionContract, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · -- pause
    exact Or.inr (Or.inr (Or.inr (Or.inr
      (.cons .require (.cons .require (.cons .require
        (.cons (.assignStorage (hW _ (by plain_ref))) .nil)))))))
  · -- unpause
    exact Or.inr (Or.inr (Or.inr (Or.inr
      (.cons .require (.cons .require (.cons .require
        (.cons (.assignStorage (hW _ (by plain_ref)))
          (.cons (.ite (.cons (effects_call_create hW (by simp [storageNames])) .nil) .nil)
            .nil))))))))
  · -- setTimeBuffer
    exact Or.inr (Or.inr (Or.inr (Or.inr
      (.cons .require (.cons .require (.cons (.assignStorage (hW _ (by plain_ref))) .nil))))))
  · -- setReservePrice
    exact Or.inr (Or.inr (Or.inr (Or.inr
      (.cons .require (.cons .require (.cons (.assignStorage (hW _ (by plain_ref))) .nil))))))
  · -- setMinBidIncrementPercentage
    exact Or.inr (Or.inr (Or.inr (Or.inr
      (.cons .require (.cons .require (.cons (.assignStorage (hW _ (by plain_ref))) .nil))))))
  · -- transferOwnership
    exact Or.inr (Or.inr (Or.inr (Or.inr
      (.cons .require (.cons .require (.cons .require
        (.cons (.assignStorage (hW _ (by plain_ref))) .nil)))))))
  · -- renounceOwnership
    exact Or.inr (Or.inr (Or.inr (Or.inr
      (.cons .require (.cons .require (.cons (.assignStorage (hW _ (by plain_ref))) .nil))))))
  all_goals exact Or.inr (Or.inr (Or.inr (Or.inr (.cons .require (.cons .return .nil)))))

end Plain

theorem straight_createBidMid : StraightBlock createBidMid :=
  .cons .letDecl
    (.cons .require (.cons .require (.cons .require (.cons .require
      (.cons .letDecl
        (.cons (.ite (.cons .internalCall .nil) .nil)
          (.cons .assign (.cons .assign
            (.cons .letDecl (.cons (.ite (.cons .assign .nil) .nil) .nil))))))))))

theorem straight_settleAndCreateMid : StraightBlock settleAndCreateMid :=
  .cons .require (.cons .internalCall (.cons .internalCall .nil))

theorem straight_settleAuctionMid : StraightBlock settleAuctionMid :=
  .cons .internalCall .nil

end Bodies

/-! ## Reading the guard and the initializer flags -/

section Reads

variable {stele stele' : Frame} {evm evm' : EVM.State}

/-- A read of a storage variable of elementary type. -/
theorem eval_scalar {name : Ident} {t : ABI.ElemType} {loc : StorageLoc}
    (hc : stele.contract = auctionContract) (hbase : stele.locals.get? name = none)
    (hty : storageTypeAt? auctionContract.storage { base := name } = some (.elem t))
    (hloc : auctionStorageLayout { base := name } = some (.leaf loc)) :
    evalExpr? auctionConfig stele evm (.storage { base := name }) =
      .ok (storageLocLoad evm loc) :=
  evalExpr_storage_scalar (layout := auctionStorageLayout)
    (er := ({ base := name } : EvaledStorageRef)) hbase
    (by simp [evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
    (by rw [hc]; exact hty) rfl hloc

/-- `_status` reads as the word of slot 101. -/
theorem eval_status (hc : stele.contract = auctionContract)
    (hns : NoShadow storageNames stele.locals) :
    evalExpr? auctionConfig stele evm (.storage statusRef) =
      .ok (.int (Int.ofNat
        (slotsOf evm.accountMap evm.executionEnv.codeOwner ⟨101⟩).toNat)) := by
  rw [statusRef, eval_scalar (t := .int uint256Int) (loc := auctionUint256Loc ⟨101⟩) hc
    (hns "_status" (by simp [storageNames])) (by decide) rfl, loadUint256,
    storageLoad_eq_slotsOf]

/-- The check of the reentrancy guard, `_status != 2`. -/
theorem eval_statusGuard (hc : stele.contract = auctionContract)
    (hns : NoShadow storageNames stele.locals) :
    evalExpr? auctionConfig stele evm (.binary .ne (.storage statusRef) entered) =
      .ok (.bool (decide
        (slotsOf evm.accountMap evm.executionEnv.codeOwner ⟨101⟩ ≠ ⟨2⟩))) := by
  simp only [entered, evalExpr?, eval_status hc hns, pure, bind, EvalResult.bind, evalBinaryOp?]
  congr 2
  by_cases hz : slotsOf evm.accountMap evm.executionEnv.codeOwner ⟨101⟩ = ⟨2⟩
  · rw [hz]; rfl
  · have hv : Value.int (Int.ofNat
        (slotsOf evm.accountMap evm.executionEnv.codeOwner ⟨101⟩).toNat) ≠ .int 2 := by
      intro he
      have hn := Value.int.inj he
      apply hz
      apply u256_inj
      change (slotsOf evm.accountMap evm.executionEnv.codeOwner ⟨101⟩).toNat = 2
      simp only [Int.ofNat_eq_natCast] at hn
      exact_mod_cast hn
    rw [beq_eq_false_iff_ne.mpr hv, decide_eq_true hz]
    rfl

/-- Once the contract is initialized, the check of `initialize` fails. -/
theorem eval_initializerGuard (hc : stele.contract = auctionContract)
    (hns : NoShadow storageNames stele.locals)
    (hinit : Initialized (slotsOf evm.accountMap evm.executionEnv.codeOwner)) :
    evalExpr? auctionConfig stele evm
      (.binary .or (.storage initializingRef) (.unary .not (.storage initializedRef))) =
      .ok (.bool false) := by
  have h1 : evalExpr? auctionConfig stele evm (.storage initializingRef) = .ok (.bool false) := by
    rw [initializingRef, eval_scalar (t := .bool) (loc := auctionBoolLocAt ⟨0⟩ 1) hc
      (hns "_initializing" (by simp [storageNames])) (by decide) rfl, loadBoolAt,
      storageLoad_eq_slotsOf, wordToElemBool]
    have hpow : UInt256.ofNat (256 ^ (1 : Fin 32).val) = (⟨256⟩ : UInt256) := by decide
    rw [hpow, hinit.2]
    rfl
  have h2 : evalExpr? auctionConfig stele evm (.storage initializedRef) = .ok (.bool true) := by
    rw [initializedRef, eval_scalar (t := .bool) (loc := auctionBoolLoc ⟨0⟩) hc
      (hns "_initialized" (by simp [storageNames])) (by decide) rfl, loadBool,
      storageLoad_eq_slotsOf, wordToElemBool]
    simp [hinit.1]
  simp only [evalExpr?, h1, h2, EvalResult.bind, bind, evalUnaryOp?, EvalResult.ofOption, pure]
  rfl

/-- An assignment of a word to `_status`. -/
theorem assign_status_value (hc : stele.contract = auctionContract)
    (hns : NoShadow storageNames stele.locals) (word : UInt256)
    (h : assignStorageRef? auctionConfig stele evm .storage statusRef
      (.int (Int.ofNat word.toNat)) = .ok (stele', evm')) :
    stele' = stele ∧
      evm' = Stele.EVM.storageStore evm evm.executionEnv.codeOwner ⟨101⟩ word := by
  have hval := assignStorageRef_storage_scalar_value (cfg := auctionConfig)
    (layout := auctionStorageLayout) (stele := stele) (evm := evm) (slot := statusRef)
    (er := ({ base := "_status" } : EvaledStorageRef)) (ty := uint256St)
    (loc := auctionUint256Loc ⟨101⟩) (hns "_status" (by simp [storageNames]))
    (by simp [statusRef, evalStorageRef, evalStorageRefSteps, EvalResult.bind, pure, bind])
    (by rw [hc]; decide) rfl rfl (Or.inl ⟨_, rfl⟩) (storageLocStore_uint256 evm ⟨101⟩ word)
  rw [hval] at h
  simp only [EvalResult.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- **`initialize` reverts once the contract is initialized.** -/
theorem initialize_block {r : ExecResult} (hc : stele.contract = auctionContract)
    (hns : NoShadow storageNames stele.locals)
    (hinit : Initialized (slotsOf evm.accountMap evm.executionEnv.codeOwner))
    (h : ExecBlock fork auctionConfig stele evm initializeTransition.body r) :
    resultState? r = none := by
  rcases execBlock_require_cons h with rfl | ⟨-, h⟩
  · rfl
  rcases execBlock_require_cons h with rfl | ⟨hg, -⟩
  · rfl
  rw [eval_initializerGuard hc hns hinit] at hg
  cases hg

end Reads

/-! ## The guarded functions -/

/-- Taking the guard: `require(_status != 2); _status = 2`. -/
def guardEnter : List Stmt :=
  [ .require (.binary .ne (.storage statusRef) entered), .assign .storage statusRef entered ]

/-- Releasing the guard: `_status = 1`. -/
def guardExit : Stmt :=
  .assign .storage statusRef notEntered

theorem createBid_body :
    createBidTransition.body = guardEnter ++ (createBidMid ++ [guardExit]) := rfl

theorem settleAndCreate_body :
    settleAndCreateTransition.body =
      nonpayable :: (guardEnter ++ (settleAndCreateMid ++ [guardExit])) := rfl

theorem settleAuction_body :
    settleAuctionTransition.body =
      nonpayable :: .require (.storage pausedRef) ::
        (guardEnter ++ (settleAuctionMid ++ [guardExit])) := rfl

/-- A guarded body assigns `_status` and what its middle part assigns. -/
theorem effects_guarded {W : StorageRef → Prop} {mid : List Stmt}
    (hmid : EffectsBlock auctionContract storageNames W RawData mid) (hstatus : W statusRef) :
    EffectsBlock auctionContract storageNames W RawData (guardEnter ++ (mid ++ [guardExit])) :=
  .cons .require
    (.cons (.assignStorage hstatus) (hmid.append (.cons (.assignStorage hstatus) .nil)))

section Guard

variable {a : AccountAddress} {code : ByteArray} {I : ExecutionEnv}

/-- **A guarded body.**  It reverts when the guard is taken.  When it ends with a state, the
guard is free again; in between the guard is taken, and the calls the body makes keep it taken
by hypothesis. -/
theorem guarded_block (hcode0 : code.size ≠ 0) (howner : I.codeOwner = a)
    (hrely : CallsPreserve a code (slotProp (GuardInv ⟨2⟩)) (I.depth.val + 1))
    {mid : List Stmt} (hmid : EffectsBlock auctionContract storageNames PlainRef RawData mid)
    (hstr : StraightBlock mid) {s : UInt256} {stele : Frame} {evm evm' : EVM.State}
    {r : ExecResult} (hc : stele.contract = auctionContract)
    (hns : NoShadow storageNames stele.locals) (hok : Ok a code (GuardInv s) I evm)
    (h : ExecBlock fork auctionConfig stele evm (guardEnter ++ (mid ++ [guardExit])) r)
    (hr : resultState? r = some evm') :
    s ≠ ⟨2⟩ ∧ Ok a code (GuardInv ⟨1⟩) I evm' := by
  have hco : evm.executionEnv.codeOwner = a := by rw [hok.1, howner]
  -- require(_status != 2)
  rcases execBlock_require_cons h with rfl | ⟨hg, h⟩
  · simp at hr
  rw [eval_statusGuard hc hns] at hg
  have hs2 : slotsOf evm.accountMap a ⟨101⟩ ≠ ⟨2⟩ := by
    rw [hco] at hg
    simpa using hg
  have hsne : s ≠ ⟨2⟩ := by
    rw [← hok.slots.2]
    exact hs2
  -- _status = 2
  rcases execBlock_assign_cons h with rfl | rfl | ⟨v, fr, evm₁, hv, hassign, h⟩
  · simp at hr
  · simp at hr
  have hv2 : v = .int (Int.ofNat (⟨2⟩ : UInt256).toNat) := by
    simp only [entered, evalExpr?, pure] at hv
    cases hv
    rfl
  subst hv2
  obtain ⟨rfl, rfl⟩ := assign_status_value hc hns ⟨2⟩ hassign
  have hok₁ : Ok a code (GuardInv ⟨2⟩) I
      (Stele.EVM.storageStore evm evm.executionEnv.codeOwner ⟨101⟩ ⟨2⟩) :=
    hok.storageStore hcode0 howner ⟨101⟩ ⟨2⟩ (hok.slots.set ⟨2⟩)
  -- the middle part, then `_status = 1`
  rcases execBlock_append_inv (s₁ := mid) (s₂ := [guardExit]) h with
    ⟨f₁, e₁, hm, hlast⟩ | ⟨hm, hterm⟩
  · obtain ⟨hc₁, hns₁, hR⟩ := ExecBlock.effects
      (rules (fork := fork) (S := GuardInv ⟨2⟩)
        (fun hc hns href h => assign_plainRef hc hns href h)
        (fun f k w hk hS => hS.update w hk) hcode0 howner hrely) hm hc hns hmid
    have hok₂ := hR hok₁
    rcases execBlock_assign_cons hlast with rfl | rfl | ⟨v', fr', evm₂, hv', hassign', hnil⟩
    · simp at hr
    · simp at hr
    have hv1 : v' = .int (Int.ofNat (⟨1⟩ : UInt256).toNat) := by
      simp only [notEntered, evalExpr?, pure] at hv'
      cases hv'
      rfl
    subst hv1
    obtain ⟨rfl, rfl⟩ := assign_status_value hc₁ hns₁ ⟨1⟩ hassign'
    cases hnil
    simp only [resultState?_ok, Option.some.injEq] at hr
    subst hr
    exact ⟨hsne, hok₂.storageStore hcode0 howner ⟨101⟩ ⟨1⟩ (hok₂.slots.set ⟨1⟩)⟩
  · obtain ⟨f, rfl⟩ := (ExecBlock.falls hm hstr).ok_of_state hr
    exact absurd rfl (hterm _ _)

end Guard

/-! ## The whole ABI -/

/-- The locals a transition starts with are its parameters: none has the name of a storage
variable. -/
theorem noShadow_callargs {t : TransitionDecl} (ht : t ∈ auctionContract.transitions)
    {cd : ByteArray} {callargs : Store}
    (h : auctionConfig.externalABI.decodeCalldata? (t.params.map Param.name)
      (transitionSignature t).paramTypes cd = some callargs) :
    NoShadow storageNames callargs := by
  intro b hb
  have h' : decodeCalldata (t.params.map Param.name) (transitionSignature t).paramTypes cd
      .modern = some callargs := h
  refine decodeCalldata_get?_none h' ?_
  have key : ∀ t ∈ auctionContract.transitions, ∀ b ∈ storageNames,
      b ∉ t.params.map Param.name := by decide
  exact key t ht b hb

section Whole

variable {a : AccountAddress} {code : ByteArray}

/-- The storage variables a body may assign when only the fixed parameters matter: the plain ones
and `_status`. -/
def PlainOrStatusRef (ref : StorageRef) : Prop :=
  PlainRef ref ∨ ref = statusRef

/-- **Every run of the specification keeps the fixed parameters**, provided the message calls it
makes do.  Whatever the Stele dispatcher returns for a call to the auction house in the account
`a` — any calldata, caller, value and state — the returned account map satisfies
`FixedInv nouns weth duration` if the initial one did. -/
theorem auction_spec_preserves_fixed (n w d : UInt256) (a : AccountAddress) {code : ByteArray}
    (hcode0 : code.size ≠ 0) :
    SpecPreserves auctionConfig auctionContract ∅ a code (slotProp (FixedInv n w d)) := by
  intro fork σ σ₀ g A I frame final ret rc howner hσ hrely hexec
  suffices h : Ok a code (FixedInv n w d) I final from h.2
  cases hexec with
  | intro hsel hsig hdec hst hbody =>
    subst hsig hst
    rw [selectorDispatchMsg_eq_dispatchList] at hsel
    have hmem := dispatchList_some_mem hsel
    have hns := noShadow_callargs hmem hdec
    have hrules := rules (fork := fork) (W := PlainOrStatusRef) (K := fun k => PlainSlot k ∨ k = ⟨101⟩)
      (S := FixedInv n w d) (fun hc hns href h => assign_plainOrStatus hc hns href h)
      (fun f k x hk hS => hS.update x hk) hcode0 howner hrely
    have hW : ∀ r, PlainRef r → PlainOrStatusRef r := fun _ h => Or.inl h
    rcases effects_plain_transition hW hmem with rfl | rfl | rfl | rfl | heff
    · -- initialize
      obtain ⟨r, hb, hr⟩ := execFuncBody_block hbody
      have hnone := initialize_block rfl hns (by rw [howner]; exact hσ.2.1) hb
      rw [hr] at hnone
      simp at hnone
    · -- createBid
      rw [createBid_body] at hbody
      exact ExecFuncBody.effects_returned hrules hbody rfl hns
        (effects_guarded (effects_createBidMid hW) (Or.inr rfl)) ⟨rfl, hσ⟩
    · -- settleCurrentAndCreateNewAuction
      rw [settleAndCreate_body] at hbody
      exact ExecFuncBody.effects_returned hrules hbody rfl hns
        (.cons .require (effects_guarded (effects_settleAndCreateMid hW) (Or.inr rfl)))
        ⟨rfl, hσ⟩
    · -- settleAuction
      rw [settleAuction_body] at hbody
      exact ExecFuncBody.effects_returned hrules hbody rfl hns
        (.cons .require
          (.cons .require (effects_guarded (effects_settleAuctionMid hW) (Or.inr rfl))))
        ⟨rfl, hσ⟩
    · exact ExecFuncBody.effects_returned hrules hbody rfl hns heff ⟨rfl, hσ⟩
  | fallback _ _ hfb _ _ _ _ =>
    rw [show auctionContract.fallback = none from rfl] at hfb
    cases hfb
  | receive hrecv _ _ _ _ =>
    have hnone : receiveDispatchMsg auctionContract I.calldata = none := by
      unfold receiveDispatchMsg; split <;> rfl
    rw [hnone] at hrecv
    cases hrecv

/-- The word of `_status`: `2` while the guard is taken, `1` while it is free. -/
def guardWord (taken : Bool) : UInt256 :=
  if taken then ⟨2⟩ else ⟨1⟩

/-- The two states of the reentrancy guard, as properties of the storage of the contract. -/
def guardFamily (taken : Bool) : Storage → Prop :=
  slotProp (GuardInv (guardWord taken))

/-- **Every run of the specification keeps the state of the guard**, provided the message calls
it makes keep both states.  A run that starts with the guard free ends with the guard free.  A
run that starts with the guard taken ends with the guard taken: `createBid` and the two settle
functions revert, and the other functions do not write `_status`. -/
theorem auction_spec_preserves_guard (a : AccountAddress) {code : ByteArray}
    (hcode0 : code.size ≠ 0) :
    SpecPreservesAll auctionConfig auctionContract ∅ a code guardFamily := by
  intro taken fork σ σ₀ g A I frame final ret rc howner hσ hrely hexec
  replace hσ : Holds a code (slotProp (GuardInv (guardWord taken))) σ := hσ
  suffices h : Ok a code (GuardInv (guardWord taken)) I final from h.2
  cases hexec with
  | intro hsel hsig hdec hst hbody =>
    subst hsig hst
    rw [selectorDispatchMsg_eq_dispatchList] at hsel
    have hmem := dispatchList_some_mem hsel
    have hns := noShadow_callargs hmem hdec
    have hfinish : ∀ {evm' : EVM.State}, guardWord taken ≠ ⟨2⟩ ∧ Ok a code (GuardInv ⟨1⟩) I evm' →
        Ok a code (GuardInv (guardWord taken)) I evm' := by
      intro evm' h
      cases taken with
      | false => exact h.2
      | true => exact absurd rfl h.1
    rcases effects_plain_transition (W := PlainRef) (fun _ h => h) hmem with
      rfl | rfl | rfl | rfl | heff
    · -- initialize
      obtain ⟨r, hb, hr⟩ := execFuncBody_block hbody
      have hnone := initialize_block rfl hns (by rw [howner]; exact hσ.2.1) hb
      rw [hr] at hnone
      simp at hnone
    · -- createBid
      obtain ⟨r, hb, hr⟩ := execFuncBody_block hbody
      rw [createBid_body] at hb
      exact hfinish (guarded_block hcode0 howner (hrely true)
        (effects_createBidMid (fun _ h => h)) straight_createBidMid rfl hns ⟨rfl, hσ⟩ hb
        (hr.trans (resultState?_returned _ _ _)))
    · -- settleCurrentAndCreateNewAuction
      obtain ⟨r, hb, hr⟩ := execFuncBody_block hbody
      rw [settleAndCreate_body] at hb
      have hr' := hr.trans (resultState?_returned _ _ _)
      rcases execBlock_require_cons hb with rfl | ⟨-, hb⟩
      · simp at hr'
      exact hfinish (guarded_block hcode0 howner (hrely true)
        (effects_settleAndCreateMid (fun _ h => h)) straight_settleAndCreateMid rfl hns
        ⟨rfl, hσ⟩ hb hr')
    · -- settleAuction
      obtain ⟨r, hb, hr⟩ := execFuncBody_block hbody
      rw [settleAuction_body] at hb
      have hr' := hr.trans (resultState?_returned _ _ _)
      rcases execBlock_require_cons hb with rfl | ⟨-, hb⟩
      · simp at hr'
      rcases execBlock_require_cons hb with rfl | ⟨-, hb⟩
      · simp at hr'
      exact hfinish (guarded_block hcode0 howner (hrely true)
        (effects_settleAuctionMid (fun _ h => h)) straight_settleAuctionMid rfl hns
        ⟨rfl, hσ⟩ hb hr')
    · exact ExecFuncBody.effects_returned
        (rules (fork := fork) (S := GuardInv (guardWord taken))
          (fun hc hns href h => assign_plainRef hc hns href h)
          (fun f k x hk hS => hS.update x hk) hcode0 howner (hrely taken))
        hbody rfl hns heff ⟨rfl, hσ⟩
  | fallback _ _ hfb _ _ _ _ =>
    rw [show auctionContract.fallback = none from rfl] at hfb
    cases hfb
  | receive hrecv _ _ _ _ =>
    have hnone : receiveDispatchMsg auctionContract I.calldata = none := by
      unfold receiveDispatchMsg; split <;> rfl
    rw [hnone] at hrecv
    cases hrecv

end Whole

end Auction
