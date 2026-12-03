import EVM.Semantics
import Reasoning.WordArithmetic
import Std.Data.ExtTreeMap.Lemmas

namespace Ethereum.EVM

/-- The execution environment supplied by `Θ` for an explicit `.Code` call.
`contextValue` is visible to the callee independently of the transferred value. -/
abbrev codeMessageEnv (sender origin target : AccountAddress) (code : ByteArray)
    (price contextValue : UInt256) (input : ByteArray) (depth : Fin 1025)
    (header : BlockHeader) (blobs : List ByteArray) (blocks : ProcessedBlocks)
    (writable : Bool) : ExecutionEnv :=
  { codeOwner := target, sender := origin, source := sender, weiValue := contextValue,
    calldata := input, code := code, gasPrice := price.toNat, header := header,
    depth := depth, perm := writable, blobVersionedHashes := blobs, blocks := blocks }

private theorem insert_current_account {accounts : AccountMap} {address : AccountAddress}
    {account : Account} (found : accounts.get? address = some account) :
    accounts.insert address account = accounts := by
  apply Std.ExtTreeMap.ext_getElem?
  intro queried
  rw [Std.ExtTreeMap.getElem?_insert]
  split
  · rename_i same
    simp only [← Std.LawfulEqCmp.eq_of_compare same, ← Std.ExtTreeMap.get?_eq_getElem?, found]
  · rfl

private theorem accountMap_beq_empty (accounts : AccountMap) :
    (accounts == ∅) = accounts.isEmpty := by
  by_cases empty : accounts = ∅
  · subst accounts
    rfl
  · rw [Std.ExtTreeMap.isEmpty_eq_false_iff.mpr empty]
    have nonzero : accounts.size ≠ 0 :=
      fun h => empty (Std.ExtTreeMap.eq_empty_iff_size_eq_zero.mpr h)
    rcases accounts with ⟨accounts⟩
    induction accounts using Std.ExtDTreeMap.inductionOn with
    | mk accounts =>
      change (if accounts.size ≠ 0 then false else _) = false
      exact if_pos nonzero

/-- `Θ` with no value transfer passes both input maps and the accrued substate
unchanged to `Ξ`. Exceptions (including out of gas) return zero gas and empty
output; REVERT forwards its remaining gas and output. A successful `Ξ` result
commits unless its account map is empty, the rollback sentinel in `Θ`. -/
theorem theta_zero_value_code (fork : Fork) (accounts original : AccountMap)
    (substate : Substate) (sender origin target : AccountAddress) (code : ByteArray)
    (gas price contextValue : UInt256) (input : ByteArray) (depth : Fin 1025)
    (header : BlockHeader) (blobs : List ByteArray) (blocks : ProcessedBlocks)
    (writable : Bool) :
    Θ fork accounts original substate sender origin target (.Code code) gas price
        ⟨0⟩ contextValue input depth header blobs blocks writable =
      match Ξ fork accounts original gas substate
          (codeMessageEnv sender origin target code price contextValue input depth
            header blobs blocks writable) with
      | .error _ => (accounts, ⟨0⟩, substate, false, .empty)
      | .ok (.revert gasLeft output) => (accounts, gasLeft, substate, false, output)
      | .ok (.success (post, gasLeft, postSubstate) output) =>
        if post.isEmpty then (accounts, gasLeft, substate, false, output)
        else (post, gasLeft, postSubstate, true, output) := by
  have zeroTransfer : ((⟨0⟩ : UInt256) != UInt256.ofNat 0) = false := rfl
  unfold Θ
  simp only
  cases found : accounts.get? target
  case' none =>
    simp only [zeroTransfer, Bool.false_eq_true, if_false]
  case' some =>
    simp only [Reasoning.Theory.uadd_zero_r, insert_current_account found]
  all_goals
    cases senderFound : accounts.get? sender
    case' none => simp only
    case' some => simp only [UInt256_subzero, insert_current_account senderFound]
  all_goals
    cases Ξ fork accounts original gas substate
        (codeMessageEnv sender origin target code price contextValue input depth
          header blobs blocks writable) with
    | error => simp
    | ok result =>
      cases result with
      | revert => simp
      | success state output =>
        rcases state with ⟨post, gasLeft, postSubstate⟩
        simp only [accountMap_beq_empty]
        split <;> rfl

/-- A successful zero-transfer message has exactly the same raw return. -/
theorem theta_zero_value_code_success
    {fork : Fork} {accounts original post : AccountMap} {substate accrued : Substate}
    {sender origin target : AccountAddress} {code input output : ByteArray}
    {gas price contextValue gasLeft : UInt256} {depth : Fin 1025} {header : BlockHeader}
    {blobs : List ByteArray} {blocks : ProcessedBlocks} {writable : Bool}
    (success : Θ fork accounts original substate sender origin target (.Code code) gas price
      ⟨0⟩ contextValue input depth header blobs blocks writable = (post, gasLeft, accrued, true, output)) :
    Ξ fork accounts original gas substate
        (codeMessageEnv sender origin target code price contextValue input depth header blobs blocks writable) =
      .ok (.success (post, gasLeft, accrued) output) := by
  let flag (result : AccountMap × UInt256 × Substate × Bool × ByteArray) : Bool := result.2.2.2.1
  rw [theta_zero_value_code] at success
  split at success
  · cases congrArg flag success
  · cases congrArg flag success
  · split at success
    · cases congrArg flag success
    · cases success
      assumption

/-- A raw success commits through the zero-transfer wrapper exactly as returned,
provided its final account map is not the wrapper's empty-map rollback sentinel. -/
theorem theta_zero_value_code_of_success
    {fork : Fork} {accounts original post : AccountMap} {substate accrued : Substate}
    {sender origin target : AccountAddress} {code input output : ByteArray}
    {gas price contextValue gasLeft : UInt256} {depth : Fin 1025} {header : BlockHeader}
    {blobs : List ByteArray} {blocks : ProcessedBlocks} {writable : Bool}
    (success : Ξ fork accounts original gas substate
        (codeMessageEnv sender origin target code price contextValue input depth header blobs blocks writable) =
      .ok (.success (post, gasLeft, accrued) output))
    (nonempty : post.isEmpty = false) :
    Θ fork accounts original substate sender origin target (.Code code) gas price
      ⟨0⟩ contextValue input depth header blobs blocks writable = (post, gasLeft, accrued, true, output) := by
  simp only [theta_zero_value_code, success, nonempty, Bool.false_eq_true, if_false]

end Ethereum.EVM
