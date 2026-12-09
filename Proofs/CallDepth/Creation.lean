import Reasoning.Reach

/-!
# Contract creation at an address that is taken

If the address of a new contract already has a nonce, code or storage, `Lambda` runs the one-byte
code `0xfe` (the invalid opcode) in place of the creation code (EIP-7610).  That run does not
succeed (`Xi_invalid_ne_success`), so a creation that succeeds has run its creation code.
-/

namespace CallDepth

open Ethereum Ethereum.EVM Reasoning.Reach

variable {fork : Fork}

/-- A run of the one-byte code `0xfe` (the invalid opcode) does not succeed. -/
theorem Xi_invalid_ne_success {σ σ₀ : AccountMap} {g : UInt256} {A : Substate}
    {I : ExecutionEnv} (hcode : I.code = ⟨#[0xfe]⟩)
    {res : AccountMap × UInt256 × Substate} {out : ByteArray} :
    Ξ fork σ σ₀ g A I ≠ .ok (.success res out) := by
  intro h
  have rd0 := RD.initState (fork := fork) (σ := σ) (σ₀ := σ₀) (A := A) (I := I)
    (g := Sat256.ofUInt256 g) (rfl : I.code = I.code)
  have hdec : decode I.code ⟨0⟩ = some (.INVALID, .none) := by
    rw [hcode]
    decide
  rcases RD.reachInvalidHaltXi rd0 hdec with h' | h'
  · have h'' : Ξ fork σ σ₀ g A I = .error .OutOfGass := by simpa using h'
    rw [h''] at h
    cases h
  · have h'' : Ξ fork σ σ₀ g A I = .error .InvalidInstruction := by simpa using h'
    rw [h''] at h
    cases h

end CallDepth
