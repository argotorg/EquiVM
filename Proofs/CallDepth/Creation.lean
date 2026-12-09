import Proofs.CallDepth.AccountLocality

/-!
# Contract creation at an address that is taken

If the address of a new contract already has a nonce, code or storage, `Lambda` runs the one-byte
code `0xfe` (the invalid opcode) in place of the creation code (EIP-7610).  That run does not
succeed (`Xi_invalid_ne_success`), so a creation that succeeds has run its creation code.
-/

namespace CallDepth

open Ethereum Ethereum.EVM

variable {fork : Fork}

/-- A run of the one-byte code `0xfe` (the invalid opcode) does not succeed.  This is
`DepthLocality.Xi_invalid_singleton_ne_success`, for an environment whose code is already `0xfe`. -/
theorem Xi_invalid_ne_success {σ σ₀ : AccountMap} {g : UInt256} {A : Substate}
    {I : ExecutionEnv} (hcode : I.code = ⟨#[0xfe]⟩)
    {res : AccountMap × UInt256 × Substate} {out : ByteArray} :
    Ξ fork σ σ₀ g A I ≠ .ok (.success res out) := by
  have h := DepthLocality.Xi_invalid_singleton_ne_success (fork := fork) σ σ₀ g A I res out
  rw [← hcode] at h
  exact h

end CallDepth
