import VerifierSubstitution
import LeanvmVerify

/-! The two file formats accepted by the pinned verifier CLI. The sponge,
proof decoder, Merkle authentication and trailing-data checks are upstream's. -/

namespace AnnexC.VerifierFiles

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash

/-- Run the signed arithmetic on bytecode words and the public input digest
actually decoded from files. The deployed hash, permutation and seed are used. -/
noncomputable def decoded (code : List K) (pub : Digest256) (proof : Proof) : Bool :=
  Id.run (runProofWithHash (m := Id) keccak256 keccakF1600
    (do Substitution.execution computedBytecodeValue code pub; return true) (seed code pub) proof)

theorem decoded_eq (code : List K) (pub : Digest256) (proof : Proof) :
    decoded code pub proof = verify code pub proof := by
  simp only [decoded,verify,leanVmVerifierProgram,Substitution.execution_eq]

noncomputable def wire (code pub bytes : List UInt8) : Bool :=
  match decodeWords code, decodeDigest pub, Id.run (Proof.fromBytes (m := Id) keccakF1600 bytes) with
  | some words, some d, some proof => decoded words d proof
  | _, _, _ => false

/-- Equality to the upstream file entry point for every bytecode, public input and
wire proof byte string, including each outcome of decoding and verification. -/
theorem wire_eq (code pub bytes : List UInt8) : wire code pub bytes = LeanvmVerify.verifyWire code pub bytes := by
  unfold wire LeanvmVerify.verifyWire
  cases decodeWords code <;> cases decodeDigest pub <;>
    cases Id.run (Proof.fromBytes (m := Id) keccakF1600 bytes) <;> simp only [decoded_eq]

noncomputable def structured (code pub stream : List UInt8) (phases : ByteArray) : Bool :=
  match decodeWords code, decodeDigest pub, decodeScalars stream, LeanvmVerify.readPhasesFile phases with
  | some words, some d, some scalars, some openings => decoded words d ⟨scalars,openings⟩
  | _, _, _, _ => false

theorem structured_eq (code pub stream : List UInt8) (phases : ByteArray) :
    structured code pub stream phases = LeanvmVerify.verifyStructured code pub stream phases := by
  unfold structured LeanvmVerify.verifyStructured
  cases decodeWords code <;> cases decodeDigest pub <;> cases decodeScalars stream <;>
    cases LeanvmVerify.readPhasesFile phases <;> simp only [decoded_eq]

end AnnexC.VerifierFiles
