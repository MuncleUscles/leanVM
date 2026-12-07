import AnnouncedSoundness
import WhirSchedule

namespace AnnexC.WeightedExecution
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.Compile.VerifierProgram
open AnnexC.Interactive AnnexC.VerifierBound AnnexC.RingOpening AnnexC.RootSoundness
open scoped ENNReal

/-- The deployed ladder costs at most 953764 units of 2^-125. Together with the OOD, GKR
and batching terms, the numerator over 2^128 is at most 7959482, below 2^23. -/
theorem uniform_bound {μ rate h : Nat} (adm : Whir.Admissible μ rate) (hh : h ≤ 30) :
    oodError (Whir.Params.listMax₀ μ rate) μ + (ExactZero.loss h + errE (24*h+940)) +
      WhirSchedule.openingError ≤ ((2 : ℝ≥0∞)⁻¹)^105 := by
  apply le_trans (add_le_add (AnnouncedSoundness.front_bound adm hh) le_rfl)
  rw [WhirSchedule.openingError,AnnouncedSoundness.err_scale,div_eq_mul_inv,ENNReal.inv_pow,
    show ((2 : ℝ≥0∞)⁻¹)^125 = (2 : ℝ≥0∞)^3 * ((2 : ℝ≥0∞)⁻¹)^128 from (AnnouncedSoundness.scale 3 125).symm,
    show ((2 : ℝ≥0∞)⁻¹)^105 = (2 : ℝ≥0∞)^23 * ((2 : ℝ≥0∞)⁻¹)^128 from (AnnouncedSoundness.scale 23 105).symm,
    ←mul_assoc,←add_mul,←add_mul]
  apply mul_le_mul_of_nonneg_right _ zero_le
  norm_num

/-- No layout or rate fixed in advance. The witness agrees with the actual header, commitment
and claims and computes the correct Keccak digest on every matching complete padded row path. -/
theorem signed_all (prog : LeanIsaProgram) (input : PublicInput) (W : SignedVerifier.WireProver)
    (words : ∀ l lr, (readAnnouncedSizes (bytecodeWords prog)).Reach [] l →
      (readAnnouncedSizes (bytecodeWords prog)).after l = some (.ret lr) →
      validWords lr.1 lr.2 (publicInputDigest input) W.decoded l) :
    SignedVerifier.rawExpect W (fun z t => indE (¬AnnouncedSoundness.good prog z t))
      (observed (bytecodeWords prog) (publicInputDigest input)) [] ≤ ((2 : ℝ≥0∞)⁻¹)^105 :=
  AnnouncedSoundness.signed_all_of_bound _ _ WhirSchedule.certified_opening uniform_bound prog input W words

end AnnexC.WeightedExecution
